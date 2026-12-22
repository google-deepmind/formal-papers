module

public import TauCeti.CategoryTheory.DG.QuasiEquivalence
public import TauCeti.CategoryTheory.DG.Twisted.Functor

import PaperLib.CategoryTheory.DG.QuasiEquivalence
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory

/-!
# Preservation of Quasi-Equivalences by Shift, Additive, and Pretriangulated Envelopes

For a differential graded functor `F : C ⟶ D` over a commutative ring `R`, we prove that
quasi-full-faithfulness and quasi-equivalences are preserved by:
1. the shift closure `DGShiftClosure` (`isQuasiFullyFaithful_mapDGShiftClosure_iff`,
   `IsQuasiEquivalence.mapDGShiftClosure`),
2. the formal finite-matrix additive closure `DGAdditiveClosure`
   (`isQuasiFullyFaithful_mapDGAdditiveClosure_iff`, `IsQuasiEquivalence.mapDGAdditiveClosure`),
3. the Bondal--Kapranov pretriangulated envelope of one-sided twisted complexes, both at the
   triangulated homotopy-category level (`mapDGPretriangulated`,
   `isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated`,
   `IsQuasiEquivalence.isEquivalence_mapDGPretriangulated`) and at the chain-level full DG
   subcategory level (`mapDGOneSided`, `isQuasiFullyFaithful_mapDGOneSided_iff`,
   `IsQuasiEquivalence.mapDGOneSided`).

## Main declarations

* `TauCeti.DGShiftClosure.isQuasiFullyFaithful_ι`,
  `TauCeti.DGShiftClosure.isQuasiEquivalence_shiftFunctor`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_mapDGShiftClosure_iff`, and
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.mapDGShiftClosure`.
* `TauCeti.DGAdditiveClosure.isQuasiFullyFaithful_embedding`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_mapDGAdditiveClosure_iff`, and
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.mapDGAdditiveClosure`.
* `CategoryTheory.EnrichedFunctor.mapDGPretriangulated`,
  `CategoryTheory.EnrichedFunctor.instAdditiveMapDGPretriangulated`,
  `CategoryTheory.EnrichedFunctor.instCommShiftMapDGPretriangulated`,
  `CategoryTheory.EnrichedFunctor.instIsTriangulatedMapDGPretriangulated`,
  `CategoryTheory.EnrichedFunctor.mapDGOneSided`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated`,
  `CategoryTheory.EnrichedFunctor.isQuasiFullyFaithful_mapDGOneSided_iff`,
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.isEquivalence_mapDGPretriangulated`, and
  `CategoryTheory.EnrichedFunctor.IsQuasiEquivalence.mapDGOneSided`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits ZeroObject HomologicalComplex Pretriangulated
open scoped Pretriangulated.Opposite

universe v u₁ u₂

namespace TauCeti
namespace DGShiftClosure
variable {R : Type v} [CommRing R] {C : Type u₁} [DGCategory R C]

/-- The unshifted inclusion `X ↦ X[0]` into the shift closure is quasi-fully faithful. -/
@[simp] theorem isQuasiFullyFaithful_ι : (ι (R := R) (C := C)).IsQuasiFullyFaithful :=
  EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance

/-- Shifting every object by `n : ℤ` is a quasi-equivalence of `DGShiftClosure C`. -/
@[simp] theorem isQuasiEquivalence_shiftFunctor (n : ℤ) :
    (shiftFunctor (R := R) (C := C) n).IsQuasiEquivalence := by
  rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
  refine ⟨EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance, ⟨fun Y ↦ ?_⟩⟩
  obtain ⟨Y, rfl⟩ := DGHomotopyCategory.of_surjective R Y
  refine ⟨DGHomotopyCategory.of R ⟨Y.obj, Y.shift - n⟩, ⟨eqToIso ?_⟩⟩
  change DGHomotopyCategory.of R ⟨Y.obj, Y.shift - n + n⟩ = DGHomotopyCategory.of R Y
  congr 1; exact DGShiftClosure.ext rfl (sub_add_cancel Y.shift n)

end DGShiftClosure

namespace DGAdditiveClosure
variable {R : Type v} [CommRing R] {C : Type u₁} [DGCategory R C]

/-- The one-term embedding `X ↦ X` into the additive closure is quasi-fully faithful. -/
@[simp] theorem isQuasiFullyFaithful_embedding :
    (embedding (R := R) (C := C)).IsQuasiFullyFaithful :=
  EnrichedFunctor.isQuasiFullyFaithful_of_isIso_map fun _ _ ↦ inferInstance

end DGAdditiveClosure
end TauCeti

namespace CategoryTheory.EnrichedFunctor
open TauCeti
section Envelopes
variable {R : Type v} [CommRing R] {C : Type u₁} {D : Type u₂}
  [DGCategory R C] [DGCategory R D]

private noncomputable def dgShiftClosureHomComplexIso {E : Type*} [DGCategory R E]
    (X Y : DGShiftClosure E) : dgHomComplex R X Y ≅
      (CochainComplex.shiftFunctor (ModuleCat.{v} R) (Y.shift - X.shift)).obj
        (dgHomComplex R X.obj Y.obj) :=
  Hom.isoOfComponents (fun p ↦ (DGShiftClosure.dgHomEquiv R X Y p).toModuleIso) <| by
    rintro p q rfl; ext f; exact (DGShiftClosure.dgHomEquiv_dgDifferential R p f).symm

private lemma quasiIso_shiftClosure_map_iff
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) (X Y : DGShiftClosure C) :
    QuasiIso (F.mapDGShiftClosure.map X Y) ↔ QuasiIso (F.map X.obj Y.obj) := by
  let eX := dgShiftClosureHomComplexIso (R := R) X Y
  let eY := dgShiftClosureHomComplexIso (R := R)
    (F.mapDGShiftClosure.obj X) (F.mapDGShiftClosure.obj Y)
  have hcomm : F.mapDGShiftClosure.map X Y ≫ eY.hom =
      eX.hom ≫ (CochainComplex.shiftFunctor (ModuleCat.{v} R) (Y.shift - X.shift)).map
        (F.map X.obj Y.obj) := by
    ext p f
    have hlhs : ((F.mapDGShiftClosure.map X Y ≫ eY.hom).f p).hom f =
        DGShiftClosure.dgHomEquiv R (F.mapDGShiftClosure.obj X) (F.mapDGShiftClosure.obj Y) p
          (F.mapDGShiftClosure.dgMap p f) := by
      rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        ← EnrichedFunctor.dgMap_apply]; rfl
    have hrhs : ((eX.hom ≫ (CochainComplex.shiftFunctor (ModuleCat.{v} R)
          (Y.shift - X.shift)).map (F.map X.obj Y.obj)).f p).hom f =
        F.dgMap (p + (Y.shift - X.shift)) (DGShiftClosure.dgHomEquiv R X Y p f) := by
      rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        CochainComplex.shiftFunctor_map_f, ← EnrichedFunctor.dgMap_apply]; rfl
    rw [hlhs, hrhs, EnrichedFunctor.dgMap_mapDGShiftClosure,
      EnrichedFunctor.dgHomEquiv_mapDGShiftClosureHom]
  rw [← quasiIso_iff_comp_right (F.mapDGShiftClosure.map X Y) eY.hom, hcomm,
    quasiIso_iff_comp_left eX.hom]
  exact CochainComplex.quasiIso_shift_iff (F.map X.obj Y.obj) (Y.shift - X.shift)

/-- **Shift-closure quasi-full-faithfulness**: `F.mapDGShiftClosure` is quasi-fully faithful if and
only if `F` is quasi-fully faithful. -/
@[simp] theorem isQuasiFullyFaithful_mapDGShiftClosure_iff
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGShiftClosure.IsQuasiFullyFaithful ↔ F.IsQuasiFullyFaithful :=
  ⟨fun h ↦ isQuasiFullyFaithful_of_forall_quasiIso fun X Y ↦
      (quasiIso_shiftClosure_map_iff F ⟨X, 0⟩ ⟨Y, 0⟩).mp
        (quasiIso_map_of_isQuasiFullyFaithful h ⟨X, 0⟩ ⟨Y, 0⟩),
    fun h ↦ isQuasiFullyFaithful_of_forall_quasiIso fun X Y ↦
      (quasiIso_shiftClosure_map_iff F X Y).mpr
        (quasiIso_map_of_isQuasiFullyFaithful h X.obj Y.obj)⟩

/-- **Shift-closure quasi-equivalence invariance**. -/
theorem IsQuasiEquivalence.mapDGShiftClosure
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiEquivalence) : F.mapDGShiftClosure.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_forall]
  refine ⟨(isQuasiFullyFaithful_mapDGShiftClosure_iff F).mpr hF.isQuasiFullyFaithful, fun Y ↦ ?_⟩
  obtain ⟨X, ⟨e⟩⟩ := hF.essentiallySurjective Y.obj
  let K := (DGShiftClosure.ι (R := R) (C := D)).mapDGHomotopyCategory ⋙
    (DGShiftClosure.shiftFunctor (R := R) (C := D) Y.shift).mapDGHomotopyCategory
  have heq : ∀ Z : D, K.obj (DGHomotopyCategory.of R Z) =
      DGHomotopyCategory.of R (⟨Z, Y.shift⟩ : DGShiftClosure D) := fun Z ↦ by
    change DGHomotopyCategory.of R (⟨Z, 0 + Y.shift⟩ : DGShiftClosure D) = _
    congr 1; exact DGShiftClosure.ext rfl (zero_add Y.shift)
  exact ⟨⟨X, Y.shift⟩, ⟨eqToIso (heq (F.obj X)).symm ≪≫ K.mapIso e ≪≫ eqToIso (heq Y.obj)⟩⟩

private noncomputable def dgAdditiveClosureEntryMap {E : Type*} [DGCategory R E]
    (M N : DGAdditiveClosure E) (i : M.ι) (j : N.ι) :
    dgHomComplex R M N ⟶ dgHomComplex R (M.X i) (N.X j) where
  f n := ModuleCat.ofHom <|
    LinearMap.proj j ∘ₗ LinearMap.proj i ∘ₗ (DGAdditiveClosure.dgHomEquiv R M N n).toLinearMap
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq; ext f
    exact (DGAdditiveClosure.dgHomEquiv_dgDifferential R p f i j).symm

private noncomputable def dgAdditiveClosureEntryLift {E : Type*} [DGCategory R E]
    (M N : DGAdditiveClosure E) [DecidableEq M.ι] [DecidableEq N.ι] (i₀ : M.ι) (j₀ : N.ι) :
    dgHomComplex R (M.X i₀) (N.X j₀) ⟶ dgHomComplex R M N where
  f n := ModuleCat.ofHom <|
    (DGAdditiveClosure.dgHomEquiv R M N n).symm.toLinearMap ∘ₗ
      LinearMap.single R (fun i ↦ ∀ j, DGHom R n (M.X i) (N.X j)) i₀ ∘ₗ
        LinearMap.single R (fun j ↦ DGHom R n (M.X i₀) (N.X j)) j₀
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    ext u; apply (DGAdditiveClosure.dgHomEquiv R M N (p + 1)).injective; funext i j
    change DGAdditiveClosure.dgHomEquiv R M N (p + 1)
      (dgDifferential R p ((DGAdditiveClosure.dgHomEquiv R M N p).symm
        (Pi.single i₀ (Pi.single j₀ u)))) i j =
      DGAdditiveClosure.dgHomEquiv R M N (p + 1)
        ((DGAdditiveClosure.dgHomEquiv R M N (p + 1)).symm
          (Pi.single i₀ (Pi.single j₀ (dgDifferential R p u)))) i j
    rw [DGAdditiveClosure.dgHomEquiv_dgDifferential, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne j j₀ with rfl | hj <;> simp [*]
    · simp [Pi.single_eq_of_ne hi]

private lemma dgAdditiveClosure_entryMap_map {E E' : Type*} [DGCategory R E] [DGCategory R E']
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) E E')
    (M N : DGAdditiveClosure E) (i : M.ι) (j : N.ι) :
    G.mapDGAdditiveClosure.map M N ≫
        dgAdditiveClosureEntryMap (R := R) (G.mapDGAdditiveClosure.obj M)
          (G.mapDGAdditiveClosure.obj N) i j =
      dgAdditiveClosureEntryMap (R := R) M N i j ≫ G.map (M.X i) (N.X j) := by
  refine HomologicalComplex.Hom.ext <| funext fun k ↦ ModuleCat.hom_ext <| LinearMap.ext fun f ↦ ?_
  have hlhs : (((G.mapDGAdditiveClosure.map M N ≫
      dgAdditiveClosureEntryMap (R := R) (G.mapDGAdditiveClosure.obj M)
        (G.mapDGAdditiveClosure.obj N) i j).f k).hom f) =
    DGAdditiveClosure.dgHomEquiv R (G.mapDGAdditiveClosure.obj M) (G.mapDGAdditiveClosure.obj N) k
      (G.mapDGAdditiveClosure.dgMap k f) i j := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← EnrichedFunctor.dgMap_apply]; rfl
  have hrhs : (((dgAdditiveClosureEntryMap (R := R) M N i j ≫ G.map (M.X i) (N.X j)).f k).hom f) =
      G.dgMap k (DGAdditiveClosure.dgHomEquiv R M N k f i j) := by
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
      ← EnrichedFunctor.dgMap_apply]; rfl
  rw [hlhs, hrhs, EnrichedFunctor.dgMap_mapDGAdditiveClosure,
    EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom]

private lemma sum_f_hom_apply {K L : CochainComplex (ModuleCat.{v} R) ℤ} {ι : Type*}
    (s : Finset ι) (φ : ι → (K ⟶ L)) (k : ℤ) (f : K.X k) :
    ((∑ a ∈ s, φ a).f k).hom f = ∑ a ∈ s, ((φ a).f k).hom f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, HomologicalComplex.add_f_apply, ModuleCat.hom_add,
      LinearMap.add_apply, ih, Finset.sum_insert ha]

private lemma sum_entryMap_comp_entryLift {E : Type*} [DGCategory R E]
    (M N : DGAdditiveClosure E) [DecidableEq M.ι] [DecidableEq N.ι] :
    ∑ i : M.ι, ∑ j : N.ι,
      dgAdditiveClosureEntryMap (R := R) M N i j ≫
        dgAdditiveClosureEntryLift (R := R) M N i j = 𝟙 _ := by
  ext k f; apply (DGAdditiveClosure.dgHomEquiv R M N k).injective; funext i₀ j₀
  have hlhs : ∀ i : M.ι, ((∑ j : N.ι, dgAdditiveClosureEntryMap (R := R) M N i j ≫
      dgAdditiveClosureEntryLift (R := R) M N i j).f k).hom f =
      ∑ j : N.ι, ((dgAdditiveClosureEntryMap (R := R) M N i j ≫
        dgAdditiveClosureEntryLift (R := R) M N i j).f k).hom f :=
    fun _ ↦ sum_f_hom_apply Finset.univ _ k f
  rw [sum_f_hom_apply, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single i₀]
  · rw [hlhs i₀, map_sum, Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single j₀]
    · rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      change DGAdditiveClosure.dgHomEquiv R M N k ((DGAdditiveClosure.dgHomEquiv R M N k).symm
        (Pi.single i₀ (Pi.single j₀ (DGAdditiveClosure.dgHomEquiv R M N k f i₀ j₀)))) i₀ j₀ = _
      simp
    · intro j _ hj; rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      change DGAdditiveClosure.dgHomEquiv R M N k ((DGAdditiveClosure.dgHomEquiv R M N k).symm
        (Pi.single i₀ (Pi.single j (DGAdditiveClosure.dgHomEquiv R M N k f i₀ j)))) i₀ j₀ = 0
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  · intro i _ hi; rw [hlhs i, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    change DGAdditiveClosure.dgHomEquiv R M N k ((DGAdditiveClosure.dgHomEquiv R M N k).symm
      (Pi.single i (Pi.single j (DGAdditiveClosure.dgHomEquiv R M N k f i j)))) i₀ j₀ = 0
    simp [Pi.single_eq_of_ne (Ne.symm hi)]
  · simp

private lemma isIso_dgAdditiveClosureEntryMap_subsingleton {E : Type*} [DGCategory R E]
    (M N : DGAdditiveClosure E) [Subsingleton M.ι] [Subsingleton N.ι] (i₀ : M.ι) (j₀ : N.ι) :
    IsIso (dgAdditiveClosureEntryMap (R := R) M N i₀ j₀) := by
  classical
  refine ⟨⟨dgAdditiveClosureEntryLift (R := R) M N i₀ j₀, ?_, ?_⟩⟩
  · simpa [Fintype.sum_subsingleton _ i₀, Fintype.sum_subsingleton _ j₀] using
      sum_entryMap_comp_entryLift (R := R) M N
  · ext k u; rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
    change DGAdditiveClosure.dgHomEquiv R M N k
      ((DGAdditiveClosure.dgHomEquiv R M N k).symm (Pi.single i₀ (Pi.single j₀ u))) i₀ j₀ = u; simp

private lemma quasiIso_addEmb_iff {E E' : Type*} [DGCategory R E] [DGCategory R E']
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) E E') (M N : E) :
    QuasiIso (G.mapDGAdditiveClosure.map ((DGAdditiveClosure.embedding R).obj M)
      ((DGAdditiveClosure.embedding R).obj N)) ↔ QuasiIso (G.map M N) := by
  let AM : DGAdditiveClosure E := (DGAdditiveClosure.embedding R).obj M
  let AN : DGAdditiveClosure E := (DGAdditiveClosure.embedding R).obj N
  have : Subsingleton AM.ι := inferInstanceAs (Subsingleton PUnit)
  have : Subsingleton AN.ι := inferInstanceAs (Subsingleton PUnit)
  have := isIso_dgAdditiveClosureEntryMap_subsingleton (R := R) AM AN PUnit.unit PUnit.unit
  have := isIso_dgAdditiveClosureEntryMap_subsingleton (R := R) (G.mapDGAdditiveClosure.obj AM)
    (G.mapDGAdditiveClosure.obj AN) PUnit.unit PUnit.unit
  rw [← quasiIso_iff_comp_right (G.mapDGAdditiveClosure.map AM AN)
      (dgAdditiveClosureEntryMap (R := R) (G.mapDGAdditiveClosure.obj AM)
        (G.mapDGAdditiveClosure.obj AN) PUnit.unit PUnit.unit),
    dgAdditiveClosure_entryMap_map G AM AN PUnit.unit PUnit.unit,
    quasiIso_iff_comp_left (dgAdditiveClosureEntryMap (R := R) AM AN PUnit.unit PUnit.unit)]
  exact Iff.rfl

private lemma homologyMap_sum_hom {K L : CochainComplex (ModuleCat.{v} R) ℤ} {ι : Type*}
    (s : Finset ι) (φ : ι → (K ⟶ L)) (n : ℤ) (x : K.homology n) :
    (homologyMap (∑ a ∈ s, φ a) n).hom x = ∑ a ∈ s, (homologyMap (φ a) n).hom x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, homologyMap_add, ModuleCat.hom_add, LinearMap.add_apply, ih,
      Finset.sum_insert ha]

/-- **Additive-closure quasi-full-faithfulness**: `G.mapDGAdditiveClosure` is quasi-fully faithful
if and only if `G` is quasi-fully faithful. -/
@[simp] theorem isQuasiFullyFaithful_mapDGAdditiveClosure_iff
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    G.mapDGAdditiveClosure.IsQuasiFullyFaithful ↔ G.IsQuasiFullyFaithful := by
  classical
  refine ⟨fun hAdd ↦ isQuasiFullyFaithful_of_forall_quasiIso fun X Y ↦
    (quasiIso_addEmb_iff G X Y).mp (quasiIso_map_of_isQuasiFullyFaithful hAdd _ _), fun hG ↦ ?_⟩
  rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]; intro M N n
  let GM := G.mapDGAdditiveClosure.obj M; let GN := G.mapDGAdditiveClosure.obj N
  let μ : dgHomComplex R M N ⟶ dgHomComplex R GM GN := G.mapDGAdditiveClosure.map M N
  have hLiftMap : ∀ (i₀ : M.ι) (j₀ : N.ι),
      dgAdditiveClosureEntryLift (R := R) M N i₀ j₀ ≫ μ =
        G.map (M.X i₀) (N.X j₀) ≫ dgAdditiveClosureEntryLift (R := R) GM GN i₀ j₀ := by
    intro i₀ j₀; ext k u; apply (DGAdditiveClosure.dgHomEquiv R GM GN k).injective; funext i j
    have hlhs : DGAdditiveClosure.dgHomEquiv R GM GN k
        (((dgAdditiveClosureEntryLift (R := R) M N i₀ j₀ ≫ μ).f k).hom u) i j =
      G.dgMap k (DGAdditiveClosure.dgHomEquiv R M N k
        ((DGAdditiveClosure.dgHomEquiv R M N k).symm (Pi.single i₀ (Pi.single j₀ u))) i j) := by
      rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        ← EnrichedFunctor.dgMap_apply, EnrichedFunctor.dgMap_mapDGAdditiveClosure,
        EnrichedFunctor.dgHomEquiv_mapDGAdditiveClosureHom]; rfl
    have hrhs : DGAdditiveClosure.dgHomEquiv R GM GN k
        (((G.map (M.X i₀) (N.X j₀) ≫
          dgAdditiveClosureEntryLift (R := R) GM GN i₀ j₀).f k).hom u) i j =
      DGAdditiveClosure.dgHomEquiv R GM GN k
        ((DGAdditiveClosure.dgHomEquiv R GM GN k).symm
          (Pi.single (M := fun i ↦ ∀ j : N.ι, DGHom R k (G.obj (M.X i)) (G.obj (N.X j))) i₀
            (Pi.single (M := fun j : N.ι ↦ DGHom R k (G.obj (M.X i₀)) (G.obj (N.X j))) j₀
              (G.dgMap k u)))) i j := by
      rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        ← EnrichedFunctor.dgMap_apply]; rfl
    rw [hlhs, hrhs, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rcases eq_or_ne i i₀ with rfl | hi
    · rcases eq_or_ne j j₀ with rfl | hj <;> simp [*]
    · simp [Pi.single_eq_of_ne hi]
  let hμ : (dgHomComplex R M N).homology n ⟶ (dgHomComplex R GM GN).homology n := homologyMap μ n
  let invHom : (dgHomComplex R GM GN).homology n ⟶ (dgHomComplex R M N).homology n :=
    ∑ i : M.ι, ∑ j : N.ι,
      homologyMap (dgAdditiveClosureEntryMap (R := R) GM GN i j) n ≫
        (have := hG.isIso_homologyMap (M.X i) (N.X j) n
         inv (homologyMap (G.map (M.X i) (N.X j)) n)) ≫
        homologyMap (dgAdditiveClosureEntryLift (R := R) M N i j) n
  change IsIso hμ; refine ⟨⟨invHom, ?_, ?_⟩⟩
  · have hterm : ∀ (i : M.ι) (j : N.ι),
        hμ ≫ homologyMap (dgAdditiveClosureEntryMap (R := R) GM GN i j) n ≫
          (have := hG.isIso_homologyMap (M.X i) (N.X j) n
           inv (homologyMap (G.map (M.X i) (N.X j)) n)) ≫
          homologyMap (dgAdditiveClosureEntryLift (R := R) M N i j) n =
        homologyMap (dgAdditiveClosureEntryMap (R := R) M N i j ≫
          dgAdditiveClosureEntryLift (R := R) M N i j) n := fun i j ↦ by
      have := hG.isIso_homologyMap (M.X i) (N.X j) n; change homologyMap μ n ≫ _ = _
      rw [← Category.assoc, ← homologyMap_comp, dgAdditiveClosure_entryMap_map G M N i j,
        homologyMap_comp, Category.assoc, IsIso.hom_inv_id_assoc, homologyMap_comp]
    ext x
    have hsum := congrArg (fun φ : dgHomComplex R M N ⟶ dgHomComplex R M N ↦
      (homologyMap φ n).hom x) (sum_entryMap_comp_entryLift (R := R) M N)
    rw [homologyMap_id, ModuleCat.id_apply, homologyMap_sum_hom] at hsum
    simp only [invHom, Preadditive.comp_sum, hterm, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.id_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ (homologyMap_sum_hom Finset.univ _ n x).symm).trans hsum
  · have hterm : ∀ (i : M.ι) (j : N.ι),
        (homologyMap (dgAdditiveClosureEntryMap (R := R) GM GN i j) n ≫
          (have := hG.isIso_homologyMap (M.X i) (N.X j) n
           inv (homologyMap (G.map (M.X i) (N.X j)) n)) ≫
          homologyMap (dgAdditiveClosureEntryLift (R := R) M N i j) n) ≫ hμ =
        homologyMap (dgAdditiveClosureEntryMap (R := R) GM GN i j ≫
          dgAdditiveClosureEntryLift (R := R) GM GN i j) n := fun i j ↦ by
      have := hG.isIso_homologyMap (M.X i) (N.X j) n; change _ ≫ homologyMap μ n = _
      rw [Category.assoc, Category.assoc, ← homologyMap_comp, hLiftMap i j, homologyMap_comp,
        IsIso.inv_hom_id_assoc, homologyMap_comp]
    ext y
    have hsum := congrArg (fun φ : dgHomComplex R GM GN ⟶ dgHomComplex R GM GN ↦
      (homologyMap φ n).hom y) (sum_entryMap_comp_entryLift (R := R) GM GN)
    rw [homologyMap_id, ModuleCat.id_apply, homologyMap_sum_hom] at hsum
    simp only [invHom, Preadditive.sum_comp, hterm, ModuleCat.hom_sum, LinearMap.sum_apply,
      ModuleCat.id_apply]
    exact (Finset.sum_congr rfl fun i _ ↦ (homologyMap_sum_hom Finset.univ _ n y).symm).trans hsum

private lemma dgAdditiveClosure_diag_comp_eq_id {ι : Type} [Fintype ι] [DecidableEq ι]
    (XM XN : ι → D) (φ : ∀ i, DGHom R 0 (XM i) (XN i)) (ψ : ∀ i, DGHom R 0 (XN i) (XM i))
    (u : ∀ i, DGHom R (-1) (XM i) (XM i))
    (hu : ∀ i, dgDifferential R (-1) (u i) = dgCompZero R (φ i) (ψ i) - dgId R (XM i)) :
    let M' : DGAdditiveClosure D := ⟨ι, XM⟩; let N' : DGAdditiveClosure D := ⟨ι, XN⟩
    let Φ : DGHom R 0 M' N' := (DGAdditiveClosure.dgHomEquiv R M' N' 0).symm
      fun i ↦ Pi.single i (φ i)
    let Ψ : DGHom R 0 N' M' := (DGAdditiveClosure.dgHomEquiv R N' M' 0).symm
      fun i ↦ Pi.single i (ψ i)
    ∀ (hΦ : Φ ∈ dgCycles R M' N') (hΨ : Ψ ∈ dgCycles R N' M'),
      DGHomotopyCategory.homOf R Φ hΦ ≫ DGHomotopyCategory.homOf R Ψ hΨ =
        𝟙 (DGHomotopyCategory.of R M') := by
  intro M' N' Φ Ψ hΦ hΨ
  rw [DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId R M',
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries]
  refine ⟨(DGAdditiveClosure.dgHomEquiv R M' M' (-1)).symm fun i ↦ Pi.single i (u i),
    DGAdditiveClosure.dgHom_ext R fun i k ↦ ?_⟩
  change DGAdditiveClosure.dgHomEquiv R M' M' (-1 + 1) (dgDifferential R (-1) _) i k =
    DGAdditiveClosure.dgHomEquiv R M' M' 0 (dgCompZero R Φ Ψ - dgId R M') i k
  rw [DGAdditiveClosure.dgHomEquiv_dgDifferential, map_sub, Pi.sub_apply, Pi.sub_apply,
    dgCompZero_def, DGAdditiveClosure.dgHomEquiv_dgComp, LinearEquiv.apply_symm_apply]
  rcases eq_or_ne i k with rfl | hik
  · rw [DGAdditiveClosure.dgHomEquiv_dgId_self, Pi.single_eq_same, hu i, Finset.sum_eq_single i]
    · simp [Φ, Ψ, dgCompZero_def]; rfl
    · intro j _ hj; simp [Φ, Pi.single_eq_of_ne hj]
    · simp
  · rw [DGAdditiveClosure.dgHomEquiv_dgId_of_ne R M' hik, Pi.single_eq_of_ne (Ne.symm hik),
      map_zero, Finset.sum_eq_zero, zero_sub, neg_zero]
    intro j _; rcases eq_or_ne j i with rfl | hji
    · simp [Ψ, Pi.single_eq_of_ne (Ne.symm hik)]
    · simp [Φ, Pi.single_eq_of_ne hji]

/-- **Additive-closure quasi-equivalence invariance**. -/
theorem IsQuasiEquivalence.mapDGAdditiveClosure
    {G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hG : G.IsQuasiEquivalence) : G.mapDGAdditiveClosure.IsQuasiEquivalence := by
  classical
  rw [isQuasiEquivalence_iff_forall]
  refine ⟨(isQuasiFullyFaithful_mapDGAdditiveClosure_iff G).mpr hG.isQuasiFullyFaithful, fun N ↦ ?_⟩
  cases N with
  | mk ι XN =>
    choose X hX using fun i : ι ↦ hG.essentiallySurjective (XN i)
    let XM : ι → D := fun i ↦ G.obj (X i)
    choose φ hφ hφ_eq using fun i : ι ↦ DGHomotopyCategory.exists_homOf_eq R (hX i).some.hom
    have hInv := fun i : ι ↦ exists_homotopy_inv_of_isIso_homOf R (φ i) (hφ i)
      ((hφ_eq i) ▸ inferInstance)
    choose ψ hψ u v hu hv using hInv
    have hDiagCyc : ∀ {A B : ι → D} (θ : ∀ i, DGHom R 0 (A i) (B i))
        (_ : ∀ i, θ i ∈ dgCycles R (A i) (B i)),
        (DGAdditiveClosure.dgHomEquiv R (⟨ι, A⟩ : DGAdditiveClosure D) ⟨ι, B⟩ 0).symm
          (fun i ↦ Pi.single i (θ i)) ∈ dgCycles R ⟨ι, A⟩ ⟨ι, B⟩ := fun θ hθ ↦
      (mem_dgCycles R).mpr <| DGAdditiveClosure.dgHom_ext R fun i j ↦ by
        rw [DGAdditiveClosure.dgHomEquiv_dgDifferential, map_zero, Pi.zero_apply, Pi.zero_apply,
          LinearEquiv.apply_symm_apply]
        rcases eq_or_ne j i with rfl | hji
        · rw [Pi.single_eq_same]; exact (mem_dgCycles R).mp (hθ j)
        · rw [Pi.single_eq_of_ne hji, map_zero]
    have hΦ := hDiagCyc φ hφ; have hΨ := hDiagCyc ψ hψ
    exact ⟨⟨ι, X⟩, ⟨{
      hom := DGHomotopyCategory.homOf R _ hΦ, inv := DGHomotopyCategory.homOf R _ hΨ
      hom_inv_id := dgAdditiveClosure_diag_comp_eq_id XM XN φ ψ u hu hΦ hΨ
      inv_hom_id := dgAdditiveClosure_diag_comp_eq_id XN XM ψ φ v hv hΨ hΦ }⟩⟩

private lemma bijective_map_iff_of_iso {T₁ T₂ : Type*} [Category* T₁] [Category* T₂]
    (K : T₁ ⥤ T₂) {A A' B B' : T₁} (eA : A ≅ A') (eB : B ≅ B') :
    Function.Bijective (K.map : (A ⟶ B) → (K.obj A ⟶ K.obj B)) ↔
      Function.Bijective (K.map : (A' ⟶ B') → (K.obj A' ⟶ K.obj B')) := by
  let φ₁ : (A ⟶ B) ≃ (A' ⟶ B') := Iso.homCongr eA eB
  let φ₂ : (K.obj A ⟶ K.obj B) ≃ (K.obj A' ⟶ K.obj B') := Iso.homCongr (K.mapIso eA) (K.mapIso eB)
  have hcomm : (K.map : (A' ⟶ B') → _) ∘ φ₁ = φ₂ ∘ (K.map : (A ⟶ B) → _) := by
    funext f; change K.map (eA.inv ≫ f ≫ eB.hom) = K.map eA.inv ≫ K.map f ≫ K.map eB.hom; simp
  rw [← φ₂.bijective.of_comp_iff' (K.map : (A ⟶ B) → _), ← hcomm,
    φ₁.bijective.of_comp_iff (K.map : (A' ⟶ B') → _)]

private lemma isTriangulated_coyoneda {T₁ : Type*} [Category* T₁] [HasZeroObject T₁]
    [Preadditive T₁] [HasShift T₁ ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor T₁ n).Additive]
    [Pretriangulated T₁]
    {T₂ : Type*} [Category* T₂] [HasZeroObject T₂] [Preadditive T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (K : T₁ ⥤ T₂) [K.Additive] [K.CommShift ℤ] [K.IsTriangulated] (X : T₁) :
    let S : ObjectProperty T₁ := fun Y ↦ ∀ n : ℤ,
      Function.Bijective (K.map : (X ⟶ Y⟦n⟧) → (K.obj X ⟶ K.obj (Y⟦n⟧)))
    S.IsTriangulated ∧ S.IsClosedUnderIsomorphisms := by
  intro S
  have hIso : S.IsClosedUnderIsomorphisms := ⟨fun {Y₁ Y₂} e hY₁ n ↦
    (bijective_map_iff_of_iso K (Iso.refl X) ((CategoryTheory.shiftFunctor T₁ n).mapIso e)).mp
      (hY₁ n)⟩
  have hZero : S.ContainsZero := ⟨⟨0, isZero_zero T₁, fun n ↦ by
    have hZ₁ : IsZero ((0 : T₁)⟦n⟧) := Functor.map_isZero _ (isZero_zero T₁)
    have hZ₂ : IsZero (K.obj ((0 : T₁)⟦n⟧)) := K.map_isZero hZ₁
    exact ⟨fun u v _ ↦ hZ₁.eq_of_tgt u v, fun w ↦ ⟨0, hZ₂.eq_of_tgt _ w⟩⟩⟩⟩
  have hShiftFun : ∀ (a : ℤ) {Y : T₁}, S Y → S (Y⟦a⟧) := fun a {Y} hY n ↦
    (bijective_map_iff_of_iso K (Iso.refl X)
      ((shiftFunctorAdd' T₁ a n (a + n) rfl).app Y)).mp (hY (a + n))
  have hShift : S.IsStableUnderShift ℤ := ⟨fun a ↦ ⟨fun Y hY ↦ hShiftFun a hY⟩⟩
  have hClosed₂ : S.IsTriangulatedClosed₂ := ⟨fun T hT h₁ h₃ ↦
    ObjectProperty.le_isoClosure S _ fun n ↦ by
      let Tn : Triangle T₁ := (Triangle.shiftFunctor T₁ n).obj T
      have hTn : Tn ∈ distTriang T₁ := Triangle.shift_distinguished T hT n
      have hKTn : K.mapTriangle.obj Tn ∈ distTriang T₂ := K.map_distinguished Tn hTn
      have hb₁ : Function.Bijective (K.map : (X ⟶ Tn.obj₁) → _) := h₁ n
      have hb₃ : Function.Bijective (K.map : (X ⟶ Tn.obj₃) → _) := h₃ n
      have hb₁_shift : Function.Bijective (K.map : (X ⟶ Tn.obj₁⟦(1 : ℤ)⟧) → _) := hShiftFun n h₁ 1
      have hb₃_inv : Function.Bijective
          (K.map : (X ⟶ Tn.invRotate.obj₁) → (K.obj X ⟶ K.obj Tn.invRotate.obj₁)) :=
        hShiftFun n h₃ (-1)
      change Function.Bijective (K.map : (X ⟶ Tn.obj₂) → (K.obj X ⟶ K.obj Tn.obj₂))
      refine ⟨fun u v huv ↦ ?_, fun (y₂ : K.obj X ⟶ K.obj Tn.obj₂) ↦ ?_⟩
      · suffices h0 : u - v = 0 from sub_eq_zero.mp h0
        have hmap0 : K.map (u - v) = 0 := by rw [K.map_sub, sub_eq_zero]; exact huv
        obtain ⟨x₁, hx₁⟩ := Triangle.coyoneda_exact₂ Tn hTn (u - v) <| hb₃.1 <| by
          rw [K.map_zero, K.map_comp, hmap0, zero_comp]
        have hx₁_comp : K.map x₁ ≫ (K.mapTriangle.obj Tn).invRotate.mor₂ = 0 := by
          change K.map x₁ ≫ K.map Tn.mor₁ = 0; rw [← K.map_comp, ← hx₁, hmap0]
        obtain ⟨y₀, hy₀⟩ := Triangle.coyoneda_exact₂ (K.mapTriangle.obj Tn).invRotate
          (inv_rot_of_distTriang _ hKTn) (K.map x₁) hx₁_comp
        let φRot : (K.mapTriangle.obj Tn).invRotate ⟶ K.mapTriangle.obj Tn.invRotate :=
          (K.mapTriangleInvRotateIso.app Tn).hom
        obtain ⟨x₀, hx₀⟩ := hb₃_inv.2 (y₀ ≫ φRot.hom₁)
        have hcomm_rot : K.map (x₀ ≫ Tn.invRotate.mor₁) = K.map x₁ := by
          have hc₁ : φRot.hom₁ ≫ (K.mapTriangle.obj Tn.invRotate).mor₁ =
              (K.mapTriangle.obj Tn).invRotate.mor₁ := φRot.comm₁.symm.trans (Category.comp_id _)
          have hstep : K.map (x₀ ≫ Tn.invRotate.mor₁) =
              (y₀ ≫ φRot.hom₁) ≫ (K.mapTriangle.obj Tn.invRotate).mor₁ := by
            rw [K.map_comp, hx₀]; rfl
          exact hstep.trans (((Category.assoc _ _ _).trans (congrArg (y₀ ≫ ·) hc₁)).trans hy₀.symm)
        rw [hx₁, (hb₁.1 hcomm_rot).symm]
        change (x₀ ≫ Tn.invRotate.mor₁) ≫ Tn.invRotate.mor₂ = 0
        rw [Category.assoc, comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hTn), comp_zero]
      · obtain ⟨x₃, hx₃⟩ := hb₃.2 (y₂ ≫ K.map Tn.mor₂)
        have hx₃_zero : x₃ ≫ Tn.mor₃ = 0 := hb₁_shift.1 <| by
          rw [K.map_zero, K.map_comp]
          apply (cancel_mono ((K.commShiftIso (1 : ℤ)).hom.app Tn.obj₁)).mp
          rw [zero_comp, Category.assoc]
          change K.map x₃ ≫ (K.mapTriangle.obj Tn).mor₃ = 0
          have hx₃' : K.map x₃ = y₂ ≫ (K.mapTriangle.obj Tn).mor₂ := hx₃
          rw [hx₃', Category.assoc, comp_distTriang_mor_zero₂₃ _ hKTn, comp_zero]
        obtain ⟨x₂, hx₂⟩ := Triangle.coyoneda_exact₃ Tn hTn x₃ hx₃_zero
        have hdiff : (y₂ - K.map x₂) ≫ (K.mapTriangle.obj Tn).mor₂ = 0 := by
          change (y₂ - K.map x₂) ≫ K.map Tn.mor₂ = 0
          rw [Preadditive.sub_comp, ← K.map_comp, ← hx₂, hx₃, sub_self]
        obtain ⟨y₁, hy₁⟩ := Triangle.coyoneda_exact₂ (K.mapTriangle.obj Tn) hKTn
          (y₂ - K.map x₂) hdiff
        obtain ⟨x₁, hx₁⟩ := hb₁.2 y₁
        refine ⟨x₂ + x₁ ≫ Tn.mor₁, ?_⟩; rw [K.map_add, K.map_comp, hx₁]
        have hy₁' : y₂ - K.map x₂ = y₁ ≫ K.map Tn.mor₁ := hy₁; rw [← hy₁', add_sub_cancel]⟩
  exact ⟨{}, hIso⟩

private lemma isTriangulated_yoneda {T₁ : Type*} [Category* T₁] [HasZeroObject T₁]
    [Preadditive T₁] [HasShift T₁ ℤ] [∀ n : ℤ, (CategoryTheory.shiftFunctor T₁ n).Additive]
    [Pretriangulated T₁]
    {T₂ : Type*} [Category* T₂] [HasZeroObject T₂] [Preadditive T₂] [HasShift T₂ ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor T₂ n).Additive] [Pretriangulated T₂]
    (K : T₁ ⥤ T₂) [K.Additive] [K.CommShift ℤ] [K.IsTriangulated] (Y : T₁) :
    let S : ObjectProperty T₁ := fun X ↦ ∀ m : ℤ,
      Function.Bijective (K.map : (X⟦m⟧ ⟶ Y) → (K.obj (X⟦m⟧) ⟶ K.obj Y))
    S.IsTriangulated ∧ S.IsClosedUnderIsomorphisms := by
  intro S
  let S_op : ObjectProperty T₁ᵒᵖ := fun X ↦ ∀ n : ℤ,
    Function.Bijective (K.op.map : (Opposite.op Y ⟶ X⟦n⟧) → _)
  have ⟨hTriOp, hIsoOp⟩ : S_op.IsTriangulated ∧ S_op.IsClosedUnderIsomorphisms :=
    isTriangulated_coyoneda K.op (Opposite.op Y)
  have hBijOp : ∀ (A B : T₁),
      Function.Bijective (K.op.map : (Opposite.op B ⟶ Opposite.op A) → _) ↔
        Function.Bijective (K.map : (A ⟶ B) → _) := fun A B ↦ by
    let e₁ : (A ⟶ B) ≃ (Opposite.op B ⟶ Opposite.op A) := Quiver.Hom.opEquiv
    let e₂ : (K.obj A ⟶ K.obj B) ≃ (K.op.obj (Opposite.op B) ⟶ K.op.obj (Opposite.op A)) :=
      Quiver.Hom.opEquiv
    have hcomm : (K.op.map : (Opposite.op B ⟶ Opposite.op A) → _) ∘ e₁ =
        e₂ ∘ (K.map : (A ⟶ B) → _) := rfl
    rw [← e₂.bijective.of_comp_iff' (K.map : (A ⟶ B) → _), ← hcomm,
      e₁.bijective.of_comp_iff (K.op.map : (Opposite.op B ⟶ Opposite.op A) → _)]
  have hEq : S = S_op.unop := by
    ext X; simp only [S, S_op, ObjectProperty.unop_iff]
    exact ⟨fun h n ↦ (hBijOp (X⟦-n⟧) Y).mpr (h (-n)), fun h m ↦
      (bijective_map_iff_of_iso K (eqToIso (by rw [neg_neg])) (Iso.refl Y)).mp
        ((hBijOp (X⟦-(-m)⟧) Y).mp (h (-m)))⟩
  rw [hEq]; exact ⟨inferInstance, inferInstance⟩

private noncomputable def dgHomTwistedShiftCochainIso {E : Type*} [DGCategory R E]
    (P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure E))) (n : ℤ) :
    (CochainComplex.shiftFunctor (ModuleCat.{v} R) n).obj (dgHomComplex R P Q) ≅
      dgHomComplex R P ((DGTwistedObject.shiftFunctor R n).obj Q) :=
  Hom.isoOfComponents (fun p ↦ LinearEquiv.toModuleIso
    { toFun u := (p * n).negOnePow • dgComp R u (DGTwistedObject.toShift Q n) (by omega)
      invFun v := (p * n).negOnePow • dgComp R v (DGTwistedObject.fromShift Q n) (by omega)
      left_inv u := by
        dsimp only; rw [units_smul_dgComp, smul_smul, Int.units_mul_self, one_smul,
          dgComp_assoc R u (DGTwistedObject.toShift Q n) (DGTwistedObject.fromShift Q n)
            (by omega) (neg_add_cancel n) (by omega),
          DGTwistedObject.dgComp_toShift_fromShift, dgComp_dgId]
      right_inv v := by
        dsimp only; rw [units_smul_dgComp, smul_smul, Int.units_mul_self, one_smul,
          dgComp_assoc R v (DGTwistedObject.fromShift Q n) (DGTwistedObject.toShift Q n)
            (by omega) (add_neg_cancel n) (by omega),
          DGTwistedObject.dgComp_fromShift_toShift, dgComp_dgId]
      map_add' u v := by rw [add_dgComp, smul_add]
      map_smul' r u := by rw [smul_dgComp, RingHom.id_apply, smul_comm] }) <| by
    rintro p q rfl; ext (u : DGHom R (p + n) P Q)
    change dgDifferential R p ((p * n).negOnePow •
        dgComp R u (DGTwistedObject.toShift Q n) (by omega)) =
      ((p + 1) * n).negOnePow •
        dgComp R (n.negOnePow • ((dgHomComplex R P Q).d (p + n) (p + 1 + n)).hom u)
          (DGTwistedObject.toShift Q n) (by omega)
    rw [map_zsmul_unit, units_smul_dgComp, smul_smul]
    have hleib := dgHomComplex_d_dgComp R (by omega : p + n + 1 = p + 1 + n)
      (rfl : -n + 1 = -n + 1) (by omega : p + 1 = p + 1) u
      (DGTwistedObject.toShift Q n) (by omega)
    have hd0 : ((dgHomComplex R Q ((DGTwistedObject.shiftFunctor R n).obj Q)).d (-n) (-n + 1)).hom
        (DGTwistedObject.toShift Q n) = 0 := DGTwistedObject.dgDifferential_toShift Q n
    rw [hd0, dgComp_zero, smul_zero, add_zero] at hleib
    change (p * n).negOnePow •
        ((dgHomComplex R P ((DGTwistedObject.shiftFunctor R n).obj Q)).d p (p + 1)).hom
          (dgComp R u (DGTwistedObject.toShift Q n) (by omega)) = _
    rw [hleib]; congr 1; rw [← Int.negOnePow_add, Int.negOnePow_eq_iff]; exact ⟨-n, by ring⟩

private lemma quasiIso_mapDGTwistedComplex_iff_bijective
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (P Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))) :
    QuasiIso (F.mapDGTwistedComplex.map P Q) ↔
      ∀ n : ℤ, Function.Bijective (F.mapDGTwistedComplex.mapDGHomotopyCategory.map :
        (DGHomotopyCategory.of R P ⟶ (DGHomotopyCategory.of R Q)⟦n⟧) → _) := by
  rw [quasiIso_iff]; refine forall_congr' fun n ↦ ?_
  let eC := dgHomTwistedShiftCochainIso (R := R) P Q n
  let eD := dgHomTwistedShiftCochainIso (R := R) (F.mapDGTwistedComplex.obj P)
    (F.mapDGTwistedComplex.obj Q) n
  let σHom := F.mapDGTwistedComplexShiftHom Q n
  let σInv := F.mapDGTwistedComplexShiftInv Q n
  have hσHom : σHom ∈ dgCycles R _ _ :=
    (mem_dgCycles R).mpr (F.dgDifferential_mapDGTwistedComplexShiftHom Q n)
  have hσInv : σInv ∈ dgCycles R _ _ :=
    (mem_dgCycles R).mpr (F.dgDifferential_mapDGTwistedComplexShiftInv Q n)
  let postHom := dgPostcompCochainMap R σHom hσHom (F.mapDGTwistedComplex.obj P)
  let postInv := dgPostcompCochainMap R σInv hσInv (F.mapDGTwistedComplex.obj P)
  have : IsIso postHom := ⟨⟨postInv, by
    ext k u; change dgComp R (dgComp R u σHom (add_zero k)) σInv (add_zero k) = u
    rw [dgComp_assoc R u σHom σInv (add_zero k) (add_zero 0) (by omega),
      F.dgComp_mapDGTwistedComplexShiftHom_mapDGTwistedComplexShiftInv Q n, dgComp_dgId], by
    ext k u; change dgComp R (dgComp R u σInv (add_zero k)) σHom (add_zero k) = u
    rw [dgComp_assoc R u σInv σHom (add_zero k) (add_zero 0) (by omega),
      F.dgComp_mapDGTwistedComplexShiftInv_mapDGTwistedComplexShiftHom Q n, dgComp_dgId]⟩⟩
  have hcomm : eC.hom ≫ F.mapDGTwistedComplex.map P ((DGTwistedObject.shiftFunctor R n).obj Q) ≫
      postHom =
      (CochainComplex.shiftFunctor (ModuleCat.{v} R) n).map (F.mapDGTwistedComplex.map P Q) ≫
        eD.hom := by
    ext p (u : DGHom R (p + n) P Q)
    have hlhs : ((eC.hom ≫ F.mapDGTwistedComplex.map P
        ((DGTwistedObject.shiftFunctor R n).obj Q) ≫ postHom).f p).hom u =
      dgComp R (F.mapDGTwistedComplex.dgMap p
        ((p * n).negOnePow • dgComp R u (DGTwistedObject.toShift Q n) (by omega)))
        σHom (add_zero p) := by
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply,
        dgPostcompCochainMap_f_apply, ← EnrichedFunctor.dgMap_apply]; rfl
    have hrhs : (((CochainComplex.shiftFunctor (ModuleCat.{v} R) n).map
        (F.mapDGTwistedComplex.map P Q) ≫ eD.hom).f p).hom u =
      (p * n).negOnePow • dgComp R (F.mapDGTwistedComplex.dgMap (p + n) u)
        (DGTwistedObject.toShift (F.mapDGTwistedComplex.obj Q) n) (by omega) := by
      rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
        CochainComplex.shiftFunctor_map_f, ← EnrichedFunctor.dgMap_apply]; rfl
    rw [hlhs, hrhs, map_zsmul_unit, units_smul_dgComp, EnrichedFunctor.dgMap_dgComp,
      dgComp_assoc R _ _ σHom (by omega) (add_zero (-n)) (by omega),
      F.dgComp_dgMap_toShift_mapDGTwistedComplexShiftHom Q n]
  have hsh : QuasiIsoAt (F.mapDGTwistedComplex.map P Q) n ↔
      QuasiIsoAt ((CochainComplex.shiftFunctor (ModuleCat.{v} R) n).map
        (F.mapDGTwistedComplex.map P Q)) 0 :=
    (CochainComplex.quasiIsoAt_shift_iff (F.mapDGTwistedComplex.map P Q) n 0 n (add_zero n)).symm
  rw [hsh, ← quasiIsoAt_iff_comp_right _ eD.hom 0, ← hcomm,
    quasiIsoAt_iff_comp_left eC.hom _ 0, quasiIsoAt_iff_comp_right _ postHom 0,
    quasiIsoAt_iff_isIso_homologyMap, ConcreteCategory.isIso_iff_bijective]
  have hfun : (F.mapDGTwistedComplex.mapDGHomotopyCategory.map :
        (DGHomotopyCategory.of R P ⟶ (DGHomotopyCategory.of R Q)⟦n⟧) → _) =
      (homologyMap (F.mapDGTwistedComplex.map P ((DGTwistedObject.shiftFunctor R n).obj Q))
        0).hom := funext F.mapDGTwistedComplex.mapDGHomotopyCategory_map
  exact Iff.of_eq (congrArg Function.Bijective hfun.symm)

private lemma quasiIso_ofObj_iff {E E' : Type*} [DGCategory R E] [DGCategory R E']
    (G : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) E E') (M N : E) :
    QuasiIso (G.mapDGTwistedObject.map ((DGTwistedObject.embedding R).obj M)
      ((DGTwistedObject.embedding R).obj N)) ↔ QuasiIso (G.map M N) := by
  let P := G.mapDGTwistedObject.obj ((DGTwistedObject.embedding R).obj M)
  let Q := G.mapDGTwistedObject.obj ((DGTwistedObject.embedding R).obj N)
  have hP0 : P.twist = 0 := map_zero _; have hQ0 : Q.twist = 0 := map_zero _
  let e1 := asIso ((DGTwistedObject.embedding R).map M N)
  let e2 : dgHomComplex R P Q ≅ dgHomComplex R (G.obj M) (G.obj N) :=
    Hom.isoOfComponents (fun p ↦ (DGTwistedObject.dgHomEquiv R P Q p).toModuleIso) <| by
      rintro p q rfl; ext f
      change dgDifferential R p (DGTwistedObject.dgHomEquiv R P Q p f) =
        DGTwistedObject.dgHomEquiv R P Q (p + 1) (dgDifferential R p f)
      rw [DGTwistedObject.dgHomEquiv_dgDifferential, hP0, hQ0,
        dgComp_zero, zero_dgComp, smul_zero, add_zero, sub_zero]
  have hcomm : e1.hom ≫ G.mapDGTwistedObject.map ((DGTwistedObject.embedding R).obj M)
      ((DGTwistedObject.embedding R).obj N) ≫ e2.hom = G.map M N := by
    ext p f
    have hlhs : ((e1.hom ≫ G.mapDGTwistedObject.map ((DGTwistedObject.embedding R).obj M)
        ((DGTwistedObject.embedding R).obj N) ≫ e2.hom).f p).hom f =
      DGTwistedObject.dgHomEquiv R P Q p
        (G.mapDGTwistedObject.dgMap p ((DGTwistedObject.embedding R).dgMap p f)) := by
      rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.hom_comp,
        ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply, asIso_hom,
        ← EnrichedFunctor.dgMap_apply, ← EnrichedFunctor.dgMap_apply]; rfl
    rw [hlhs, ← EnrichedFunctor.dgMap_apply, G.dgHomEquiv_dgMap_mapDGTwistedObject,
      DGTwistedObject.dgMap_embedding]
    exact congrArg (G.dgMap p) (DGTwistedObject.dgHomEquiv_embeddingHomEquiv R f)
  rw [← hcomm, quasiIso_iff_comp_left e1.hom, quasiIso_iff_comp_right _ e2.hom]

/-- The triangulated functor `H⁰(pretr(C)) ⥤ H⁰(pretr(D))` induced by `F : C ⟶ D`
on Bondal--Kapranov pretriangulated envelopes. -/
@[expose] noncomputable def mapDGPretriangulated
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    (DGTwistedObject.oneSided R C).FullSubcategory ⥤
      (DGTwistedObject.oneSided R D).FullSubcategory :=
  @ObjectProperty.lift (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
    (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
    (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
    inferInstance (DGTwistedObject.oneSided R D)
    ((DGTwistedObject.oneSided R C).ι ⋙ F.mapDGTwistedComplex.mapDGHomotopyCategory)
    fun X ↦ F.oneSided_mapDGHomotopyCategory_obj X.property

/-- Definitional unfolding of `F.mapDGPretriangulated`. -/
theorem mapDGPretriangulated_def
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGPretriangulated =
      @ObjectProperty.lift (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
        (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
        (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
        inferInstance (DGTwistedObject.oneSided R D)
        ((DGTwistedObject.oneSided R C).ι ⋙ F.mapDGTwistedComplex.mapDGHomotopyCategory)
        (fun X ↦ F.oneSided_mapDGHomotopyCategory_obj X.property) := by rfl

/-- Object action of `F.mapDGPretriangulated`. -/
@[simp] theorem mapDGPretriangulated_obj
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (X : (DGTwistedObject.oneSided R C).FullSubcategory) :
    F.mapDGPretriangulated.obj X = ⟨F.mapDGTwistedComplex.mapDGHomotopyCategory.obj X.obj,
      F.oneSided_mapDGHomotopyCategory_obj X.property⟩ := by rfl

/-- Morphism action of `F.mapDGPretriangulated` agrees with `F.mapDGTwistedComplex` on `H⁰`. -/
@[simp] theorem mapDGPretriangulated_map_hom
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    {X Y : (DGTwistedObject.oneSided R C).FullSubcategory} (f : X ⟶ Y) :
    (F.mapDGPretriangulated.map f).hom =
      F.mapDGTwistedComplex.mapDGHomotopyCategory.map f.hom := by rfl

/-- `F.mapDGPretriangulated` is an additive functor. -/
instance instAdditiveMapDGPretriangulated
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGPretriangulated.Additive where
  map_add {X Y} (f g : X ⟶ Y) := InducedCategory.hom_ext
    (@Functor.map_add _ _ _ _ _ _ F.mapDGTwistedComplex.mapDGHomotopyCategory _ X.obj Y.obj
      f.hom g.hom)

/-- `F.mapDGPretriangulated` commutes with `ℤ`-shifts. -/
noncomputable instance instCommShiftMapDGPretriangulated
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGPretriangulated.CommShift ℤ :=
  @ObjectProperty.commShiftLift
    (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
    inferInstance (DGTwistedObject.oneSided R D) ℤ inferInstance inferInstance
    (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
    (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
    (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance
    ((DGTwistedObject.oneSided R C).ι ⋙ F.mapDGTwistedComplex.mapDGHomotopyCategory)
    (fun X ↦ F.oneSided_mapDGHomotopyCategory_obj X.property)
    (@Functor.CommShift.comp (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
      (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))))
      (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
      (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
      inferInstance inferInstance (DGTwistedObject.oneSided R C).ι
      F.mapDGTwistedComplex.mapDGHomotopyCategory ℤ inferInstance
      (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance inferInstance
      (ObjectProperty.commShiftι (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance)

/-- `F.mapDGPretriangulated` is a triangulated functor. -/
instance instIsTriangulatedMapDGPretriangulated
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGPretriangulated.IsTriangulated :=
  @ObjectProperty.isTriangulated_lift
    (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
    (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
    (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ))
    (DGTwistedObject.oneSided R D) inferInstance
    ((DGTwistedObject.oneSided R C).ι ⋙ F.mapDGTwistedComplex.mapDGHomotopyCategory)
    (fun X ↦ F.oneSided_mapDGHomotopyCategory_obj X.property)
    (Preadditive.fullSubcategory (DGTwistedObject.oneSided R C))
    (@Functor.CommShift.comp (ObjectProperty.FullSubcategory (DGTwistedObject.oneSided R C))
      (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C))))
      (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D))))
      (ObjectProperty.FullSubcategory.category (DGTwistedObject.oneSided R C))
      inferInstance inferInstance (DGTwistedObject.oneSided R C).ι
      F.mapDGTwistedComplex.mapDGHomotopyCategory ℤ inferInstance
      (ObjectProperty.hasShift (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance inferInstance
      (ObjectProperty.commShiftι (DGTwistedObject.oneSided R C) (A := ℤ)) inferInstance)
    inferInstance inferInstance
    (ObjectProperty.instPretriangulatedFullSubcategory (DGTwistedObject.oneSided R C))
    inferInstance

/-- The chain-level DG functor induced by `F : C ⟶ D` on full DG subcategories of one-sided
twisted complexes (`pretr(C) ⟶ pretr(D)`). -/
@[expose] noncomputable def mapDGOneSided
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ)
      (DGFullSubcategory (fun P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)) ↦
        P.IsOneSided))
      (DGFullSubcategory (fun Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D)) ↦
        Q.IsOneSided)) where
  obj P := ⟨F.mapDGTwistedComplex.obj P.obj, DGTwistedObject.IsOneSided.map P.property⟩
  map P Q := F.mapDGTwistedComplex.map P.obj Q.obj
  map_id P := F.mapDGTwistedComplex.map_id P.obj
  map_comp P Q S := F.mapDGTwistedComplex.map_comp P.obj Q.obj S.obj

/-- Definitional unfolding of `F.mapDGOneSided`. -/
theorem mapDGOneSided_def (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGOneSided =
      { obj := fun P ↦ ⟨F.mapDGTwistedComplex.obj P.obj, DGTwistedObject.IsOneSided.map P.property⟩
        map := fun P Q ↦ F.mapDGTwistedComplex.map P.obj Q.obj
        map_id := fun P ↦ F.mapDGTwistedComplex.map_id P.obj
        map_comp := fun P Q S ↦ F.mapDGTwistedComplex.map_comp P.obj Q.obj S.obj } := by rfl

/-- Object action of `F.mapDGOneSided`. -/
@[simp] theorem mapDGOneSided_obj (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (P : DGFullSubcategory (fun P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)) ↦
      P.IsOneSided)) : F.mapDGOneSided.obj P =
      ⟨F.mapDGTwistedComplex.obj P.obj, DGTwistedObject.IsOneSided.map P.property⟩ := by rfl

/-- Morphism-complex action of `F.mapDGOneSided` agrees with `F.mapDGTwistedComplex`. -/
@[simp] theorem mapDGOneSided_map (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (P Q : DGFullSubcategory (fun P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)) ↦
      P.IsOneSided)) : F.mapDGOneSided.map P Q = F.mapDGTwistedComplex.map P.obj Q.obj := by rfl

private lemma bijective_mapDGPretriangulated_iff
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D)
    (X Y : (DGTwistedObject.oneSided R C).FullSubcategory) :
    Function.Bijective (F.mapDGPretriangulated.map : (X ⟶ Y) → _) ↔
      Function.Bijective (F.mapDGTwistedComplex.mapDGHomotopyCategory.map :
        (X.obj ⟶ Y.obj) → _) := by
  let e1 : (X ⟶ Y) ≃ (X.obj ⟶ Y.obj) := ⟨fun f ↦ f.hom, fun g ↦ ⟨g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e2 : (F.mapDGPretriangulated.obj X ⟶ F.mapDGPretriangulated.obj Y) ≃
      (F.mapDGTwistedComplex.mapDGHomotopyCategory.obj X.obj ⟶
        F.mapDGTwistedComplex.mapDGHomotopyCategory.obj Y.obj) :=
    ⟨fun f ↦ f.hom, fun g ↦ ⟨g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcomm : e2 ∘ (F.mapDGPretriangulated.map : (X ⟶ Y) → _) =
      (F.mapDGTwistedComplex.mapDGHomotopyCategory.map : (X.obj ⟶ Y.obj) → _) ∘ e1 := rfl
  rw [← e2.bijective.of_comp_iff' (F.mapDGPretriangulated.map : (X ⟶ Y) → _), hcomm,
    e1.bijective.of_comp_iff
      (F.mapDGTwistedComplex.mapDGHomotopyCategory.map : (X.obj ⟶ Y.obj) → _)]

/-- **Pretriangulated quasi-full-faithfulness criterion**: `F` is quasi-fully faithful if and only
if `F.mapDGPretriangulated : H⁰(pretr(C)) ⥤ H⁰(pretr(D))` is full and faithful. -/
theorem isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.IsQuasiFullyFaithful ↔ F.mapDGPretriangulated.Full ∧ F.mapDGPretriangulated.Faithful := by
  let emb := fun Z : C ↦ (DGTwistedObject.embedding R).obj
    ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj Z))
  have hEmbQuasiIso : ∀ X Y : C,
      QuasiIso (F.mapDGTwistedComplex.map (emb X) (emb Y)) ↔ QuasiIso (F.map X Y) := fun X Y ↦
    (quasiIso_ofObj_iff F.mapDGShiftClosure.mapDGAdditiveClosure _ _).trans
      ((quasiIso_addEmb_iff F.mapDGShiftClosure _ _).trans
        (quasiIso_shiftClosure_map_iff F ((DGShiftClosure.ι R).obj X) ((DGShiftClosure.ι R).obj Y)))
  constructor
  · intro hF
    let K := F.mapDGTwistedComplex.mapDGHomotopyCategory
    have hStep1 : ∀ (X : C) (Q : DGHomotopyCategory R
        (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))),
        DGTwistedObject.oneSided R C Q →
          ∀ n : ℤ, Function.Bijective (K.map : (DGHomotopyCategory.of R (emb X) ⟶ Q⟦n⟧) → _) := by
      intro X
      let S₁ : ObjectProperty
          (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))) :=
        fun Q ↦ ∀ n : ℤ, Function.Bijective (K.map : (DGHomotopyCategory.of R (emb X) ⟶ Q⟦n⟧) → _)
      obtain ⟨hTri₁, hIso₁⟩ := isTriangulated_coyoneda K (DGHomotopyCategory.of R (emb X))
      exact DGTwistedObject.oneSided_le (S := S₁) fun Y ↦
        (quasiIso_mapDGTwistedComplex_iff_bijective F (emb X) (emb Y)).mp
          ((hEmbQuasiIso X Y).mpr (quasiIso_map_of_isQuasiFullyFaithful hF X Y))
    have hStep2 : ∀ (P Q : DGHomotopyCategory R
        (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))),
        DGTwistedObject.oneSided R C P → DGTwistedObject.oneSided R C Q →
          ∀ m : ℤ, Function.Bijective (K.map : (P⟦m⟧ ⟶ Q) → _) := by
      intro P Q hP hQ
      let S₂ : ObjectProperty
          (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)))) :=
        fun P' ↦ ∀ m : ℤ, Function.Bijective (K.map : (P'⟦m⟧ ⟶ Q) → _)
      obtain ⟨hTri₂, hIso₂⟩ := isTriangulated_yoneda K Q
      refine DGTwistedObject.oneSided_le (S := S₂) (fun X m ↦ ?_) P hP
      have hShiftBij : Function.Bijective (K.map :
          ((DGHomotopyCategory.of R (emb X))⟦m⟧⟦-m⟧ ⟶ Q⟦-m⟧) → _) :=
        (bijective_map_iff_of_iso K
          ((shiftFunctorCompIsoId _ m (-m) (add_neg_cancel m)).app
            (DGHomotopyCategory.of R (emb X))) (Iso.refl (Q⟦-m⟧))).mpr (hStep1 X Q hQ (-m))
      let eqv1 : ((DGHomotopyCategory.of R (emb X))⟦m⟧ ⟶ Q) ≃
          ((DGHomotopyCategory.of R (emb X))⟦m⟧⟦-m⟧ ⟶ Q⟦-m⟧) :=
        Functor.FullyFaithful.homEquiv
          (CategoryTheory.shiftFunctor _ (-m)).asEquivalence.fullyFaithfulFunctor
      let eqv23 : (K.obj ((DGHomotopyCategory.of R (emb X))⟦m⟧) ⟶ K.obj Q) ≃
          (K.obj ((DGHomotopyCategory.of R (emb X))⟦m⟧⟦-m⟧) ⟶ K.obj (Q⟦-m⟧)) :=
        (Functor.FullyFaithful.homEquiv
          (CategoryTheory.shiftFunctor _ (-m)).asEquivalence.fullyFaithfulFunctor).trans
          (Iso.homCongr ((K.commShiftIso (-m)).symm.app _) ((K.commShiftIso (-m)).symm.app Q))
      have hcommShift : eqv23 ∘ (K.map : ((DGHomotopyCategory.of R (emb X))⟦m⟧ ⟶ Q) → _) =
          (K.map : ((DGHomotopyCategory.of R (emb X))⟦m⟧⟦-m⟧ ⟶ Q⟦-m⟧) → _) ∘ eqv1 := by
        funext f
        change (K.commShiftIso (-m)).hom.app _ ≫ (K.map f)⟦-m⟧' ≫
            (K.commShiftIso (-m)).inv.app Q = K.map (f⟦-m⟧')
        rw [← K.commShiftIso_hom_naturality_assoc f (-m), Iso.hom_inv_id_app]
        exact Category.comp_id _
      rw [← eqv23.bijective.of_comp_iff'
          (K.map : ((DGHomotopyCategory.of R (emb X))⟦m⟧ ⟶ Q) → _), hcommShift,
        eqv1.bijective.of_comp_iff
          (K.map : ((DGHomotopyCategory.of R (emb X))⟦m⟧⟦-m⟧ ⟶ Q⟦-m⟧) → _)]
      exact hShiftBij
    have hAll : ∀ X Y : (DGTwistedObject.oneSided R C).FullSubcategory,
        Function.Bijective (F.mapDGPretriangulated.map : (X ⟶ Y) → _) := fun X Y ↦
      (bijective_mapDGPretriangulated_iff F X Y).mpr <|
        (bijective_map_iff_of_iso K ((shiftFunctorZero _ ℤ).app X.obj) (Iso.refl Y.obj)).mp
          (hStep2 X.obj Y.obj X.property Y.property 0)
    exact ⟨⟨fun {X Y} ↦ (hAll X Y).2⟩, ⟨fun {X Y} ↦ (hAll X Y).1⟩⟩
  · rintro ⟨hFull, hFaith⟩
    refine isQuasiFullyFaithful_of_forall_quasiIso fun X Y ↦ (hEmbQuasiIso X Y).mp ?_
    rw [quasiIso_mapDGTwistedComplex_iff_bijective]; intro n
    exact (bijective_mapDGPretriangulated_iff F
      ⟨DGHomotopyCategory.of R (emb X),
        (DGTwistedObject.oneSided_of_iff (emb X)).mpr (DGTwistedObject.isOneSided_ofObj _)⟩
      ⟨(DGHomotopyCategory.of R (emb Y))⟦n⟧,
        (DGTwistedObject.oneSided R C).le_shift n _
          ((DGTwistedObject.oneSided_of_iff (emb Y)).mpr (DGTwistedObject.isOneSided_ofObj _))⟩).mp
      ⟨hFaith.map_injective, hFull.map_surjective⟩

/-- **Pretriangulated chain-level quasi-full-faithfulness**: `F.mapDGOneSided` is quasi-fully
faithful if and only if `F` is quasi-fully faithful. -/
@[simp] theorem isQuasiFullyFaithful_mapDGOneSided_iff
    (F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D) :
    F.mapDGOneSided.IsQuasiFullyFaithful ↔ F.IsQuasiFullyFaithful := by
  constructor
  · intro hOne
    rw [isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated]
    have hBij : ∀ X Y : (DGTwistedObject.oneSided R C).FullSubcategory,
        Function.Bijective (F.mapDGPretriangulated.map : (X ⟶ Y) → _) := fun X Y ↦ by
      rw [bijective_mapDGPretriangulated_iff]
      obtain ⟨P, hP⟩ := DGHomotopyCategory.of_surjective R X.obj
      obtain ⟨Q, hQ⟩ := DGHomotopyCategory.of_surjective R Y.obj
      have h0 := (quasiIso_mapDGTwistedComplex_iff_bijective F P Q).mp
        (quasiIso_map_of_isQuasiFullyFaithful hOne
          ⟨P, (DGTwistedObject.oneSided_of_iff P).mp (hP ▸ X.property)⟩
          ⟨Q, (DGTwistedObject.oneSided_of_iff Q).mp (hQ ▸ Y.property)⟩) 0
      exact (bijective_map_iff_of_iso F.mapDGTwistedComplex.mapDGHomotopyCategory
        (eqToIso hP) (((shiftFunctorZero _ ℤ).app (DGHomotopyCategory.of R Q)) ≪≫
          eqToIso hQ)).mp h0
    exact ⟨⟨fun {X Y} ↦ (hBij X Y).2⟩, ⟨fun {X Y} ↦ (hBij X Y).1⟩⟩
  · intro hF
    obtain ⟨hFull, hFaith⟩ :=
      (isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated F).mp hF
    refine isQuasiFullyFaithful_of_forall_quasiIso fun P Q ↦ ?_
    change QuasiIso (F.mapDGTwistedComplex.map P.obj Q.obj)
    rw [quasiIso_mapDGTwistedComplex_iff_bijective]; intro n
    exact (bijective_mapDGPretriangulated_iff F
      ⟨DGHomotopyCategory.of R P.obj, (DGTwistedObject.oneSided_of_iff P.obj).mpr P.property⟩
      ⟨(DGHomotopyCategory.of R Q.obj)⟦n⟧,
        (DGTwistedObject.oneSided_of_iff _).mpr (Q.property.shift n)⟩).mp
      ⟨hFaith.map_injective, hFull.map_surjective⟩

/-- **Pretriangulated equivalence invariance**: if `F : C ⟶ D` is a quasi-equivalence, then
`F.mapDGPretriangulated : H⁰(pretr(C)) ⥤ H⁰(pretr(D))` is an equivalence of
categories. -/
theorem IsQuasiEquivalence.isEquivalence_mapDGPretriangulated
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiEquivalence) : F.mapDGPretriangulated.IsEquivalence := by
  obtain ⟨hFull, hFaith⟩ :=
    (isQuasiFullyFaithful_iff_full_and_faithful_mapDGPretriangulated F).mp hF.isQuasiFullyFaithful
  have hEss : F.mapDGPretriangulated.EssSurj := by
    let S : ObjectProperty
        (DGHomotopyCategory R (DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D)))) :=
      F.mapDGPretriangulated.essImage.map (DGTwistedObject.oneSided R D).ι
    have hSRep : ∀ Y : D, S (DGHomotopyCategory.of R ((DGTwistedObject.embedding R).obj
        ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj Y)))) := fun Y ↦ by
      obtain ⟨X, ⟨e⟩⟩ := hF.essentiallySurjective Y
      let embD := ((DGShiftClosure.ι (R := R) (C := D)).mapDGHomotopyCategory ⋙
        (DGAdditiveClosure.embedding (R := R)).mapDGHomotopyCategory) ⋙
        (DGTwistedObject.embedding (R := R)).mapDGHomotopyCategory
      let PX : (DGTwistedObject.oneSided R C).FullSubcategory :=
        ⟨DGHomotopyCategory.of R ((DGTwistedObject.embedding R).obj
          ((DGAdditiveClosure.embedding R).obj ((DGShiftClosure.ι R).obj X))),
         (DGTwistedObject.oneSided_of_iff _).mpr (DGTwistedObject.isOneSided_ofObj _)⟩
      have hObjEq : (F.mapDGPretriangulated.obj PX).obj =
          embD.obj (DGHomotopyCategory.of R (F.obj X)) := by
        change DGHomotopyCategory.of R _ = DGHomotopyCategory.of R _
        congr 1; exact DGTwistedObject.eq_ofObj_of_twist_eq_zero R (map_zero _)
      exact S.prop_of_iso (eqToIso hObjEq ≪≫ embD.mapIso e)
        ⟨F.mapDGPretriangulated.obj PX, F.mapDGPretriangulated.obj_mem_essImage PX, ⟨Iso.refl _⟩⟩
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨Z, hZ, ⟨e⟩⟩ := DGTwistedObject.oneSided_le hSRep Y.obj Y.property
    exact Functor.essImage.ofIso ((DGTwistedObject.oneSided R D).fullyFaithfulι.preimageIso e) hZ
  exact {}

/-- **Pretriangulated chain-level quasi-equivalence invariance**: if `F : C ⟶ D` is a
quasi-equivalence, then `F.mapDGOneSided` is a quasi-equivalence of full DG subcategories. -/
theorem IsQuasiEquivalence.mapDGOneSided
    {F : EnrichedFunctor (CochainComplex (ModuleCat.{v} R) ℤ) C D}
    (hF : F.IsQuasiEquivalence) : F.mapDGOneSided.IsQuasiEquivalence := by
  rw [isQuasiEquivalence_iff_forall]
  refine ⟨(isQuasiFullyFaithful_mapDGOneSided_iff F).mpr hF.isQuasiFullyFaithful, fun Q ↦ ?_⟩
  have hEquiv := hF.isEquivalence_mapDGPretriangulated
  let Q' : (DGTwistedObject.oneSided R D).FullSubcategory :=
    ⟨DGHomotopyCategory.of R Q.obj, (DGTwistedObject.oneSided_of_iff Q.obj).mpr Q.property⟩
  obtain ⟨P', ⟨e'⟩⟩ := hEquiv.essSurj.mem_essImage Q'
  obtain ⟨P₀, hP₀⟩ := DGHomotopyCategory.of_surjective R P'.obj
  let P : DGFullSubcategory (fun P : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure C)) ↦
    P.IsOneSided) := ⟨P₀, (DGTwistedObject.oneSided_of_iff P₀).mp (hP₀ ▸ P'.property)⟩
  let incD := (DGFullSubcategory.inclusion (R := R)
    (P := fun Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D)) ↦
      Q.IsOneSided)).mapDGHomotopyCategory
  have hIncLHS : incD.obj (DGHomotopyCategory.of R (F.mapDGOneSided.obj P)) =
      F.mapDGTwistedComplex.mapDGHomotopyCategory.obj (DGHomotopyCategory.of R P₀) := by
    rw [mapDGHomotopyCategory_obj_of, DGFullSubcategory.inclusion_obj]; rfl
  have hIncRHS : (DGTwistedObject.oneSided R D).ι.obj Q' =
      incD.obj (DGHomotopyCategory.of R Q) := by
    rw [mapDGHomotopyCategory_obj_of, DGFullSubcategory.inclusion_obj]; rfl
  have hemb : incD.obj (DGHomotopyCategory.of R (F.mapDGOneSided.obj P)) ≅
      incD.obj (DGHomotopyCategory.of R Q) :=
    eqToIso hIncLHS ≪≫ (F.mapDGTwistedComplex.mapDGHomotopyCategory.mapIso (eqToIso hP₀)) ≪≫
      ((DGTwistedObject.oneSided R D).ι.mapIso e') ≪≫ eqToIso hIncRHS
  have hIncFF := (DGFullSubcategory.isQuasiFullyFaithful_inclusion (R := R)
    (P := fun Q : DGTwistedObject R (DGAdditiveClosure (DGShiftClosure D)) ↦ Q.IsOneSided))
  let FF : incD.FullyFaithful :=
    have := hIncFF.full_mapDGHomotopyCategory
    have := hIncFF.faithful_mapDGHomotopyCategory
    Functor.FullyFaithful.ofFullyFaithful _
  exact ⟨P, ⟨FF.preimageIso hemb⟩⟩

end Envelopes
end CategoryTheory.EnrichedFunctor
