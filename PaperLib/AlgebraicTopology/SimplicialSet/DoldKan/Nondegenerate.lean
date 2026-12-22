module

public import PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.Cosimplicial
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Abelian.Subobject

import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Projection

/-!
# Nondegenerate and Normalized Dold–Kan Decompositions

Canonical normalized/degenerate decompositions for simplicial and cosimplicial objects in abelian
categories (and concrete `ModuleCat R`), extending `Mathlib.AlgebraicTopology.DoldKan.*` and
`PaperLib.AlgebraicTopology.SimplicialSet.DoldKan.Cosimplicial`.

## Main declarations

* `PaperLib.AlgebraicTopology.DoldKan.homotopyQInftyToZero`,
  `PaperLib.AlgebraicTopology.DoldKan.degenerateSubobject`,
  `PaperLib.AlgebraicTopology.degenerateComplex`,
  `PaperLib.AlgebraicTopology.alternatingFaceMapComplexIsoNormalizedBiprodDegenerate`,
  `PaperLib.AlgebraicTopology.isZero_degenerateComplex_homology`,
  `PaperLib.AlgebraicTopology.instIsIsoNormalizedToNondegenerateQuotient`,
  `PaperLib.AlgebraicTopology.homotopyEquivAlternatingFaceMapNondegenerateQuotient`: simplicial
  splitting `K[X] ≅ N[X] ⊞ D[X]`, acyclicity of `D[X]`, and `N[X] ≅ K[X] / D[X]`.
* `PaperLib.AlgebraicTopology.DoldKan.cosimplicialPInfty`,
  `PaperLib.AlgebraicTopology.DoldKan.cosimplicialQInfty`,
  `PaperLib.AlgebraicTopology.DoldKan.homotopyCosimplicialQInftyToZero`,
  `PaperLib.AlgebraicTopology.DoldKan.cosimplicialNormalizedSubobject`,
  `PaperLib.AlgebraicTopology.DoldKan.cosimplicialDegenerateSubobject`,
  `PaperLib.AlgebraicTopology.cosimplicialNormalizedComplex`,
  `PaperLib.AlgebraicTopology.cosimplicialDegenerateComplex`: dual cochain projectors and
  normalized (`⋂ i, ker (X.σ i)`) / degenerate (`⨆ k, im (X.δ k.succ)`) subcomplexes.
* `PaperLib.AlgebraicTopology.alternatingCofaceMapComplexIsoNormalizedBiprodDegenerate`,
  `PaperLib.AlgebraicTopology.cosimplicialNormalizedIsoCosimplicialN`,
  `PaperLib.AlgebraicTopology.instIsIsoCosimplicialNormalizedToNondegenerateQuotient`,
  `PaperLib.AlgebraicTopology.isZero_cosimplicialDegenerateComplex_homology`,
  `PaperLib.AlgebraicTopology.homotopyEquivCosimplicialNormalizedAlternatingCoface`,
  `PaperLib.AlgebraicTopology.homotopyEquivAlternatingCofaceNondegenerateQuotient`: cosimplicial
  splitting `C[X] ≅ N_co[X] ⊞ D_co[X]`, `N_co[X] ≅ cosimplicialN.obj X`,
  `N_co[X] ≅ C[X] / D_co[X]`, and cochain homotopy equivalences.
* `PaperLib.CategoryTheory.CosimplicialObject`:
  `cosimplicialNormalizedSubmodule`, `cosimplicialDegenerateSubmodule`,
  `isCompl_cosimplicialNormalizedSubmodule_degenerateSubmodule`,
  `cosimplicialNormalizedToQuotientLinearEquiv` (`ModuleCat R` submodule characterizations), plus
  `[Nontrivial]` witnesses in `AddCommGrpCat.{0}`.

## References

* Yin Li, *Aspherical Lagrangian submanifolds, Audin's conjecture and cyclic dilations*,
  arXiv:2308.05086 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open CategoryTheory Category Limits Preadditive Subobject Opposite HomologicalComplex
open scoped Simplicial DoldKan

universe v u

namespace PaperLib.AlgebraicTopology.DoldKan

open _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan

section Helpers

private lemma factors_sum {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} (s : Finset ι) {X Y : C} {S : Subobject Y} (f : ι → (X ⟶ Y))
    (hf : ∀ i ∈ s, S.Factors (f i)) : S.Factors (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Subobject.factors_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Subobject.factors_add _ _ (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma kernelSubobject_id_eq_bot {A : Type*} [Category* A] [Abelian A] (X : A) :
    kernelSubobject (𝟙 X) = ⊥ :=
  eq_bot_iff.mpr <| Subobject.le_of_factors (by
    have hf := kernelSubobject_arrow_comp (𝟙 X); rw [comp_id] at hf; rw [hf]; exact factors_zero)

private lemma imageSubobject_eq_kernelSubobject_of_idem {A : Type*} [Category* A] [Abelian A]
    {X : A} (p q : X ⟶ X) (hpq : p + q = 𝟙 X) (hp : p ≫ p = p) :
    imageSubobject p = kernelSubobject q := by
  have hpq0 : p ≫ q = 0 := by
    have h := p ≫= hpq
    rw [comp_add, comp_id, hp] at h
    exact add_eq_left.mp h
  refine le_antisymm ?_ ?_
  · refine le_kernelSubobject q (imageSubobject p) ?_
    rw [← cancel_epi (factorThruImageSubobject p), imageSubobject_arrow_comp_assoc, hpq0,
      comp_zero]
  · refine Subobject.le_of_factors ?_
    have hsum := (kernelSubobject q).arrow ≫= hpq
    rw [comp_add, comp_id, kernelSubobject_arrow_comp q, add_zero] at hsum
    rw [← hsum]
    exact Subobject.factors_of_factors_right _
      ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject p, by simp⟩)

private lemma subobject_eq_kernelSubobject_cokernel_π {A : Type*} [Category* A] [Abelian A]
    {X : A} (S : Subobject X) : S = kernelSubobject (cokernel.π S.arrow) :=
  le_antisymm (le_kernelSubobject _ S (cokernel.condition S.arrow)) <|
    Subobject.le_of_factors <| (Subobject.factors_iff _ _).mpr
      ⟨_, Abelian.monoLift_comp S.arrow _ (kernelSubobject_arrow_comp _)⟩

private lemma isCompl_of_idem {A : Type*} [Category* A] [Abelian A]
    {X : A} (p q : X ⟶ X) (hpq : p + q = 𝟙 X) (hp : p ≫ p = p) (hq : q ≫ q = q) :
    IsCompl (imageSubobject p) (imageSubobject q) := by
  have hp_ker := imageSubobject_eq_kernelSubobject_of_idem p q hpq hp
  have hq_ker := imageSubobject_eq_kernelSubobject_of_idem q p ((add_comm q p).trans hpq) hq
  refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; refine Subobject.le_of_factors ?_
    have h1 : (imageSubobject p ⊓ imageSubobject q).arrow ≫ q = 0 := by
      rw [← kernelSubobject_factors_iff, ← hp_ker]
      exact factors_of_le _ inf_le_left (factors_self _)
    have h2 : (imageSubobject p ⊓ imageSubobject q).arrow ≫ p = 0 := by
      rw [← kernelSubobject_factors_iff, ← hq_ker]
      exact factors_of_le _ inf_le_right (factors_self _)
    have h0 : (imageSubobject p ⊓ imageSubobject q).arrow = 0 := by
      rw [← comp_id (imageSubobject p ⊓ imageSubobject q).arrow, ← hpq, comp_add, h2, h1,
        add_zero]
    rw [h0]; exact Subobject.factors_zero
  · rw [codisjoint_iff, eq_top_iff]; refine Subobject.le_of_factors ?_
    have hsum := (⊤ : Subobject X).arrow ≫= hpq
    rw [comp_add, comp_id] at hsum; rw [← hsum]
    refine Subobject.factors_add _ _
      (factors_of_le _ le_sup_left (factors_of_factors_right _
        ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject p, by simp⟩)))
      (factors_of_le _ le_sup_right (factors_of_factors_right _
        ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject q, by simp⟩)))

private lemma isIso_splitting_to_cokernel {A : Type*} [Category* A] [Abelian A]
    {S : ShortComplex A} (sp : S.Splitting) : IsIso (sp.s ≫ cokernel.π S.f) := by
  let e : cokernel S.f ≅ S.X₃ := colimit.isoColimitCocone ⟨_, sp.shortExact.gIsCokernel⟩
  have hπ : cokernel.π S.f ≫ e.hom = S.g :=
    colimit.isoColimitCocone_ι_hom ⟨_, sp.shortExact.gIsCokernel⟩ WalkingParallelPair.one
  refine ⟨⟨e.hom, by rw [assoc, hπ, sp.s_g], ?_⟩⟩
  rw [← cancel_epi (cokernel.π S.f), reassoc_of% hπ, comp_id]
  have hs := sp.id =≫ cokernel.π S.f
  rwa [add_comp, id_comp, assoc, assoc, cokernel.condition, comp_zero, zero_add] at hs

private lemma quasiIso_of_homotopyEquiv_hom {A : Type*} [Category* A] [Abelian A] {ι : Type*}
    {c : ComplexShape ι} {K L : HomologicalComplex A c} (he : HomotopyEquiv K L) {f : K ⟶ L}
    (hf : he.hom = f) : QuasiIso f := by
  rw [quasiIso_iff]; intro q; rw [quasiIsoAt_iff_isIso_homologyMap, ← hf]
  exact (he.toHomologyIso q).isIso_hom

end Helpers

/-! ### Simplicial degenerate subobjects and splitting -/

section Simplicial

variable {C : Type*} [Category* C] [Preadditive C]

/-- The complementary Dold–Kan projector `QInfty : K[X] ⟶ K[X]` is chain homotopic to zero. -/
def homotopyQInftyToZero (X : SimplicialObject C) : Homotopy (QInfty : K[X] ⟶ K[X]) 0 :=
  Homotopy.equivSubZero.toFun (homotopyPInftyToId X).symm

end Simplicial

section SimplicialAbelian

variable {A : Type*} [Category* A] [Abelian A]

/-- The degenerate subobject `D_n(X) ⊆ X _⦋n⦌` (`⊥` at `0`, `⨆ i, im (X.σ i)` at `n + 1`). -/
@[expose]
def degenerateSubobject (X : SimplicialObject A) : ∀ n : ℕ, Subobject (X _⦋n⦌)
  | 0 => ⊥
  | n + 1 => Finset.univ.sup fun i : Fin (n + 1) ↦ imageSubobject (X.σ i)

@[simp, grind =]
lemma degenerateSubobject_zero (X : SimplicialObject A) : degenerateSubobject X 0 = ⊥ := rfl

@[simp, grind =]
lemma degenerateSubobject_succ (X : SimplicialObject A) (n : ℕ) :
    degenerateSubobject X (n + 1) =
      Finset.univ.sup fun i : Fin (n + 1) ↦ imageSubobject (X.σ i) := rfl

lemma imageSubobject_σ_le_degenerateSubobject (X : SimplicialObject A) {n : ℕ}
    (i : Fin (n + 1)) : imageSubobject (X.σ i) ≤ degenerateSubobject X (n + 1) :=
  Finset.le_sup (f := fun j : Fin (n + 1) ↦ imageSubobject (X.σ j)) (Finset.mem_univ i)

lemma degenerateSubobject_le_kernelSubobject_PInfty (X : SimplicialObject A) (n : ℕ) :
    degenerateSubobject X n ≤ kernelSubobject (PInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) := by
  rcases n with _ | n
  · exact bot_le
  · rw [degenerateSubobject_succ, Finset.sup_le_iff]
    intro i _
    refine le_kernelSubobject (PInfty.f (n + 1)) _ ?_
    rw [← cancel_epi (factorThruImageSubobject (X.σ i)), imageSubobject_arrow_comp_assoc,
      σ_comp_PInfty, comp_zero]

lemma QInfty_f_factors_degenerateSubobject (X : SimplicialObject A) (n : ℕ) :
    (degenerateSubobject X n).Factors (QInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) := by
  rcases n with _ | n
  · rw [QInfty_f_0]; exact Subobject.factors_zero
  · rw [QInfty_f, decomposition_Q n (n + 1)]
    refine factors_sum _ _ fun i _ ↦
      factors_of_le _ (imageSubobject_σ_le_degenerateSubobject X (Fin.rev i)) ?_
    exact factors_of_factors_right _ (factors_of_factors_right _
      ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject (X.σ (Fin.rev i)), by simp⟩))

lemma degenerateSubobject_eq_kernelSubobject_PInfty (X : SimplicialObject A) (n : ℕ) :
    degenerateSubobject X n = kernelSubobject (PInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) := by
  refine le_antisymm (degenerateSubobject_le_kernelSubobject_PInfty X n)
    (Subobject.le_of_factors ?_)
  have hh : (kernelSubobject (PInfty.f n : X _⦋n⦌ ⟶ _)).arrow ≫ PInfty.f n = 0 :=
    kernelSubobject_arrow_comp _
  have hsum := (kernelSubobject (PInfty.f n : X _⦋n⦌ ⟶ _)).arrow ≫= PInfty_f_add_QInfty_f (X := X) n
  rw [comp_add, comp_id, hh, zero_add] at hsum; rw [← hsum]
  exact factors_of_factors_right _ (QInfty_f_factors_degenerateSubobject X n)

lemma degenerateSubobject_eq_imageSubobject_QInfty (X : SimplicialObject A) (n : ℕ) :
    degenerateSubobject X n = imageSubobject (QInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) :=
  (degenerateSubobject_eq_kernelSubobject_PInfty X n).trans
    (imageSubobject_eq_kernelSubobject_of_idem (QInfty.f n) (PInfty.f n)
      ((add_comm _ _).trans (PInfty_f_add_QInfty_f n)) (QInfty_f_idem n)).symm

lemma normalizedMooreComplex_eq_imageSubobject_PInfty (X : SimplicialObject A) (n : ℕ) :
    NormalizedMooreComplex.objX X n = imageSubobject (PInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) := by
  refine le_antisymm (Subobject.le_of_factors ?_) (imageSubobject_le (PInfty.f n)
    (factorThru _ (PInfty.f n) (factors_normalizedMooreComplex_PInfty n)) (factorThru_arrow _ _ _))
  have hP : (NormalizedMooreComplex.objX X n).arrow ≫ PInfty.f n =
      (NormalizedMooreComplex.objX X n).arrow := by
    rcases n with _ | n
    · simp
    · exact (HigherFacesVanish.inclusionOfMooreComplexMap (X := X) n).comp_P_eq_self
  rw [← hP]
  exact factors_of_factors_right _
    ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject (PInfty.f n), by simp⟩)

lemma normalizedMooreComplex_eq_kernelSubobject_QInfty (X : SimplicialObject A) (n : ℕ) :
    NormalizedMooreComplex.objX X n = kernelSubobject (QInfty.f n : X _⦋n⦌ ⟶ X _⦋n⦌) :=
  (normalizedMooreComplex_eq_imageSubobject_PInfty X n).trans
    (imageSubobject_eq_kernelSubobject_of_idem (PInfty.f n) (QInfty.f n)
      (PInfty_f_add_QInfty_f n) (PInfty_f_idem n))

/-- `NormalizedMooreComplex.objX X n` and `degenerateSubobject X n` are complementary. -/
lemma isCompl_normalizedMooreComplex_degenerateSubobject (X : SimplicialObject A) (n : ℕ) :
    IsCompl (NormalizedMooreComplex.objX X n) (degenerateSubobject X n) := by
  rw [normalizedMooreComplex_eq_imageSubobject_PInfty, degenerateSubobject_eq_imageSubobject_QInfty]
  exact isCompl_of_idem (PInfty.f n) (QInfty.f n) (PInfty_f_add_QInfty_f n)
    (PInfty_f_idem n) (QInfty_f_idem n)

end SimplicialAbelian

end PaperLib.AlgebraicTopology.DoldKan

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan PaperLib.AlgebraicTopology.DoldKan

section SimplicialDegenerateComplex

/-- The degenerate subcomplex functor `SimplicialObject A ⥤ ChainComplex A ℕ`. -/
@[expose]
def degenerateComplex (A : Type*) [Category* A] [Abelian A] :
    SimplicialObject A ⥤ ChainComplex A ℕ where
  obj X :=
    { X := fun n ↦ (degenerateSubobject X n : A)
      d := fun i j ↦ factorThru (degenerateSubobject X j)
        ((degenerateSubobject X i).arrow ≫ K[X].d i j) (by
          have hkj : degenerateSubobject X j =
              kernelSubobject (PInfty.f j : K[X].X j ⟶ K[X].X j) :=
            degenerateSubobject_eq_kernelSubobject_PInfty X j
          rw [hkj, kernelSubobject_factors_iff, assoc, ← PInfty.comm i j]
          have h0 : (degenerateSubobject X i).arrow ≫ PInfty.f i = 0 := by
            rw [degenerateSubobject_eq_kernelSubobject_PInfty, kernelSubobject_arrow_comp]
          rw [reassoc_of% h0, zero_comp])
      shape := fun i j hij ↦ by
        rw [← cancel_mono (degenerateSubobject X j).arrow, factorThru_arrow,
          K[X].shape i j hij, comp_zero, zero_comp]
      d_comp_d' := fun i j k _ _ ↦ by
        rw [← cancel_mono (degenerateSubobject X k).arrow, assoc, factorThru_arrow,
          factorThru_arrow_assoc, assoc, K[X].d_comp_d, comp_zero, zero_comp] }
  map {X Y} f :=
    { f := fun n ↦ factorThru (degenerateSubobject Y n)
        ((degenerateSubobject X n).arrow ≫ f.app (op ⦋n⦌)) (by
          rw [degenerateSubobject_eq_kernelSubobject_PInfty, kernelSubobject_factors_iff, assoc]
          erw [PInfty_f_naturality]
          have h0 : (degenerateSubobject X n).arrow ≫ PInfty.f n = 0 := by
            rw [degenerateSubobject_eq_kernelSubobject_PInfty, kernelSubobject_arrow_comp]
          erw [reassoc_of% h0, zero_comp])
      comm' i j _ := by
        rw [← cancel_mono (degenerateSubobject Y j).arrow, assoc, factorThru_arrow,
          factorThru_arrow_assoc, assoc, ← AlternatingFaceMapComplex.map_f,
          (AlternatingFaceMapComplex.map f).comm i j]
        simp }
  map_id X := by ext n; rw [factorThru_arrow]; simp
  map_comp f g := by
    ext n; dsimp only
    simp only [factorThru_arrow, HomologicalComplex.comp_f, assoc, factorThru_arrow_assoc]
    rfl

variable {A : Type*} [Category* A] [Abelian A]

@[simp, grind =]
lemma degenerateComplex_obj_X (X : SimplicialObject A) (n : ℕ) :
    ((degenerateComplex A).obj X).X n = (degenerateSubobject X n : A) := rfl

/-- Inclusion of the degenerate subcomplex `D[X]` into `K[X]`. -/
def inclusionOfDegenerateComplexMap (X : SimplicialObject A) :
    (degenerateComplex A).obj X ⟶ (alternatingFaceMapComplex A).obj X where
  f n := (degenerateSubobject X n).arrow
  comm' i j _ := by simp only [degenerateComplex, factorThru_arrow]; rfl

@[simp, grind =]
lemma inclusionOfDegenerateComplexMap_f (X : SimplicialObject A) (n : ℕ) :
    (inclusionOfDegenerateComplexMap X).f n = (degenerateSubobject X n).arrow := by
  rw [inclusionOfDegenerateComplexMap.eq_def]

instance (X : SimplicialObject A) : Mono (inclusionOfDegenerateComplexMap X) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ inferInstanceAs (Mono (degenerateSubobject X n).arrow)

/-- Projection of `K[X]` onto the degenerate subcomplex `D[X]`, induced by `QInfty`. -/
def QInftyToDegenerateComplex (X : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj X ⟶ (degenerateComplex A).obj X where
  f n :=
    factorThru (degenerateSubobject X n) (QInfty.f n) (QInfty_f_factors_degenerateSubobject X n)
  comm' i j _ := (cancel_mono (degenerateSubobject X j).arrow).mp <| by
    dsimp only [degenerateComplex]
    refine (assoc _ _ _).trans <| (congrArg (_ ≫ ·) (factorThru_arrow _ _ _)).trans ?_
    refine (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (factorThru_arrow _ _ _)).trans ?_
    refine (QInfty.comm i j).trans <| Eq.symm <| (assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (factorThru_arrow _ _ _)

@[reassoc (attr := simp)]
lemma QInftyToDegenerateComplex_comp_inclusionOfDegenerateComplexMap (X : SimplicialObject A) :
    QInftyToDegenerateComplex X ≫ inclusionOfDegenerateComplexMap X = QInfty := by
  ext n; simp [QInftyToDegenerateComplex, inclusionOfDegenerateComplexMap]

@[reassoc (attr := simp)]
lemma inclusionOfDegenerateComplexMap_comp_QInftyToDegenerateComplex (X : SimplicialObject A) :
    inclusionOfDegenerateComplexMap X ≫ QInftyToDegenerateComplex X = 𝟙 _ := by
  rw [← cancel_mono (inclusionOfDegenerateComplexMap X), assoc,
    QInftyToDegenerateComplex_comp_inclusionOfDegenerateComplexMap, id_comp]
  ext n
  have h0 : (degenerateSubobject X n).arrow ≫ PInfty.f n = 0 := by
    rw [degenerateSubobject_eq_kernelSubobject_PInfty, kernelSubobject_arrow_comp]
  simpa [inclusionOfDegenerateComplexMap, comp_add, h0] using
    (degenerateSubobject X n).arrow ≫= PInfty_f_add_QInfty_f (X := X) n

@[reassoc (attr := simp)]
lemma inclusionOfDegenerateComplexMap_comp_PInftyToNormalizedMooreComplex
    (X : SimplicialObject A) :
    inclusionOfDegenerateComplexMap X ≫ PInftyToNormalizedMooreComplex X = 0 := by
  refine (cancel_mono (inclusionOfMooreComplexMap X)).mp ?_
  erw [assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap, zero_comp]
  ext n
  change (degenerateSubobject X n).arrow ≫ PInfty.f n = 0
  rw [← ofLE_arrow (degenerateSubobject_le_kernelSubobject_PInfty X n), assoc,
    kernelSubobject_arrow_comp, comp_zero]

/-- The short complex `D[X] ⟶ K[X] ⟶ N[X]` of a simplicial object `X`. -/
def simplicialNormalizedDegenerateShortComplex (X : SimplicialObject A) :
    ShortComplex (ChainComplex A ℕ) :=
  ShortComplex.mk (inclusionOfDegenerateComplexMap X) (PInftyToNormalizedMooreComplex X)
    (inclusionOfDegenerateComplexMap_comp_PInftyToNormalizedMooreComplex X)

/-- The canonical splitting of `D[X] ⟶ K[X] ⟶ N[X]`. -/
def simplicialNormalizedDegenerateSplitting (X : SimplicialObject A) :
    (simplicialNormalizedDegenerateShortComplex X).Splitting where
  r := QInftyToDegenerateComplex X
  s := inclusionOfMooreComplexMap X
  f_r := inclusionOfDegenerateComplexMap_comp_QInftyToDegenerateComplex X
  s_g := (splitMonoInclusionOfMooreComplexMap X).id
  id := by
    dsimp [simplicialNormalizedDegenerateShortComplex]
    rw [QInftyToDegenerateComplex_comp_inclusionOfDegenerateComplexMap]
    erw [PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
    exact (add_comm QInfty PInfty).trans PInfty_add_QInfty

lemma simplicialNormalizedDegenerateShortExact (X : SimplicialObject A) :
    (simplicialNormalizedDegenerateShortComplex X).ShortExact :=
  (simplicialNormalizedDegenerateSplitting X).shortExact

/-- **Simplicial Dold–Kan direct-sum splitting**: `K[X] ≅ N[X] ⊞ D[X]` in `ChainComplex A ℕ`. -/
def alternatingFaceMapComplexIsoNormalizedBiprodDegenerate (X : SimplicialObject A) :
    (alternatingFaceMapComplex A).obj X ≅
      (normalizedMooreComplex A).obj X ⊞ (degenerateComplex A).obj X :=
  (simplicialNormalizedDegenerateSplitting X).isoBinaryBiproduct ≪≫
    biprod.braiding ((degenerateComplex A).obj X) ((normalizedMooreComplex A).obj X)

/-- **Acyclicity of the degenerate subcomplex**: `H_q(D[X]) = 0` in every degree `q`. -/
lemma isZero_degenerateComplex_homology (X : SimplicialObject A) (q : ℕ) :
    IsZero (((degenerateComplex A).obj X).homology q) := by
  have heq : 𝟙 ((degenerateComplex A).obj X) =
      (inclusionOfDegenerateComplexMap X ≫ QInfty) ≫ QInftyToDegenerateComplex X := by
    simp [← QInftyToDegenerateComplex_comp_inclusionOfDegenerateComplexMap]
  let ht : Homotopy (𝟙 ((degenerateComplex A).obj X)) 0 :=
    (Homotopy.ofEq heq).trans <|
      (((homotopyQInftyToZero X).compLeft (inclusionOfDegenerateComplexMap X)).compRight
        (QInftyToDegenerateComplex X)).trans
        (Homotopy.ofEq (by simp :
          (inclusionOfDegenerateComplexMap X ≫ 0) ≫ QInftyToDegenerateComplex X = 0))
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ht.homologyMap_eq q, homologyMap_zero]

/-- The canonical chain map `N[X] ⟶ K[X] / D[X]` into the nondegenerate quotient complex. -/
def normalizedToNondegenerateQuotient (X : SimplicialObject A) :
    (normalizedMooreComplex A).obj X ⟶ cokernel (inclusionOfDegenerateComplexMap X) :=
  inclusionOfMooreComplexMap X ≫ cokernel.π (inclusionOfDegenerateComplexMap X)

/-- The canonical map `N[X] ⟶ K[X] / D[X]` is an isomorphism of chain complexes. -/
instance instIsIsoNormalizedToNondegenerateQuotient (X : SimplicialObject A) :
    IsIso (normalizedToNondegenerateQuotient X) :=
  isIso_splitting_to_cokernel (simplicialNormalizedDegenerateSplitting X)

/-- **Nondegenerate quotient homotopy equivalence**: `K[X] ⟶ K[X] / D[X]` is a chain homotopy
equivalence. -/
def homotopyEquivAlternatingFaceMapNondegenerateQuotient (X : SimplicialObject A) :
    HomotopyEquiv ((alternatingFaceMapComplex A).obj X)
      (cokernel (inclusionOfDegenerateComplexMap X)) :=
  (homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := X)).symm.trans
    (HomotopyEquiv.ofIso (asIso (normalizedToNondegenerateQuotient X)))

@[simp, grind =]
lemma homotopyEquivAlternatingFaceMapNondegenerateQuotient_hom (X : SimplicialObject A) :
    (homotopyEquivAlternatingFaceMapNondegenerateQuotient X).hom =
      cokernel.π (inclusionOfDegenerateComplexMap X) := by
  dsimp [homotopyEquivAlternatingFaceMapNondegenerateQuotient, HomotopyEquiv.ofIso]
  change PInftyToNormalizedMooreComplex X ≫
      (inclusionOfMooreComplexMap X ≫ cokernel.π (inclusionOfDegenerateComplexMap X)) = _
  erw [← assoc, PInftyToNormalizedMooreComplex_comp_inclusionOfMooreComplexMap]
  have h := PInfty_add_QInfty (X := X) =≫ cokernel.π (inclusionOfDegenerateComplexMap X)
  rwa [add_comp, id_comp, ← QInftyToDegenerateComplex_comp_inclusionOfDegenerateComplexMap,
    assoc, cokernel.condition, comp_zero, add_zero] at h

/-- The nondegenerate quotient projection `K[X] ⟶ K[X] / D[X]` is a quasi-isomorphism. -/
instance instQuasiIsoCokernelPiInclusionOfDegenerateComplexMap (X : SimplicialObject A) :
    QuasiIso (cokernel.π (inclusionOfDegenerateComplexMap X)) :=
  quasiIso_of_homotopyEquiv_hom (homotopyEquivAlternatingFaceMapNondegenerateQuotient X)
    (homotopyEquivAlternatingFaceMapNondegenerateQuotient_hom X)

end SimplicialDegenerateComplex

end PaperLib.AlgebraicTopology

/-! ### Cosimplicial dual projectors, normalized kernel subcomplex, and degenerate subcomplex -/

namespace PaperLib.AlgebraicTopology.DoldKan

open PaperLib.AlgebraicTopology _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan

section CosimplicialPreadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- Dual projector `cosimplicialPInfty X` on `(alternatingCofaceMapComplex C).obj X`. -/
def cosimplicialPInfty (X : CosimplicialObject C) :
    (alternatingCofaceMapComplex C).obj X ⟶ (alternatingCofaceMapComplex C).obj X :=
  (PaperLib.AlgebraicTopology.cosimplicialAlternatingIso C).inv.app X ≫
    (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor.map
      (PInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).op ≫
    (PaperLib.AlgebraicTopology.cosimplicialAlternatingIso C).hom.app X

/-- Complementary cosimplicial projector `cosimplicialQInfty X := 𝟙 - P_∞`. -/
def cosimplicialQInfty (X : CosimplicialObject C) :
    (alternatingCofaceMapComplex C).obj X ⟶ (alternatingCofaceMapComplex C).obj X :=
  𝟙 _ - cosimplicialPInfty X

lemma cosimplicialPInfty_f_op (X : CosimplicialObject C) (n : ℕ) :
    ((cosimplicialPInfty X).f n).op =
      (PInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).f n := by
  dsimp [cosimplicialPInfty]
  erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f,
    PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_hom_app_f,
    PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_inv_app_f,
    Category.id_comp, Category.comp_id]
  rfl

lemma cosimplicialQInfty_f_op (X : CosimplicialObject C) (n : ℕ) :
    ((cosimplicialQInfty X).f n).op =
      (QInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).f n := by
  have hQ : (QInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).f n =
      𝟙 _ - (PInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).f n :=
    eq_sub_of_add_eq' (PInfty_f_add_QInfty_f n)
  rw [cosimplicialQInfty, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f, op_sub,
    op_id, cosimplicialPInfty_f_op, hQ]; rfl

@[simp, grind =]
lemma cosimplicialPInfty_f_zero (X : CosimplicialObject C) :
    (cosimplicialPInfty X).f 0 = 𝟙 (X ^⦋0⦌) :=
  Quiver.Hom.op_inj (by
    change ((cosimplicialPInfty X).f 0).op = 𝟙 _; rw [cosimplicialPInfty_f_op, PInfty_f_0]; rfl)

@[simp, grind =]
lemma cosimplicialQInfty_f_zero (X : CosimplicialObject C) : (cosimplicialQInfty X).f 0 = 0 :=
  Quiver.Hom.op_inj (by
    change ((cosimplicialQInfty X).f 0).op = 0; rw [cosimplicialQInfty_f_op, QInfty_f_0]; rfl)

@[reassoc (attr := simp)]
lemma cosimplicialPInfty_idem (X : CosimplicialObject C) :
    cosimplicialPInfty X ≫ cosimplicialPInfty X = cosimplicialPInfty X := by
  ext n; refine Quiver.Hom.op_inj ?_
  change ((cosimplicialPInfty X).f n).op ≫ ((cosimplicialPInfty X).f n).op = _
  rw [cosimplicialPInfty_f_op]; exact PInfty_f_idem n

@[simp]
lemma cosimplicialPInfty_add_cosimplicialQInfty (X : CosimplicialObject C) :
    cosimplicialPInfty X + cosimplicialQInfty X = 𝟙 _ := add_sub_cancel _ _

lemma cosimplicialPInfty_f_add_cosimplicialQInfty_f (X : CosimplicialObject C) (n : ℕ) :
    (cosimplicialPInfty X).f n + (cosimplicialQInfty X).f n = 𝟙 (X ^⦋n⦌) :=
  congr($(cosimplicialPInfty_add_cosimplicialQInfty X).f n)

@[reassoc (attr := simp)]
lemma cosimplicialQInfty_idem (X : CosimplicialObject C) :
    cosimplicialQInfty X ≫ cosimplicialQInfty X = cosimplicialQInfty X := by
  simp [cosimplicialQInfty, comp_sub, sub_comp]

@[reassoc (attr := simp)]
lemma cosimplicialPInfty_comp_cosimplicialQInfty (X : CosimplicialObject C) :
    cosimplicialPInfty X ≫ cosimplicialQInfty X = 0 := by simp [cosimplicialQInfty, comp_sub]

@[reassoc (attr := simp)]
lemma cosimplicialQInfty_comp_cosimplicialPInfty (X : CosimplicialObject C) :
    cosimplicialQInfty X ≫ cosimplicialPInfty X = 0 := by simp [cosimplicialQInfty, sub_comp]

@[simp, reassoc]
lemma cosimplicialPInfty_f_naturality {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    f.app ⦋n⦌ ≫ (cosimplicialPInfty Y).f n = (cosimplicialPInfty X).f n ≫ f.app ⦋n⦌ := by
  refine Quiver.Hom.op_inj ?_
  change ((cosimplicialPInfty Y).f n).op ≫ (f.app ⦋n⦌).op =
    (f.app ⦋n⦌).op ≫ ((cosimplicialPInfty X).f n).op
  rw [cosimplicialPInfty_f_op, cosimplicialPInfty_f_op]
  exact (PInfty_f_naturality n ((cosimplicialSimplicialEquiv C).functor.map f.op)).symm

@[simp, reassoc]
lemma cosimplicialQInfty_f_naturality {X Y : CosimplicialObject C} (f : X ⟶ Y) (n : ℕ) :
    f.app ⦋n⦌ ≫ (cosimplicialQInfty Y).f n = (cosimplicialQInfty X).f n ≫ f.app ⦋n⦌ := by
  refine Quiver.Hom.op_inj ?_
  change ((cosimplicialQInfty Y).f n).op ≫ (f.app ⦋n⦌).op =
    (f.app ⦋n⦌).op ≫ ((cosimplicialQInfty X).f n).op
  rw [cosimplicialQInfty_f_op, cosimplicialQInfty_f_op]
  exact (QInfty_f_naturality n ((cosimplicialSimplicialEquiv C).functor.map f.op)).symm

@[simp, reassoc]
lemma δ_succ_comp_cosimplicialPInfty (X : CosimplicialObject C) {n : ℕ} (k : Fin (n + 1)) :
    X.δ k.succ ≫ (cosimplicialPInfty X).f (n + 1) = 0 := by
  refine Quiver.Hom.op_inj ?_
  let Y := (cosimplicialSimplicialEquiv C).functor.obj (op X)
  change ((cosimplicialPInfty X).f (n + 1)).op ≫ (X.δ k.succ).op = 0
  rw [cosimplicialPInfty_f_op]
  have h0 := HigherFacesVanish.of_P (X := Y) (n + 1) n k (by omega)
  rwa [← PInfty_f] at h0

@[simp, reassoc]
lemma cosimplicialPInfty_comp_σ (X : CosimplicialObject C) {n : ℕ} (i : Fin (n + 1)) :
    (cosimplicialPInfty X).f (n + 1) ≫ X.σ i = 0 := by
  refine Quiver.Hom.op_inj ?_
  let Y := (cosimplicialSimplicialEquiv C).functor.obj (op X)
  let p : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialPInfty X).f (n + 1)
  have hp : p.op = (PInfty (X := Y)).f (n + 1) := cosimplicialPInfty_f_op X (n + 1)
  change (p ≫ X.σ i).op = 0; rw [op_comp, hp]; exact σ_comp_PInfty Y i

lemma comp_cosimplicialQInfty_f_eq_zero_iff (X : CosimplicialObject C) {n : ℕ} {Z : C}
    (f : Z ⟶ X ^⦋n + 1⦌) :
    (∀ i : Fin (n + 1), f ≫ X.σ i = 0) ↔ f ≫ (cosimplicialQInfty X).f (n + 1) = 0 := by
  let Y := (cosimplicialSimplicialEquiv C).functor.obj (op X)
  let f' : Y _⦋n + 1⦌ ⟶ op Z := f.op
  have h := degeneraciesVanish_iff_QInfty_f_comp (X := Y) (n := n + 1) f'
  rw [degeneraciesVanish_succ_iff] at h
  have h1 : (∀ i : Fin (n + 1), f ≫ X.σ i = 0) ↔ (∀ i : Fin (n + 1), Y.σ i ≫ f' = 0) :=
    ⟨fun hf i ↦ by change (X.σ i).op ≫ f.op = 0; rw [← op_comp, hf i, op_zero],
      fun hf i ↦ Quiver.Hom.op_inj (by rw [op_comp, op_zero]; exact hf i)⟩
  let q : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialQInfty X).f (n + 1)
  have hq : q.op = (QInfty (X := Y)).f (n + 1) := cosimplicialQInfty_f_op X (n + 1)
  have h2 : f ≫ q = 0 ↔ (QInfty (X := Y)).f (n + 1) ≫ f' = 0 :=
    ⟨fun hf ↦ by
      have hf' : (f ≫ q).op = 0 := by rw [hf]; rfl
      rwa [op_comp, hq] at hf',
      fun hf ↦ Quiver.Hom.op_inj (by change (f ≫ q).op = 0; rw [op_comp, hq]; exact hf)⟩
  exact h1.trans (h.trans h2.symm)

lemma cosimplicialQInfty_f_comp_eq_zero_iff (X : CosimplicialObject C) {n : ℕ} {Z : C}
    (g : X ^⦋n + 1⦌ ⟶ Z) :
    (∀ k : Fin (n + 1), X.δ k.succ ≫ g = 0) ↔ (cosimplicialQInfty X).f (n + 1) ≫ g = 0 := by
  let Y := (cosimplicialSimplicialEquiv C).functor.obj (op X)
  let g' : op Z ⟶ Y _⦋n + 1⦌ := g.op
  have h := comp_P_eq_self_iff (X := Y) (n := n) (q := n + 1) (φ := g')
  rw [← PInfty_f] at h
  have h1 : (∀ k : Fin (n + 1), X.δ k.succ ≫ g = 0) ↔ HigherFacesVanish (n + 1) g' :=
    ⟨fun hg k _ ↦ by change g.op ≫ (X.δ k.succ).op = 0; rw [← op_comp, hg k, op_zero],
      fun hg k ↦ Quiver.Hom.op_inj (by rw [op_comp, op_zero]; exact hg k (by omega))⟩
  let q : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialQInfty X).f (n + 1)
  have hqop : q.op = (QInfty (X := Y)).f (n + 1) := cosimplicialQInfty_f_op X (n + 1)
  have h2 : g' ≫ (PInfty (X := Y)).f (n + 1) = g' ↔ q ≫ g = 0 := by
    constructor
    · intro hp
      have hs := g' ≫= PInfty_f_add_QInfty_f (X := Y) (n + 1)
      erw [comp_add, comp_id, hp, add_eq_left] at hs
      exact Quiver.Hom.op_inj (by change (q ≫ g).op = 0; rw [op_comp, hqop]; exact hs)
    · intro hq
      have hq' : g' ≫ (QInfty (X := Y)).f (n + 1) = 0 := by
        have hq0 : (q ≫ g).op = 0 := by rw [hq]; rfl
        rwa [op_comp, hqop] at hq0
      have hs := g' ≫= PInfty_f_add_QInfty_f (X := Y) (n + 1)
      erw [comp_add, comp_id, hq', add_zero] at hs; exact hs
  exact h1.trans (h.symm.trans h2)

/-- The complementary cosimplicial projector `cosimplicialQInfty X` is cochain homotopic to 0. -/
def homotopyCosimplicialQInftyToZero (X : CosimplicialObject C) :
    Homotopy (cosimplicialQInfty X) 0 := by
  let e := (PaperLib.AlgebraicTopology.cosimplicialAlternatingIso C).app X
  let U := (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor
  have hcomp : cosimplicialQInfty X =
      e.inv ≫ U.map (QInfty (X := (cosimplicialSimplicialEquiv C).functor.obj (op X))).op ≫
        e.hom := by
    ext n; refine Quiver.Hom.op_inj ?_; rw [cosimplicialQInfty_f_op]
    erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, op_comp, op_comp,
      PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_hom_app_f,
      PaperLib.AlgebraicTopology.cosimplicialAlternatingIso_inv_app_f,
      op_id, id_comp, comp_id]
    rfl
  have hz : e.inv ≫ U.map
      (0 : K[(cosimplicialSimplicialEquiv C).functor.obj (op X)] ⟶ _).op ≫ e.hom = 0 := by
    ext n; erw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, zero_comp, comp_zero]; rfl
  exact (Homotopy.ofEq hcomp).trans <|
    (((Homotopy.unop (homotopyQInftyToZero _)).compRight e.hom).compLeft e.inv).trans
      (Homotopy.ofEq hz)

end CosimplicialPreadditive

end PaperLib.AlgebraicTopology.DoldKan

namespace PaperLib.CategoryTheory.Idempotents.DoldKan

open _root_.CategoryTheory.Idempotents.DoldKan

@[reassoc (attr := simp)]
lemma alternatingCofaceToCosimplicialN_comp_cosimplicialNToAlternatingCoface
    {C : Type*} [Category* C] [Preadditive C] [IsIdempotentComplete C] [HasFiniteProducts C]
    (X : CosimplicialObject C) :
    alternatingCofaceToCosimplicialN.app X ≫ cosimplicialNToAlternatingCoface.app X =
      PaperLib.AlgebraicTopology.DoldKan.cosimplicialPInfty X := by
  let Y := (_root_.CategoryTheory.cosimplicialSimplicialEquiv C).functor.obj (op X)
  let U := (HomologicalComplex.unopEquivalence C (ComplexShape.down ℕ)).functor
  have hmid : U.map (inclusionN.app Y).op ≫ U.map (PInftyToN.app Y).op =
      U.map (_root_.AlgebraicTopology.DoldKan.PInfty (X := Y)).op :=
    (U.map_comp _ _).symm.trans <|
      congrArg U.map (op_comp.symm.trans
        (congrArg Quiver.Hom.op (PInftyToN_app_comp_inclusionN_app Y)))
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg
    ((PaperLib.AlgebraicTopology.cosimplicialAlternatingIso C).inv.app X ≫ ·) ?_
  exact (Category.assoc _ _ _).symm.trans (hmid =≫ _)

end PaperLib.CategoryTheory.Idempotents.DoldKan

namespace PaperLib.AlgebraicTopology.DoldKan

open _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan

section CosimplicialAbelian

variable {A : Type*} [Category* A] [Abelian A]

/-- The normalized cosimplicial subobject `N^n(X) = ⋂ i, ker (X.σ i)` (`⊤` at `n = 0`). -/
@[expose]
def cosimplicialNormalizedSubobject (X : CosimplicialObject A) : ∀ n : ℕ, Subobject (X ^⦋n⦌)
  | 0 => ⊤
  | n + 1 => Finset.univ.inf fun i : Fin (n + 1) ↦ kernelSubobject (X.σ i)

@[simp, grind =]
lemma cosimplicialNormalizedSubobject_zero (X : CosimplicialObject A) :
    cosimplicialNormalizedSubobject X 0 = ⊤ := rfl

@[simp, grind =]
lemma cosimplicialNormalizedSubobject_succ (X : CosimplicialObject A) (n : ℕ) :
    cosimplicialNormalizedSubobject X (n + 1) =
      Finset.univ.inf fun i : Fin (n + 1) ↦ kernelSubobject (X.σ i) := rfl

/-- The cosimplicial degenerate subobject `D^n(X) = ⨆ k, im (X.δ k.succ)` (`⊥` at `n = 0`). -/
@[expose]
def cosimplicialDegenerateSubobject (X : CosimplicialObject A) : ∀ n : ℕ, Subobject (X ^⦋n⦌)
  | 0 => ⊥
  | n + 1 => Finset.univ.sup fun k : Fin (n + 1) ↦ imageSubobject (X.δ k.succ)

@[simp, grind =]
lemma cosimplicialDegenerateSubobject_zero (X : CosimplicialObject A) :
    cosimplicialDegenerateSubobject X 0 = ⊥ := rfl

@[simp, grind =]
lemma cosimplicialDegenerateSubobject_succ (X : CosimplicialObject A) (n : ℕ) :
    cosimplicialDegenerateSubobject X (n + 1) =
      Finset.univ.sup fun k : Fin (n + 1) ↦ imageSubobject (X.δ k.succ) := rfl

lemma cosimplicialNormalizedSubobject_eq_kernelSubobject_QInfty (X : CosimplicialObject A)
    (n : ℕ) :
    cosimplicialNormalizedSubobject X n =
      kernelSubobject ((cosimplicialQInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) := by
  rcases n with _ | n
  · have hq : ((cosimplicialQInfty X).f 0 : X ^⦋0⦌ ⟶ X ^⦋0⦌) = 0 := cosimplicialQInfty_f_zero X
    change ⊤ = kernelSubobject ((cosimplicialQInfty X).f 0 : X ^⦋0⦌ ⟶ X ^⦋0⦌)
    erw [hq]; exact (kernelSubobject_zero (B := X ^⦋0⦌)).symm
  · let q : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialQInfty X).f (n + 1)
    change cosimplicialNormalizedSubobject X (n + 1) = kernelSubobject q
    refine le_antisymm ?_ ?_
    · refine le_kernelSubobject q _ ((comp_cosimplicialQInfty_f_eq_zero_iff X _).1 fun i ↦ ?_)
      have hfac := finset_inf_arrow_factors Finset.univ
        (fun j : Fin (n + 1) ↦ kernelSubobject (X.σ j)) i (Finset.mem_univ i)
      change (Finset.univ.inf fun j : Fin (n + 1) ↦ kernelSubobject (X.σ j)).arrow ≫ X.σ i = 0
      rw [← factorThru_arrow _ _ hfac, assoc, kernelSubobject_arrow_comp, comp_zero]
    · rw [cosimplicialNormalizedSubobject_succ]
      exact Finset.le_inf fun i _ ↦ le_kernelSubobject _ _
        ((comp_cosimplicialQInfty_f_eq_zero_iff X _).mpr (kernelSubobject_arrow_comp q) i)

lemma cosimplicialNormalizedSubobject_eq_imageSubobject_PInfty (X : CosimplicialObject A)
    (n : ℕ) :
    cosimplicialNormalizedSubobject X n =
      imageSubobject ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) :=
  (cosimplicialNormalizedSubobject_eq_kernelSubobject_QInfty X n).trans
    (imageSubobject_eq_kernelSubobject_of_idem ((cosimplicialPInfty X).f n)
      ((cosimplicialQInfty X).f n) (cosimplicialPInfty_f_add_cosimplicialQInfty_f X n)
      (congr($((cosimplicialPInfty_idem X)).f n))).symm

lemma cosimplicialDegenerateSubobject_eq_kernelSubobject_PInfty (X : CosimplicialObject A)
    (n : ℕ) :
    cosimplicialDegenerateSubobject X n =
      kernelSubobject ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) := by
  rcases n with _ | n
  · erw [cosimplicialDegenerateSubobject_zero, cosimplicialPInfty_f_zero]
    exact (kernelSubobject_id_eq_bot (X ^⦋0⦌)).symm
  · let p : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialPInfty X).f (n + 1)
    let q : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialQInfty X).f (n + 1)
    change cosimplicialDegenerateSubobject X (n + 1) = kernelSubobject p
    refine le_antisymm ?_ ?_
    · rw [cosimplicialDegenerateSubobject_succ]
      refine Finset.sup_le fun k _ ↦ le_kernelSubobject p _ ?_
      have hk : X.δ k.succ ≫ p = 0 := δ_succ_comp_cosimplicialPInfty X k
      rw [← cancel_epi (factorThruImageSubobject (X.δ k.succ)), imageSubobject_arrow_comp_assoc,
        hk, comp_zero]
    · let D := cosimplicialDegenerateSubobject X (n + 1)
      let π := cokernel.π D.arrow
      have hQπ : q ≫ π = 0 := by
        refine (cosimplicialQInfty_f_comp_eq_zero_iff X π).mp fun k ↦ ?_
        have hfac : D.Factors (X.δ k.succ) := factors_of_le _ (Finset.le_sup
          (f := fun j : Fin (n + 1) ↦ imageSubobject (X.δ j.succ)) (Finset.mem_univ k))
          ((Subobject.factors_iff _ _).mpr ⟨factorThruImageSubobject (X.δ k.succ), by simp⟩)
        rw [← factorThru_arrow _ _ hfac, assoc, cokernel.condition, comp_zero]
      have hPπ : p ≫ π = π := by
        have hadd : p + q = 𝟙 (X ^⦋n + 1⦌) :=
          cosimplicialPInfty_f_add_cosimplicialQInfty_f X (n + 1)
        have hπ : p ≫ π + q ≫ π = π := by rw [← add_comp, hadd, id_comp]
        rwa [hQπ, add_zero] at hπ
      refine le_trans (le_kernelSubobject _ _ ?_)
        (subobject_eq_kernelSubobject_cokernel_π D).symm.le
      change (kernelSubobject p).arrow ≫ π = 0
      rw [← hPπ, ← assoc, kernelSubobject_arrow_comp p, zero_comp]

lemma cosimplicialDegenerateSubobject_eq_imageSubobject_QInfty (X : CosimplicialObject A)
    (n : ℕ) :
    cosimplicialDegenerateSubobject X n =
      imageSubobject ((cosimplicialQInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) :=
  (cosimplicialDegenerateSubobject_eq_kernelSubobject_PInfty X n).trans
    (imageSubobject_eq_kernelSubobject_of_idem ((cosimplicialQInfty X).f n)
      ((cosimplicialPInfty X).f n)
      ((add_comm _ _).trans (cosimplicialPInfty_f_add_cosimplicialQInfty_f X n))
      (congr($((cosimplicialQInfty_idem X)).f n))).symm

/-- `cosimplicialNormalizedSubobject X n` and `cosimplicialDegenerateSubobject X n` are
complementary in `Subobject (X ^⦋n⦌)`. -/
lemma isCompl_cosimplicialNormalized_degenerateSubobject (X : CosimplicialObject A) (n : ℕ) :
    IsCompl (cosimplicialNormalizedSubobject X n) (cosimplicialDegenerateSubobject X n) := by
  rw [cosimplicialNormalizedSubobject_eq_imageSubobject_PInfty,
    cosimplicialDegenerateSubobject_eq_imageSubobject_QInfty]
  exact isCompl_of_idem ((cosimplicialPInfty X).f n) ((cosimplicialQInfty X).f n)
    (cosimplicialPInfty_f_add_cosimplicialQInfty_f X n)
    (congr($((cosimplicialPInfty_idem X)).f n)) (congr($((cosimplicialQInfty_idem X)).f n))

lemma cosimplicialNormalizedSubobject_arrow_comp_QInfty (X : CosimplicialObject A) (n : ℕ) :
    (cosimplicialNormalizedSubobject X n).arrow ≫ (cosimplicialQInfty X).f n = 0 := by
  rw [cosimplicialNormalizedSubobject_eq_kernelSubobject_QInfty]
  exact kernelSubobject_arrow_comp ((cosimplicialQInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌)

lemma cosimplicialDegenerateSubobject_arrow_comp_PInfty (X : CosimplicialObject A) (n : ℕ) :
    (cosimplicialDegenerateSubobject X n).arrow ≫ (cosimplicialPInfty X).f n = 0 := by
  rw [cosimplicialDegenerateSubobject_eq_kernelSubobject_PInfty]
  exact kernelSubobject_arrow_comp ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌)

lemma factors_cosimplicialNormalizedSubobject_iff (X : CosimplicialObject A) {n : ℕ}
    {Z : A} (g : Z ⟶ X ^⦋n⦌) :
    (cosimplicialNormalizedSubobject X n).Factors g ↔
      g ≫ (cosimplicialQInfty X).f n = 0 := by
  rw [cosimplicialNormalizedSubobject_eq_kernelSubobject_QInfty]
  exact kernelSubobject_factors_iff ((cosimplicialQInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) g

lemma factors_cosimplicialDegenerateSubobject_iff (X : CosimplicialObject A) {n : ℕ}
    {Z : A} (g : Z ⟶ X ^⦋n⦌) :
    (cosimplicialDegenerateSubobject X n).Factors g ↔
      g ≫ (cosimplicialPInfty X).f n = 0 := by
  rw [cosimplicialDegenerateSubobject_eq_kernelSubobject_PInfty]
  exact kernelSubobject_factors_iff ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) g

end CosimplicialAbelian

end PaperLib.AlgebraicTopology.DoldKan

namespace PaperLib.AlgebraicTopology

open _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan PaperLib.AlgebraicTopology.DoldKan

section CosimplicialSubcomplexes

/-- Auxiliary functor constructing a subcomplex functor from compatible `P`-annihilated
subobjects of `(alternatingCofaceMapComplex A).obj X`. -/
@[expose]
def cosimplicialSubcomplexFunctor (A : Type*) [Category* A] [Abelian A]
    (S : ∀ (X : CosimplicialObject A) (n : ℕ), Subobject (X ^⦋n⦌))
    (P : ∀ X : CosimplicialObject A,
      (alternatingCofaceMapComplex A).obj X ⟶ (alternatingCofaceMapComplex A).obj X)
    (hnat : ∀ {X Y : CosimplicialObject A} (f : X ⟶ Y) (n : ℕ),
      f.app ⦋n⦌ ≫ (P Y).f n = (P X).f n ≫ f.app ⦋n⦌)
    (harr : ∀ (X : CosimplicialObject A) (n : ℕ), (S X n).arrow ≫ (P X).f n = 0)
    (hfac : ∀ (X : CosimplicialObject A) (n : ℕ) {Z : A} (g : Z ⟶ X ^⦋n⦌),
      (S X n).Factors g ↔ g ≫ (P X).f n = 0) :
    CosimplicialObject A ⥤ CochainComplex A ℕ where
  obj X :=
    { X := fun n ↦ (S X n : A)
      d := fun i j ↦
        factorThru (S X j) ((S X i).arrow ≫ ((alternatingCofaceMapComplex A).obj X).d i j) (by
          rw [hfac]
          have hcomm := ((P X).comm i j).symm
          erw [assoc, hcomm, ← assoc, harr X i, zero_comp])
      shape := fun i j hij ↦ by
        refine (cancel_mono (S X j).arrow).mp ?_
        rw [factorThru_arrow, ((alternatingCofaceMapComplex A).obj X).shape i j hij]
        erw [comp_zero, zero_comp]
      d_comp_d' := fun i j k _ _ ↦ by
        refine (cancel_mono (S X k).arrow).mp ?_
        have h1 := factorThru_arrow (S X k)
          ((S X j).arrow ≫ ((alternatingCofaceMapComplex A).obj X).d j k)
        have h2 := factorThru_arrow (S X j)
          ((S X i).arrow ≫ ((alternatingCofaceMapComplex A).obj X).d i j)
        erw [assoc, h1 _, ← assoc, h2 _, assoc,
          ((alternatingCofaceMapComplex A).obj X).d_comp_d, comp_zero, zero_comp] }
  map {X Y} f :=
    { f := fun n ↦ factorThru (S Y n) ((S X n).arrow ≫ f.app ⦋n⦌) (by
        rw [hfac]
        let px : X ^⦋n⦌ ⟶ X ^⦋n⦌ := (P X).f n; let py : Y ^⦋n⦌ ⟶ Y ^⦋n⦌ := (P Y).f n
        have h1 : f.app ⦋n⦌ ≫ py = px ≫ f.app ⦋n⦌ := hnat f n
        have h2 : (S X n).arrow ≫ px = 0 := harr X n
        change ((S X n).arrow ≫ f.app ⦋n⦌) ≫ py = 0
        rw [assoc, h1, ← assoc, h2, zero_comp])
      comm' i j _ := by
        refine (cancel_mono (S Y j).arrow).mp ?_; dsimp only
        refine (assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (factorThru_arrow (S Y j) _ _)).trans ?_
        refine (assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) (factorThru_arrow (S Y i) _ _)).trans ?_
        refine Eq.symm <| (assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (factorThru_arrow (S Y j) _ _)).trans ?_
        refine (assoc _ _ _).symm.trans <|
          (congrArg (· ≫ _) (factorThru_arrow (S X j) _ _)).trans ?_
        have hnatf := ((alternatingCofaceMapComplex A).map f).comm i j
        erw [assoc, assoc, ← hnatf]; rfl }
  map_id X := by ext n; dsimp only; exact (factorThru_arrow _ _ _).trans (by simp)
  map_comp {X Y Z} f g := by
    ext n; dsimp only
    simp only [factorThru_arrow, HomologicalComplex.comp_f, assoc, factorThru_arrow_assoc]
    rfl

/-- The normalized cosimplicial codegeneracy-kernel subcomplex functor. -/
@[expose]
def cosimplicialNormalizedComplex (A : Type*) [Category* A] [Abelian A] :
    CosimplicialObject A ⥤ CochainComplex A ℕ :=
  cosimplicialSubcomplexFunctor A cosimplicialNormalizedSubobject cosimplicialQInfty
    (fun f n ↦ cosimplicialQInfty_f_naturality f n)
    cosimplicialNormalizedSubobject_arrow_comp_QInfty
    (fun X _ {_} g ↦ factors_cosimplicialNormalizedSubobject_iff X g)

/-- The cosimplicial degenerate subcomplex functor `CosimplicialObject A ⥤ CochainComplex A ℕ`. -/
@[expose]
def cosimplicialDegenerateComplex (A : Type*) [Category* A] [Abelian A] :
    CosimplicialObject A ⥤ CochainComplex A ℕ :=
  cosimplicialSubcomplexFunctor A cosimplicialDegenerateSubobject cosimplicialPInfty
    (fun f n ↦ cosimplicialPInfty_f_naturality f n)
    cosimplicialDegenerateSubobject_arrow_comp_PInfty
    (fun X _ {_} g ↦ factors_cosimplicialDegenerateSubobject_iff X g)

variable {A : Type*} [Category* A] [Abelian A]

@[simp, grind =]
lemma cosimplicialNormalizedComplex_obj_X (X : CosimplicialObject A) (n : ℕ) :
    ((cosimplicialNormalizedComplex A).obj X).X n = (cosimplicialNormalizedSubobject X n : A) :=
  rfl

/-- Inclusion of `cosimplicialNormalizedComplex` into `alternatingCofaceMapComplex`. -/
def inclusionOfCosimplicialNormalizedMap (X : CosimplicialObject A) :
    (cosimplicialNormalizedComplex A).obj X ⟶ (alternatingCofaceMapComplex A).obj X where
  f n := (cosimplicialNormalizedSubobject X n).arrow
  comm' _ _ _ := by
    dsimp only [cosimplicialNormalizedComplex, cosimplicialSubcomplexFunctor]
    exact (factorThru_arrow _ _ _).symm

@[simp, grind =]
lemma inclusionOfCosimplicialNormalizedMap_f (X : CosimplicialObject A) (n : ℕ) :
    (inclusionOfCosimplicialNormalizedMap X).f n =
      ((cosimplicialNormalizedSubobject X n).arrow :
        ((cosimplicialNormalizedComplex A).obj X).X n ⟶
          ((alternatingCofaceMapComplex A).obj X).X n) := by
  rw [inclusionOfCosimplicialNormalizedMap.eq_def]

instance (X : CosimplicialObject A) : Mono (inclusionOfCosimplicialNormalizedMap X) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    inferInstanceAs (Mono (cosimplicialNormalizedSubobject X n).arrow)

/-- Projection of `alternatingCofaceMapComplex` onto `cosimplicialNormalizedComplex`. -/
def cosimplicialPInftyToNormalized (X : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj X ⟶ (cosimplicialNormalizedComplex A).obj X where
  f n := factorThru (cosimplicialNormalizedSubobject X n) ((cosimplicialPInfty X).f n) (by
    erw [factors_cosimplicialNormalizedSubobject_iff]
    exact congr($((cosimplicialPInfty_comp_cosimplicialQInfty X)).f n))
  comm' i j _ := by
    refine (cancel_mono (cosimplicialNormalizedSubobject X j).arrow).mp ?_
    dsimp only [cosimplicialNormalizedComplex, cosimplicialSubcomplexFunctor]
    refine (assoc _ _ _).trans <| (congrArg (_ ≫ ·) (factorThru_arrow _ _ _)).trans ?_
    refine (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (factorThru_arrow _ _ _)).trans ?_
    refine ((cosimplicialPInfty X).comm i j).trans <| Eq.symm <| (assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (factorThru_arrow _ _ _)

@[reassoc (attr := simp)]
lemma cosimplicialPInftyToNormalized_comp_inclusion (X : CosimplicialObject A) :
    cosimplicialPInftyToNormalized X ≫ inclusionOfCosimplicialNormalizedMap X =
      cosimplicialPInfty X := by
  ext n; rw [HomologicalComplex.comp_f]
  dsimp only [cosimplicialPInftyToNormalized, inclusionOfCosimplicialNormalizedMap]
  exact factorThru_arrow _ _ _

@[reassoc (attr := simp)]
lemma inclusionOfCosimplicialNormalizedMap_comp_PInftyToNormalized (X : CosimplicialObject A) :
    inclusionOfCosimplicialNormalizedMap X ≫ cosimplicialPInftyToNormalized X = 𝟙 _ := by
  rw [← cancel_mono (inclusionOfCosimplicialNormalizedMap X), assoc,
    cosimplicialPInftyToNormalized_comp_inclusion, id_comp]
  ext n
  have hs := (cosimplicialNormalizedSubobject X n).arrow ≫=
    cosimplicialPInfty_f_add_cosimplicialQInfty_f X n
  erw [comp_add, comp_id, cosimplicialNormalizedSubobject_arrow_comp_QInfty, add_zero] at hs
  exact hs

@[simp, grind =]
lemma cosimplicialDegenerateComplex_obj_X (X : CosimplicialObject A) (n : ℕ) :
    ((cosimplicialDegenerateComplex A).obj X).X n = (cosimplicialDegenerateSubobject X n : A) :=
  rfl

/-- Inclusion of `cosimplicialDegenerateComplex` into `alternatingCofaceMapComplex`. -/
def inclusionOfCosimplicialDegenerateMap (X : CosimplicialObject A) :
    (cosimplicialDegenerateComplex A).obj X ⟶ (alternatingCofaceMapComplex A).obj X where
  f n := (cosimplicialDegenerateSubobject X n).arrow
  comm' _ _ _ := by
    dsimp only [cosimplicialDegenerateComplex, cosimplicialSubcomplexFunctor]
    exact (factorThru_arrow _ _ _).symm

@[simp, grind =]
lemma inclusionOfCosimplicialDegenerateMap_f (X : CosimplicialObject A) (n : ℕ) :
    (inclusionOfCosimplicialDegenerateMap X).f n =
      ((cosimplicialDegenerateSubobject X n).arrow :
        ((cosimplicialDegenerateComplex A).obj X).X n ⟶
          ((alternatingCofaceMapComplex A).obj X).X n) := by
  rw [inclusionOfCosimplicialDegenerateMap.eq_def]

instance (X : CosimplicialObject A) : Mono (inclusionOfCosimplicialDegenerateMap X) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    inferInstanceAs (Mono (cosimplicialDegenerateSubobject X n).arrow)

/-- Projection of `alternatingCofaceMapComplex` onto `cosimplicialDegenerateComplex`. -/
def cosimplicialQInftyToDegenerate (X : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj X ⟶ (cosimplicialDegenerateComplex A).obj X where
  f n := factorThru (cosimplicialDegenerateSubobject X n) ((cosimplicialQInfty X).f n) (by
    erw [factors_cosimplicialDegenerateSubobject_iff]
    exact congr($((cosimplicialQInfty_comp_cosimplicialPInfty X)).f n))
  comm' i j _ := by
    refine (cancel_mono (cosimplicialDegenerateSubobject X j).arrow).mp ?_
    dsimp only [cosimplicialDegenerateComplex, cosimplicialSubcomplexFunctor]
    refine (assoc _ _ _).trans <| (congrArg (_ ≫ ·) (factorThru_arrow _ _ _)).trans ?_
    refine (assoc _ _ _).symm.trans <| (congrArg (· ≫ _) (factorThru_arrow _ _ _)).trans ?_
    refine ((cosimplicialQInfty X).comm i j).trans <| Eq.symm <| (assoc _ _ _).trans ?_
    exact congrArg (_ ≫ ·) (factorThru_arrow _ _ _)

@[reassoc (attr := simp)]
lemma cosimplicialQInftyToDegenerate_comp_inclusion (X : CosimplicialObject A) :
    cosimplicialQInftyToDegenerate X ≫ inclusionOfCosimplicialDegenerateMap X =
      cosimplicialQInfty X := by
  ext n; rw [HomologicalComplex.comp_f]
  dsimp only [cosimplicialQInftyToDegenerate, inclusionOfCosimplicialDegenerateMap]
  exact factorThru_arrow _ _ _

@[reassoc (attr := simp)]
lemma inclusionOfCosimplicialDegenerateMap_comp_QInftyToDegenerate (X : CosimplicialObject A) :
    inclusionOfCosimplicialDegenerateMap X ≫ cosimplicialQInftyToDegenerate X = 𝟙 _ := by
  rw [← cancel_mono (inclusionOfCosimplicialDegenerateMap X), assoc,
    cosimplicialQInftyToDegenerate_comp_inclusion, id_comp]
  ext n
  have hs := (cosimplicialDegenerateSubobject X n).arrow ≫=
    cosimplicialPInfty_f_add_cosimplicialQInfty_f X n
  erw [comp_add, comp_id, cosimplicialDegenerateSubobject_arrow_comp_PInfty, zero_add] at hs
  exact hs

@[reassoc (attr := simp)]
lemma inclusionOfCosimplicialDegenerateMap_comp_PInftyToNormalized (X : CosimplicialObject A) :
    inclusionOfCosimplicialDegenerateMap X ≫ cosimplicialPInftyToNormalized X = 0 := by
  rw [← cancel_mono (inclusionOfCosimplicialNormalizedMap X), assoc,
    cosimplicialPInftyToNormalized_comp_inclusion, zero_comp]
  ext n; exact cosimplicialDegenerateSubobject_arrow_comp_PInfty X n

/-- The short complex `D_co[X] ⟶ C[X] ⟶ N_co[X]` of a cosimplicial object `X`. -/
def cosimplicialNormalizedDegenerateShortComplex (X : CosimplicialObject A) :
    ShortComplex (CochainComplex A ℕ) :=
  ShortComplex.mk (inclusionOfCosimplicialDegenerateMap X) (cosimplicialPInftyToNormalized X)
    (inclusionOfCosimplicialDegenerateMap_comp_PInftyToNormalized X)

/-- The canonical splitting of `D_co[X] ⟶ C[X] ⟶ N_co[X]`. -/
def cosimplicialNormalizedDegenerateSplitting (X : CosimplicialObject A) :
    (cosimplicialNormalizedDegenerateShortComplex X).Splitting where
  r := cosimplicialQInftyToDegenerate X
  s := inclusionOfCosimplicialNormalizedMap X
  f_r := inclusionOfCosimplicialDegenerateMap_comp_QInftyToDegenerate X
  s_g := inclusionOfCosimplicialNormalizedMap_comp_PInftyToNormalized X
  id := by
    change cosimplicialQInftyToDegenerate X ≫ inclusionOfCosimplicialDegenerateMap X +
        cosimplicialPInftyToNormalized X ≫ inclusionOfCosimplicialNormalizedMap X =
      𝟙 ((alternatingCofaceMapComplex A).obj X)
    rw [cosimplicialQInftyToDegenerate_comp_inclusion,
      cosimplicialPInftyToNormalized_comp_inclusion, add_comm,
      cosimplicialPInfty_add_cosimplicialQInfty]

/-- The short complex `D_co[X] ⟶ C[X] ⟶ N_co[X]` is short exact. -/
lemma cosimplicialNormalizedDegenerateShortExact (X : CosimplicialObject A) :
    (cosimplicialNormalizedDegenerateShortComplex X).ShortExact :=
  (cosimplicialNormalizedDegenerateSplitting X).shortExact

/-- **Cosimplicial Dold–Kan direct-sum splitting**: `C[X] ≅ N_co[X] ⊞ D_co[X]`. -/
def alternatingCofaceMapComplexIsoNormalizedBiprodDegenerate (X : CosimplicialObject A) :
    (alternatingCofaceMapComplex A).obj X ≅
      (cosimplicialNormalizedComplex A).obj X ⊞ (cosimplicialDegenerateComplex A).obj X :=
  (cosimplicialNormalizedDegenerateSplitting X).isoBinaryBiproduct ≪≫
    biprod.braiding ((cosimplicialDegenerateComplex A).obj X)
      ((cosimplicialNormalizedComplex A).obj X)

open PaperLib.CategoryTheory.Idempotents.DoldKan in
/-- Canonical isomorphism between `cosimplicialNormalizedComplex A` and `cosimplicialN`. -/
def cosimplicialNormalizedIsoCosimplicialN (X : CosimplicialObject A) :
    (cosimplicialNormalizedComplex A).obj X ≅
      PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialN.obj X :=
  let isoIdem : (cosimplicialNormalizedComplex A).obj X ≅
      PaperLib.CategoryTheory.Idempotents.DoldKan.cosimplicialN.obj X :=
    { hom := inclusionOfCosimplicialNormalizedMap X ≫ alternatingCofaceToCosimplicialN.app X
      inv := cosimplicialNToAlternatingCoface.app X ≫ cosimplicialPInftyToNormalized X
      hom_inv_id := by
        have hcomp :=
          alternatingCofaceToCosimplicialN_comp_cosimplicialNToAlternatingCoface X
        rw [assoc]; erw [reassoc_of% hcomp]
        rw [← cancel_mono (inclusionOfCosimplicialNormalizedMap X), assoc, assoc,
          cosimplicialPInftyToNormalized_comp_inclusion, cosimplicialPInfty_idem,
          ← cosimplicialPInftyToNormalized_comp_inclusion X, ← assoc,
          inclusionOfCosimplicialNormalizedMap_comp_PInftyToNormalized, id_comp]
      inv_hom_id := by
        have h_epi : Epi (alternatingCofaceToCosimplicialN.app X) :=
          epi_of_epi_fac (cosimplicialNToAlternatingCoface_app_retract X)
        rw [assoc, ← assoc (cosimplicialPInftyToNormalized X),
          cosimplicialPInftyToNormalized_comp_inclusion]
        apply h_epi.left_cancellation; rw [comp_id]
        have hcomp :=
          alternatingCofaceToCosimplicialN_comp_cosimplicialNToAlternatingCoface X
        have hretract := cosimplicialNToAlternatingCoface_app_retract X
        rw [← assoc, hcomp, cosimplicialPInfty_idem_assoc, ← hcomp, assoc, hretract, comp_id] }
  isoIdem ≪≫ eqToIso
    (congrArg (·.obj X) PaperLib.CategoryTheory.Abelian.DoldKan.cosimplicialN_def.symm)

/-- The canonical cochain map `N_co[X] ⟶ C[X] / D_co[X]` into the nondegenerate quotient. -/
def cosimplicialNormalizedToNondegenerateQuotient (X : CosimplicialObject A) :
    (cosimplicialNormalizedComplex A).obj X ⟶
      cokernel (inclusionOfCosimplicialDegenerateMap X) :=
  inclusionOfCosimplicialNormalizedMap X ≫ cokernel.π (inclusionOfCosimplicialDegenerateMap X)

/-- The canonical map `N_co[X] ⟶ C[X] / D_co[X]` is an isomorphism of cochain complexes. -/
instance instIsIsoCosimplicialNormalizedToNondegenerateQuotient (X : CosimplicialObject A) :
    IsIso (cosimplicialNormalizedToNondegenerateQuotient X) :=
  isIso_splitting_to_cokernel (cosimplicialNormalizedDegenerateSplitting X)

/-- **Acyclicity of the cosimplicial degenerate subcomplex**: `H^q(D_co[X]) = 0` for all `q`. -/
lemma isZero_cosimplicialDegenerateComplex_homology (X : CosimplicialObject A) (q : ℕ) :
    IsZero (((cosimplicialDegenerateComplex A).obj X).homology q) := by
  have h1 : 𝟙 ((cosimplicialDegenerateComplex A).obj X) =
      (inclusionOfCosimplicialDegenerateMap X ≫ cosimplicialQInfty X) ≫
        cosimplicialQInftyToDegenerate X := by
    simp [← cosimplicialQInftyToDegenerate_comp_inclusion]
  have h2 : (inclusionOfCosimplicialDegenerateMap X ≫ (0 : _ ⟶ _)) ≫
      cosimplicialQInftyToDegenerate X = 0 := by simp
  let ht : Homotopy (𝟙 ((cosimplicialDegenerateComplex A).obj X)) 0 :=
    (Homotopy.ofEq h1).trans
      ((((homotopyCosimplicialQInftyToZero X).compLeft
        (inclusionOfCosimplicialDegenerateMap X)).compRight
        (cosimplicialQInftyToDegenerate X)).trans (Homotopy.ofEq h2))
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ht.homologyMap_eq q, homologyMap_zero]

open PaperLib.CategoryTheory.Idempotents.DoldKan in
/-- **Cochain homotopy equivalence for the normalized kernel subcomplex**: `N_co[X] ≃ₕ C[X]`. -/
def homotopyEquivCosimplicialNormalizedAlternatingCoface (X : CosimplicialObject A) :
    HomotopyEquiv ((cosimplicialNormalizedComplex A).obj X)
      ((alternatingCofaceMapComplex A).obj X) where
  hom := inclusionOfCosimplicialNormalizedMap X
  inv := cosimplicialPInftyToNormalized X
  homotopyHomInvId := Homotopy.ofEq (inclusionOfCosimplicialNormalizedMap_comp_PInftyToNormalized X)
  homotopyInvHomId := by
    refine (Homotopy.ofEq (cosimplicialPInftyToNormalized_comp_inclusion X)).trans ?_
    have hcomp := alternatingCofaceToCosimplicialN_comp_cosimplicialNToAlternatingCoface X
    exact (Homotopy.ofEq hcomp.symm).trans (homotopyCosimplicialPInftyToId X)

/-- The inclusion `N_co[X] ⟶ C[X]` is a quasi-isomorphism. -/
instance instQuasiIsoInclusionOfCosimplicialNormalizedMap (X : CosimplicialObject A) :
    QuasiIso (inclusionOfCosimplicialNormalizedMap X) :=
  quasiIso_of_homotopyEquiv_hom (homotopyEquivCosimplicialNormalizedAlternatingCoface X) rfl

/-- Canonical cohomology isomorphism `H^q(N_co[X]) ≅ H^q(C[X])`. -/
def cosimplicialNormalizedHomologyIsoAlternatingCoface (X : CosimplicialObject A) (q : ℕ) :
    ((cosimplicialNormalizedComplex A).obj X).homology q ≅
      ((alternatingCofaceMapComplex A).obj X).homology q :=
  (homotopyEquivCosimplicialNormalizedAlternatingCoface X).toHomologyIso q

/-- **Nondegenerate cosimplicial quotient homotopy equivalence**: `C[X] ≃ₕ C[X] / D_co[X]`. -/
def homotopyEquivAlternatingCofaceNondegenerateQuotient (X : CosimplicialObject A) :
    HomotopyEquiv ((alternatingCofaceMapComplex A).obj X)
      (cokernel (inclusionOfCosimplicialDegenerateMap X)) :=
  (homotopyEquivCosimplicialNormalizedAlternatingCoface X).symm.trans
    (HomotopyEquiv.ofIso (asIso (cosimplicialNormalizedToNondegenerateQuotient X)))

@[simp, grind =]
lemma homotopyEquivAlternatingCofaceNondegenerateQuotient_hom (X : CosimplicialObject A) :
    (homotopyEquivAlternatingCofaceNondegenerateQuotient X).hom =
      cokernel.π (inclusionOfCosimplicialDegenerateMap X) := by
  dsimp [homotopyEquivAlternatingCofaceNondegenerateQuotient, HomotopyEquiv.ofIso]
  change cosimplicialPInftyToNormalized X ≫ inclusionOfCosimplicialNormalizedMap X ≫
    cokernel.π (inclusionOfCosimplicialDegenerateMap X) = _
  rw [← assoc, cosimplicialPInftyToNormalized_comp_inclusion]
  have h := cosimplicialPInfty_add_cosimplicialQInfty X =≫
    cokernel.π (inclusionOfCosimplicialDegenerateMap X)
  rwa [add_comp, id_comp, ← cosimplicialQInftyToDegenerate_comp_inclusion, assoc,
    cokernel.condition, comp_zero, add_zero] at h

/-- The nondegenerate quotient projection `C[X] ⟶ C[X] / D_co[X]` is a quasi-isomorphism. -/
instance instQuasiIsoCokernelPiInclusionOfCosimplicialDegenerateMap (X : CosimplicialObject A) :
    QuasiIso (cokernel.π (inclusionOfCosimplicialDegenerateMap X)) :=
  quasiIso_of_homotopyEquiv_hom (homotopyEquivAlternatingCofaceNondegenerateQuotient X)
    (homotopyEquivAlternatingCofaceNondegenerateQuotient_hom X)

end CosimplicialSubcomplexes

end PaperLib.AlgebraicTopology

/-! ### Concrete `ModuleCat R` elementwise characterizations -/

namespace PaperLib.CategoryTheory

open PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.DoldKan
open _root_.CategoryTheory _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan

section ModuleCatBridge

private lemma subobjectModule_kernelSubobject {R : Type u} [Ring R]
    {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ModuleCat.subobjectModule M (kernelSubobject f) = LinearMap.ker f.hom := by
  refine le_antisymm ?_ fun x hx ↦
    ⟨ModuleCat.toKernelSubobject ⟨x, hx⟩, ModuleCat.toKernelSubobject_arrow ⟨x, hx⟩⟩
  rintro _ ⟨x, rfl⟩; simp [← CategoryTheory.comp_apply]

private lemma subobjectModule_imageSubobject {R : Type u} [Ring R]
    {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    ModuleCat.subobjectModule N (imageSubobject f) = LinearMap.range f.hom := by
  refine le_antisymm ?_ fun _ ⟨x, hx⟩ ↦
    ⟨factorThruImageSubobject f x,
      by rw [← CategoryTheory.comp_apply, imageSubobject_arrow_comp, hx]⟩
  rintro _ ⟨x, rfl⟩
  have hepi : Epi (factorThruImageSubobject f) := inferInstance
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).1 hepi x
  exact ⟨y, by rw [← CategoryTheory.comp_apply, imageSubobject_arrow_comp]⟩

private lemma orderIso_finset_inf {α β ι : Type*} [SemilatticeInf α] [OrderTop α]
    [CompleteLattice β] (e : α ≃o β) (f : ι → α) [Fintype ι] :
    e (Finset.univ.inf f) = ⨅ i : ι, e (f i) :=
  le_antisymm (le_iInf fun i ↦ e.monotone (Finset.inf_le (Finset.mem_univ i)))
    (e.symm_apply_le.mp <| Finset.le_inf fun i _ ↦ e.symm_apply_le.mpr (iInf_le _ i))

private lemma orderIso_finset_sup {α β ι : Type*} [SemilatticeSup α] [OrderBot α]
    [CompleteLattice β] (e : α ≃o β) (f : ι → α) [Fintype ι] :
    e (Finset.univ.sup f) = ⨆ i : ι, e (f i) :=
  le_antisymm (e.le_symm_apply.mp <| Finset.sup_le fun i _ ↦
    e.le_symm_apply.mpr (le_iSup (fun j ↦ e (f j)) i))
    (iSup_le fun i ↦ e.monotone (Finset.le_sup (Finset.mem_univ i)))

private lemma orderIso_isCompl {α β : Type*} [PartialOrder α] [BoundedOrder α]
    [PartialOrder β] [BoundedOrder β] (e : α ≃o β) {x y : α} (h : IsCompl x y) :
    IsCompl (e x) (e y) :=
  ⟨fun _ hzx hzy ↦ by
    simpa [OrderIso.map_bot] using e.monotone
      (h.disjoint (e.symm_apply_le.mpr hzx) (e.symm_apply_le.mpr hzy)),
   fun _ hxz hyz ↦ by
    simpa [OrderIso.map_top] using e.monotone
      (h.codisjoint (e.le_symm_apply.mpr hxz) (e.le_symm_apply.mpr hyz))⟩

end ModuleCatBridge

namespace CosimplicialObject

variable {R : Type u} [Ring R] (X : CosimplicialObject (ModuleCat.{v} R))

/-- The normalized codegeneracy-kernel submodule of `X ^⦋n⦌`: `⊤` at `0`, and
`⨅ i : Fin (n + 1), LinearMap.ker (X.σ i).hom` at `n + 1`. -/
@[expose]
def cosimplicialNormalizedSubmodule : ∀ n : ℕ, Submodule R (X ^⦋n⦌)
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), LinearMap.ker (X.σ i).hom

@[simp, grind =]
lemma cosimplicialNormalizedSubmodule_zero : cosimplicialNormalizedSubmodule X 0 = ⊤ := rfl

@[simp, grind =]
lemma mem_cosimplicialNormalizedSubmodule_succ {n : ℕ} (x : X ^⦋n + 1⦌) :
    x ∈ cosimplicialNormalizedSubmodule X (n + 1) ↔ ∀ i : Fin (n + 1), X.σ i x = 0 := by
  simp [cosimplicialNormalizedSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]

/-- The degenerate submodule of `X ^⦋n⦌`: `⊥` at `0`, and
`⨆ k : Fin (n + 1), LinearMap.range (X.δ k.succ).hom` at `n + 1`. -/
@[expose]
def cosimplicialDegenerateSubmodule : ∀ n : ℕ, Submodule R (X ^⦋n⦌)
  | 0 => ⊥
  | n + 1 => ⨆ k : Fin (n + 1), LinearMap.range (X.δ k.succ).hom

@[simp, grind =]
lemma cosimplicialDegenerateSubmodule_zero : cosimplicialDegenerateSubmodule X 0 = ⊥ := rfl

@[simp]
lemma δ_succ_mem_cosimplicialDegenerateSubmodule {n : ℕ} (k : Fin (n + 1)) (y : X ^⦋n⦌) :
    X.δ k.succ y ∈ cosimplicialDegenerateSubmodule X (n + 1) :=
  Submodule.mem_iSup_of_mem k (LinearMap.mem_range_self _ y)

private lemma cosimplicialNormalizedSubmodule_eq_subobjectModule (n : ℕ) :
    cosimplicialNormalizedSubmodule X n =
      ModuleCat.subobjectModule (X ^⦋n⦌) (cosimplicialNormalizedSubobject X n) := by
  rcases n with _ | n
  · exact (OrderIso.map_top (ModuleCat.subobjectModule (X ^⦋0⦌))).symm
  · rw [cosimplicialNormalizedSubobject_succ, orderIso_finset_inf]
    simp only [subobjectModule_kernelSubobject]; rfl

private lemma cosimplicialDegenerateSubmodule_eq_subobjectModule (n : ℕ) :
    cosimplicialDegenerateSubmodule X n =
      ModuleCat.subobjectModule (X ^⦋n⦌) (cosimplicialDegenerateSubobject X n) := by
  rcases n with _ | n
  · exact (OrderIso.map_bot (ModuleCat.subobjectModule (X ^⦋0⦌))).symm
  · rw [cosimplicialDegenerateSubobject_succ, orderIso_finset_sup]
    simp only [subobjectModule_imageSubobject]; rfl

/-- **Direct-sum complement in `ModuleCat R`**: `cosimplicialNormalizedSubmodule X n` and
`cosimplicialDegenerateSubmodule X n` are complementary submodules of `X ^⦋n⦌`. -/
theorem isCompl_cosimplicialNormalizedSubmodule_degenerateSubmodule (n : ℕ) :
    IsCompl (cosimplicialNormalizedSubmodule X n) (cosimplicialDegenerateSubmodule X n) := by
  rw [cosimplicialNormalizedSubmodule_eq_subobjectModule,
    cosimplicialDegenerateSubmodule_eq_subobjectModule]
  exact orderIso_isCompl (ModuleCat.subobjectModule (X ^⦋n⦌))
    (isCompl_cosimplicialNormalized_degenerateSubobject X n)

@[simp]
lemma cosimplicialPInfty_f_mem_cosimplicialNormalizedSubmodule (n : ℕ) (x : X ^⦋n⦌) :
    ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) x ∈ cosimplicialNormalizedSubmodule X n := by
  rcases n with _ | n
  · exact trivial
  · let p : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌ := (cosimplicialPInfty X).f (n + 1)
    change p x ∈ cosimplicialNormalizedSubmodule X (n + 1)
    rw [mem_cosimplicialNormalizedSubmodule_succ]
    intro i
    have hσ : p ≫ X.σ i = 0 := cosimplicialPInfty_comp_σ X i
    rw [← CategoryTheory.comp_apply p (X.σ i) x, hσ]; simp

@[simp]
lemma cosimplicialQInfty_f_mem_cosimplicialDegenerateSubmodule (n : ℕ) (x : X ^⦋n⦌) :
    ((cosimplicialQInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) x ∈ cosimplicialDegenerateSubmodule X n := by
  let q : X ^⦋n⦌ ⟶ X ^⦋n⦌ := (cosimplicialQInfty X).f n
  have hsub : cosimplicialDegenerateSubobject X n = imageSubobject q :=
    cosimplicialDegenerateSubobject_eq_imageSubobject_QInfty X n
  change q x ∈ cosimplicialDegenerateSubmodule X n
  rw [cosimplicialDegenerateSubmodule_eq_subobjectModule, hsub, subobjectModule_imageSubobject]
  exact LinearMap.mem_range_self _ x

/-- `cosimplicialPInfty` fixes elements of `cosimplicialNormalizedSubmodule X n`. -/
lemma cosimplicialPInfty_f_apply_of_mem_normalized {n : ℕ} {x : X ^⦋n⦌}
    (hx : x ∈ cosimplicialNormalizedSubmodule X n) :
    ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) x = x := by
  rcases n with _ | n
  · rw [cosimplicialPInfty_f_zero]; rfl
  · let S := cosimplicialNormalizedSubmodule X (n + 1)
    have hQ : ModuleCat.ofHom S.subtype ≫ (cosimplicialQInfty X).f (n + 1) = 0 :=
      (comp_cosimplicialQInfty_f_eq_zero_iff X (ModuleCat.ofHom S.subtype)).1 fun i ↦ by
        ext ⟨y, hy⟩; exact (mem_cosimplicialNormalizedSubmodule_succ X y).1 hy i
    have hs := ModuleCat.ofHom S.subtype ≫=
      cosimplicialPInfty_f_add_cosimplicialQInfty_f X (n + 1)
    erw [comp_add, comp_id, hQ, add_zero] at hs
    exact congr($hs ⟨x, hx⟩)

/-- `cosimplicialPInfty` vanishes on `cosimplicialDegenerateSubmodule X n`. -/
lemma cosimplicialPInfty_f_apply_of_mem_degenerate {n : ℕ} {x : X ^⦋n⦌}
    (hx : x ∈ cosimplicialDegenerateSubmodule X n) :
    ((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) x = 0 := by
  let p : X ^⦋n⦌ ⟶ X ^⦋n⦌ := (cosimplicialPInfty X).f n
  have hsub : cosimplicialDegenerateSubobject X n = kernelSubobject p :=
    cosimplicialDegenerateSubobject_eq_kernelSubobject_PInfty X n
  rw [cosimplicialDegenerateSubmodule_eq_subobjectModule, hsub, subobjectModule_kernelSubobject,
    LinearMap.mem_ker] at hx
  exact hx

/-- The alternating coface differential preserves `cosimplicialNormalizedSubmodule`. -/
lemma alternatingCofaceMapComplex_d_mem_cosimplicialNormalizedSubmodule {n : ℕ} {x : X ^⦋n⦌}
    (hx : x ∈ cosimplicialNormalizedSubmodule X n) :
    ((alternatingCofaceMapComplex (ModuleCat.{v} R)).obj X).d n (n + 1) x ∈
      cosimplicialNormalizedSubmodule X (n + 1) := by
  let d : X ^⦋n⦌ ⟶ X ^⦋n + 1⦌ :=
    ((alternatingCofaceMapComplex (ModuleCat.{v} R)).obj X).d n (n + 1)
  have hcomm : d (((cosimplicialPInfty X).f n : X ^⦋n⦌ ⟶ X ^⦋n⦌) x) =
      ((cosimplicialPInfty X).f (n + 1) : X ^⦋n + 1⦌ ⟶ X ^⦋n + 1⦌) (d x) := by
    have hc := (cosimplicialPInfty X).comm n (n + 1)
    exact (CategoryTheory.comp_apply _ d x).symm.trans
      ((congrArg (fun φ ↦ φ x) hc).trans (CategoryTheory.comp_apply d _ x))
  rw [cosimplicialPInfty_f_apply_of_mem_normalized X hx] at hcomm
  change d x ∈ cosimplicialNormalizedSubmodule X (n + 1)
  rw [hcomm]; exact cosimplicialPInfty_f_mem_cosimplicialNormalizedSubmodule X (n + 1) (d x)

/-- **Concrete linear quotient equivalence**: `cosimplicialNormalizedSubmodule X n ≃ₗ[R]
(X ^⦋n⦌) ⧸ cosimplicialDegenerateSubmodule X n`. -/
def cosimplicialNormalizedToQuotientLinearEquiv (n : ℕ) :
    cosimplicialNormalizedSubmodule X n ≃ₗ[R]
      (X ^⦋n⦌) ⧸ cosimplicialDegenerateSubmodule X n :=
  ((cosimplicialDegenerateSubmodule X n).quotientEquivOfIsCompl
    (cosimplicialNormalizedSubmodule X n)
    (isCompl_cosimplicialNormalizedSubmodule_degenerateSubmodule X n).symm).symm

@[simp, grind =]
lemma cosimplicialNormalizedToQuotientLinearEquiv_apply (n : ℕ)
    (x : cosimplicialNormalizedSubmodule X n) :
    cosimplicialNormalizedToQuotientLinearEquiv X n x = Submodule.Quotient.mk (x : X ^⦋n⦌) := by
  rw [cosimplicialNormalizedToQuotientLinearEquiv.eq_def]; rfl

end CosimplicialObject

namespace SimplicialObject

variable {R : Type u} [Ring R] (X : SimplicialObject (ModuleCat.{v} R))

/-- The normalized Moore submodule of `X _⦋n⦌`. -/
@[expose]
def simplicialNormalizedSubmodule : ∀ n : ℕ, Submodule R (X _⦋n⦌)
  | 0 => ⊤
  | n + 1 => ⨅ i : Fin (n + 1), LinearMap.ker (X.δ i.succ).hom

/-- The degenerate submodule of `X _⦋n⦌`. -/
@[expose]
def simplicialDegenerateSubmodule : ∀ n : ℕ, Submodule R (X _⦋n⦌)
  | 0 => ⊥
  | n + 1 => ⨆ i : Fin (n + 1), LinearMap.range (X.σ i).hom

/-- **Simplicial direct-sum complement in `ModuleCat R`**: `simplicialNormalizedSubmodule X n`
and `simplicialDegenerateSubmodule X n` are complementary submodules of `X _⦋n⦌`. -/
theorem isCompl_simplicialNormalizedSubmodule_degenerateSubmodule (n : ℕ) :
    IsCompl (simplicialNormalizedSubmodule X n) (simplicialDegenerateSubmodule X n) := by
  have h1 : simplicialNormalizedSubmodule X n =
      ModuleCat.subobjectModule (X _⦋n⦌) (NormalizedMooreComplex.objX X n) := by
    rcases n with _ | n
    · exact (OrderIso.map_top (ModuleCat.subobjectModule (X _⦋0⦌))).symm
    · rw [NormalizedMooreComplex.objX_add_one, orderIso_finset_inf]
      simp only [subobjectModule_kernelSubobject]; rfl
  have h2 : simplicialDegenerateSubmodule X n =
      ModuleCat.subobjectModule (X _⦋n⦌) (degenerateSubobject X n) := by
    rcases n with _ | n
    · exact (OrderIso.map_bot (ModuleCat.subobjectModule (X _⦋0⦌))).symm
    · rw [degenerateSubobject_succ, orderIso_finset_sup]
      simp only [subobjectModule_imageSubobject]; rfl
  rw [h1, h2]
  exact orderIso_isCompl (ModuleCat.subobjectModule (X _⦋n⦌))
    (isCompl_normalizedMooreComplex_degenerateSubobject X n)

end SimplicialObject

end PaperLib.CategoryTheory

/-! ### `[Nontrivial]` separating witnesses in `AddCommGrpCat.{0}` -/

namespace PaperLib.CategoryTheory.Abelian.DoldKan

open PaperLib.AlgebraicTopology PaperLib.AlgebraicTopology.DoldKan
open _root_.CategoryTheory _root_.AlgebraicTopology _root_.AlgebraicTopology.DoldKan

section Witness

private lemma not_isZero_of_nontrivial_ab {G : AddCommGrpCat.{0}} [Nontrivial G] : ¬ IsZero G := by
  intro hz; obtain ⟨a, b, hab⟩ := ‹Nontrivial G›
  have ha : AddCommGrpCat.ofHom (zmultiplesHom G a) = 0 := hz.eq_of_tgt _ 0
  have hb : AddCommGrpCat.ofHom (zmultiplesHom G b) = 0 := hz.eq_of_tgt _ 0
  have ha' : a = 0 := by
    simpa using DFunLike.congr_fun (congrArg ConcreteCategory.hom ha) (1 : ℤ)
  have hb' : b = 0 := by
    simpa using DFunLike.congr_fun (congrArg ConcreteCategory.hom hb) (1 : ℤ)
  exact hab (ha'.trans hb'.symm)

private lemma isZero_of_subsingleton_ab {G : AddCommGrpCat.{0}} [Subsingleton G] : IsZero G :=
  { unique_to := fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by ext x; rw [Subsingleton.elim x 0, map_zero]; rfl⟩⟩
    unique_from := fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ by ext x; exact Subsingleton.elim (f x) 0⟩⟩ }

/-- The constant cosimplicial abelian group at `ℤ`. -/
@[expose]
def constCosimplicialInt : CosimplicialObject AddCommGrpCat.{0} :=
  (CosimplicialObject.const AddCommGrpCat.{0}).obj (AddCommGrpCat.of ℤ)

/-- Degree `0` of `(cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj constCosimplicialInt`
is nontrivial (isomorphic to `ℤ`). -/
instance instNontrivialCosimplicialNormalizedConstIntZero :
    Nontrivial (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      constCosimplicialInt).X 0) := by
  rw [cosimplicialNormalizedComplex_obj_X, cosimplicialNormalizedSubobject_zero]
  exact (@asIso _ _ _ _ (⊤ : Subobject (constCosimplicialInt ^⦋0⦌)).arrow
    Subobject.isIso_top_arrow : _ ≅ AddCommGrpCat.of ℤ).addCommGroupIsoToAddEquiv.nontrivial

/-- Degree `0` of the normalized subcomplex of `constCosimplicialInt` is nonzero. -/
theorem not_isZero_cosimplicialNormalized_constInt_zero :
    ¬ IsZero (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj constCosimplicialInt).X 0) :=
  not_isZero_of_nontrivial_ab

/-- Every positive degree of the normalized subcomplex of `constCosimplicialInt` is zero. -/
theorem isZero_cosimplicialNormalized_constInt_succ (n : ℕ) :
    IsZero (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      constCosimplicialInt).X (n + 1)) := by
  have hbot : cosimplicialNormalizedSubobject constCosimplicialInt (n + 1) = ⊥ := by
    rw [eq_bot_iff, cosimplicialNormalizedSubobject_succ]
    refine (Finset.inf_le (Finset.mem_univ (0 : Fin (n + 1)))).trans (Subobject.le_of_factors ?_)
    have hf := kernelSubobject_arrow_comp (constCosimplicialInt.σ (0 : Fin (n + 1)))
    change _ ≫ 𝟙 _ = 0 at hf; rw [comp_id] at hf; rw [hf]; exact Subobject.factors_zero
  rw [cosimplicialNormalizedComplex_obj_X, hbot]
  exact IsZero.of_iso (isZero_zero AddCommGrpCat.{0})
    (Subobject.botCoeIsoZero (B := constCosimplicialInt ^⦋n + 1⦌))

/-- Degree `0` of the degenerate subcomplex of `constCosimplicialInt` is zero. -/
theorem isZero_cosimplicialDegenerate_constInt_zero :
    IsZero (((cosimplicialDegenerateComplex AddCommGrpCat.{0}).obj constCosimplicialInt).X 0) := by
  rw [cosimplicialDegenerateComplex_obj_X, cosimplicialDegenerateSubobject_zero]
  exact IsZero.of_iso (isZero_zero AddCommGrpCat.{0})
    (Subobject.botCoeIsoZero (B := constCosimplicialInt ^⦋0⦌))

/-- The degree-`1` cohomology of `cosimplicialNormalizedComplex` on
`cosimplicialΓ.obj cosimplicialTwoTermComplex` is nonzero. -/
theorem not_isZero_cosimplicialNormalized_twoTermComplex_homology_one :
    ¬ IsZero (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 1) := by
  rw [(cosimplicialNormalizedHomologyIsoAlternatingCoface
    (cosimplicialΓ.obj cosimplicialTwoTermComplex) 1).isZero_iff]
  exact not_isZero_alternatingCoface_twoTermComplex_homology_one

/-- Degree `1` of the normalized subcomplex of `cosimplicialΓ.obj cosimplicialTwoTermComplex`
is nontrivial. -/
instance instNontrivialCosimplicialNormalizedTwoTermOne :
    Nontrivial (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).X 1) := by
  by_contra! hsub
  have hz : IsZero (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).X 1) := isZero_of_subsingleton_ab
  exact not_isZero_cosimplicialNormalized_twoTermComplex_homology_one
    (ShortComplex.isZero_homology_of_isZero_X₂ _ hz)

/-- Degree-`1` cohomology of the degenerate subcomplex of
`cosimplicialΓ.obj cosimplicialTwoTermComplex` vanishes. -/
theorem isZero_cosimplicialDegenerate_twoTermComplex_homology_one :
    IsZero (((cosimplicialDegenerateComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 1) :=
  isZero_cosimplicialDegenerateComplex_homology _ 1

/-- Degree-`2` cohomology of the normalized subcomplex of
`cosimplicialΓ.obj cosimplicialTwoTermComplex` vanishes. -/
theorem isZero_cosimplicialNormalized_twoTermComplex_homology_two :
    IsZero (((cosimplicialNormalizedComplex AddCommGrpCat.{0}).obj
      (cosimplicialΓ.obj cosimplicialTwoTermComplex)).homology 2) := by
  rw [(cosimplicialNormalizedHomologyIsoAlternatingCoface
    (cosimplicialΓ.obj cosimplicialTwoTermComplex) 2).isZero_iff]
  exact isZero_alternatingCoface_twoTermComplex_homology_two

end Witness

end PaperLib.CategoryTheory.Abelian.DoldKan

end
