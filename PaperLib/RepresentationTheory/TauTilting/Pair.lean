module

public import PaperLib.RepresentationTheory.TauTilting.Basic
public import PaperLib.RepresentationTheory.Tilting.TorsionPair.SmaloDuality
public import TauCeti.Algebra.Module.AuslanderReiten.HomCokernel
public import TauCeti.Algebra.Module.ProjectiveCover.Multiplicity

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Category.ModuleCat.KrullSchmidt
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite
import TauCeti.RingTheory.Semisimple.Schur

/-!
# $\tau$-Rigid Pairs, Pair $\delta$/$g$-Vectors, and the Hom-Cokernel Formula

This module defines $\tau$-rigid pairs, $\tau$-tilting pairs, basic $\tau$-rigid/tilting pairs,
direct summand pairs, and pair $\delta$- and $g$-vectors over an arbitrary field `k` and
finite-dimensional `k`-algebra `Λ`, and establishes:

1. **Predicates, summand relation, and $\delta$/$g$-vectors**:
   `ModuleCat.IsTauRigidModulePair`, `ModuleCat.IsTauTiltingPair`, `ModuleCat.IsBasicTauRigidPair`,
   `ModuleCat.IsBasicTauTiltingPair`, `ModuleCat.IsDirectSummandPair`,
   `ModuleCat.isDirectSummandPair_iff_additiveClosure`, `ModuleCat.pairDeltaVector`,
   `ModuleCat.pairGVector`, `ModuleCat.pairGVector_zero_indecProj`, and isomorphism invariance.
2. **Auslander–Reiten Hom-cokernel $\delta$-vector formula**:
   `ModuleCat.endSimpleDim`, `ModuleCat.hom_sub_hom_arTranslate_eq_sum_deltaVector`, and
   `ModuleCat.pairDeltaVector_weighted_pairing_eq`.

## Main declarations

* `ModuleCat.IsTauRigidModulePair`, `ModuleCat.IsTauTiltingPair`, `ModuleCat.IsBasicTauRigidPair`,
  `ModuleCat.IsBasicTauTiltingPair`, `ModuleCat.IsDirectSummandPair`,
  `ModuleCat.pairDeltaVector`, `ModuleCat.pairGVector`, `ModuleCat.pairGVector_zero_indecProj`.
* `ModuleCat.endSimpleDim`, `ModuleCat.hom_sub_hom_arTranslate_eq_sum_deltaVector`,
  `ModuleCat.pairDeltaVector_weighted_pairing_eq`.
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

/-! ### 1. $\tau$-Rigid Pairs, $\tau$-Tilting Pairs, and Pair $\delta$/$g$-Vectors -/

section PairDefs

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

/-- A pair `(M, P)` of left `Λ`-modules is a **$\tau$-rigid pair** if `P` is projective, `M` is
$\tau$-rigid, and `Hom_Λ(P, M) = 0`. -/
def IsTauRigidModulePair (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] : Prop :=
  Projective P ∧ IsTauRigid k M ∧ Subsingleton (P ⟶ M)

lemma isTauRigidModulePair_def (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauRigidModulePair k M P = (Projective P ∧ IsTauRigid k M ∧ Subsingleton (P ⟶ M)) := rfl

@[simp, grind =]
lemma isTauRigidModulePair_iff (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauRigidModulePair k M P ↔ Projective P ∧ IsTauRigid k M ∧ Subsingleton (P ⟶ M) := Iff.rfl

/-- A $\tau$-rigid pair `(M, P)` is a **$\tau$-tilting pair** (support $\tau$-tilting pair) if
`|M| + |P| = |Λ|`. -/
def IsTauTiltingPair (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] : Prop :=
  IsTauRigidModulePair k M P ∧ numIndecSummands M + numIndecSummands P =
    numIndecSummands (ModuleCat.of Λ Λ)

lemma isTauTiltingPair_def (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauTiltingPair k M P =
      (IsTauRigidModulePair k M P ∧
        numIndecSummands M + numIndecSummands P = numIndecSummands (ModuleCat.of Λ Λ)) := rfl

@[simp, grind =]
lemma isTauTiltingPair_iff (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] :
    IsTauTiltingPair k M P ↔
      IsTauRigidModulePair k M P ∧
        numIndecSummands M + numIndecSummands P = numIndecSummands (ModuleCat.of Λ Λ) := Iff.rfl

/-- A pair `(M, P)` is a **basic $\tau$-rigid pair** if it is a $\tau$-rigid pair and both `M`
and `P` are basic modules. -/
def IsBasicTauRigidPair (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] : Prop :=
  IsTauRigidModulePair k M P ∧ IsBasic M ∧ IsBasic P

lemma isBasicTauRigidPair_def (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] :
    IsBasicTauRigidPair k M P = (IsTauRigidModulePair k M P ∧ IsBasic M ∧ IsBasic P) := rfl

@[simp, grind =]
lemma isBasicTauRigidPair_iff (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] :
    IsBasicTauRigidPair k M P ↔ IsTauRigidModulePair k M P ∧ IsBasic M ∧ IsBasic P :=
  Iff.rfl

/-- A pair `(M, P)` is a **basic $\tau$-tilting pair** if it is a $\tau$-tilting pair and both
`M` and `P` are basic modules. -/
def IsBasicTauTiltingPair (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] : Prop :=
  IsTauTiltingPair k M P ∧ IsBasic M ∧ IsBasic P

lemma isBasicTauTiltingPair_def (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] :
    IsBasicTauTiltingPair k M P =
      (IsTauTiltingPair k M P ∧ IsBasic M ∧ IsBasic P) := rfl

@[simp, grind =]
lemma isBasicTauTiltingPair_iff (M P : ModuleCat.{u} Λ) [Module.Finite Λ M]
    [IsArtinian Λ M] [IsArtinian Λ P] :
    IsBasicTauTiltingPair k M P ↔
      IsTauTiltingPair k M P ∧ IsBasic M ∧ IsBasic P := Iff.rfl

end PairDefs

section PairAPI

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

/-- A pair `(U, Q)` is a **direct summand pair** of `(M, P)` if `U` is a retract of `M` and `Q`
is a retract of `P`. -/
def IsDirectSummandPair (U Q M P : ModuleCat.{u} Λ) : Prop :=
  Nonempty (Retract U M) ∧ Nonempty (Retract Q P)

lemma isDirectSummandPair_def (U Q M P : ModuleCat.{u} Λ) :
    IsDirectSummandPair U Q M P = (Nonempty (Retract U M) ∧ Nonempty (Retract Q P)) := rfl

@[simp, grind =]
lemma isDirectSummandPair_iff (U Q M P : ModuleCat.{u} Λ) :
    IsDirectSummandPair U Q M P ↔ Nonempty (Retract U M) ∧ Nonempty (Retract Q P) := Iff.rfl

theorem isDirectSummandPair_of_iso {U U' Q Q' M M' P P' : ModuleCat.{u} Λ}
    (eU : U ≅ U') (eQ : Q ≅ Q') (eM : M ≅ M') (eP : P ≅ P') :
    IsDirectSummandPair U Q M P ↔ IsDirectSummandPair U' Q' M' P' := by
  simp only [isDirectSummandPair_iff]
  exact and_congr
    ⟨fun ⟨r⟩ ↦ ⟨eU.symm.retract.trans (r.trans eM.retract)⟩,
      fun ⟨r⟩ ↦ ⟨eU.retract.trans (r.trans eM.symm.retract)⟩⟩
    ⟨fun ⟨r⟩ ↦ ⟨eQ.symm.retract.trans (r.trans eP.retract)⟩,
      fun ⟨r⟩ ↦ ⟨eQ.retract.trans (r.trans eP.symm.retract)⟩⟩

private lemma finiteDimensional_of_retract_pair {X M : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (r : Retract X M) : FiniteDimensional k X :=
  have : Mono r.i := ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
  (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])

private lemma finiteDimensional_biproduct_pair {n : ℕ} {U : Fin n → ModuleCat.{u} Λ}
    (hfin : ∀ i, FiniteDimensional k (U i)) :
    FiniteDimensional k (biproduct U : ModuleCat.{u} Λ) :=
  (finDimProp_iff k Λ _).mp (prop_biproduct_fin U fun i ↦ (finDimProp_iff k Λ _).mpr (hfin i))

private lemma retract_of_isBasicModule_of_additiveClosure {U M : ModuleCat.{u} Λ}
    [FiniteDimensional k U] [FiniteDimensional k M]
    (hU : let : IsArtinian Λ U := isArtinian_of_tower k inferInstance; IsBasic U)
    (hadd : TauCeti.additiveClosure M U) : Nonempty (Retract U M) := by
  classical
  let : IsNoetherian Λ U := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ U := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  obtain ⟨r, F, hFind, hFneq, ⟨eU⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) U).mp hU
  have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦ finiteDimensional_of_retract_pair (k := k)
    { i := biproduct.ι F i ≫ eU.inv, r := eU.hom ≫ biproduct.π F i, retract := by simp }
  obtain ⟨m, Q, hQind, ⟨eM⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct M
  have hQfin : ∀ j, FiniteDimensional k (Q j) := fun j ↦ finiteDimensional_of_retract_pair (k := k)
    { i := biproduct.ι Q j ≫ eM.inv, r := eM.hom ≫ biproduct.π Q j, retract := by simp }
  have hMtoU_iso : ∀ i : Fin r, ∃ j : Fin m, Nonempty (F i ≅ Q j) := fun i ↦ by
    let rFiU : Retract (F i) U :=
      { i := biproduct.ι F i ≫ eU.inv, r := eU.hom ≫ biproduct.π F i, retract := by simp }
    have hF_add : TauCeti.additiveClosure M (F i) :=
      (TauCeti.additiveClosure M).prop_of_retract rFiU hadd
    obtain ⟨d', ⟨rFd'⟩⟩ := TauCeti.additiveClosure_iff.mp hF_add
    let Md' := biproduct (fun _ : Fin d' ↦ M)
    have hMd' : FiniteDimensional k Md' :=
      finiteDimensional_biproduct_pair (k := k) fun _ ↦ inferInstance
    have : FiniteDimensional k (F i) := hFfin i
    have : IsLocalRing (End (F i)) := isLocalRing_end_of_indecomposable (k := k) (hFind i)
    let term (p : Fin d' × Fin m) : F i ⟶ F i :=
      (rFd'.i ≫ biproduct.π (fun _ : Fin d' ↦ M) p.1 ≫ eM.hom ≫ biproduct.π Q p.2) ≫
      (biproduct.ι Q p.2 ≫ eM.inv ≫ biproduct.ι (fun _ : Fin d' ↦ M) p.1 ≫ rFd'.r)
    have hsum1 : ∑ p : Fin d' × Fin m, term p = 𝟙 (F i) := by
      calc ∑ p : Fin d' × Fin m, term p
          = rFd'.i ≫ (∑ a : Fin d', biproduct.π (fun _ : Fin d' ↦ M) a ≫ eM.hom ≫
              (∑ j : Fin m, biproduct.π Q j ≫ biproduct.ι Q j) ≫
              eM.inv ≫ biproduct.ι (fun _ : Fin d' ↦ M) a) ≫ rFd'.r := by
            rw [Fintype.sum_prod_type]
            simp only [term, Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
        _ = 𝟙 (F i) := by
            simp only [biproduct.total, Category.id_comp, Iso.hom_inv_id_assoc, rFd'.retract]
    have hsum_end : ∑ p : Fin d' × Fin m, End.of (term p) = 1 := by
      apply End.ext
      have hfold : (∑ p : Fin d' × Fin m, End.of (term p)).asHom =
          ∑ p : Fin d' × Fin m, term p := by
        induction (Finset.univ : Finset (Fin d' × Fin m)) using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => simp
      rw [hfold, hsum1]; rfl
    obtain ⟨⟨a, j⟩, _, hp⟩ := IsLocalRing.exists_of_isUnit_sum (hsum_end ▸ isUnit_one)
    have hiso : IsIso (term (a, j)) := (isUnit_end_iff_isIso _).mp hp
    refine ⟨j, ?_⟩
    by_contra hne
    exact not_isIso_comp_of_not_nonempty_iso (hFind i) (hQind j) hne _ _ hiso
  choose idx hidx using hMtoU_iso
  have hidx_inj : Function.Injective idx := fun i₁ i₂ h ↦ by
    by_contra hne
    exact hFneq i₁ i₂ hne ⟨(hidx i₁).some ≪≫ eqToIso (congrArg Q h) ≪≫ (hidx i₂).some.symm⟩
  let eF (i : Fin r) : F i ≅ Q (idx i) := (hidx i).some
  let inc : U ⟶ M :=
    eU.hom ≫ biproduct.desc (fun i ↦ (eF i).hom ≫ biproduct.ι Q (idx i) ≫ eM.inv)
  let ret : M ⟶ U :=
    eM.hom ≫ biproduct.desc (fun j ↦
      if h : ∃ i, idx i = j then
        let i := h.choose
        eqToHom (congrArg Q h.choose_spec.symm) ≫ (eF i).inv ≫ biproduct.ι F i ≫ eU.inv
      else 0)
  refine ⟨{ i := inc, r := ret, retract := ?_ }⟩
  rw [← cancel_epi eU.inv, Category.comp_id]
  apply biproduct.hom_ext'; intro i
  simp only [inc, ret, Category.assoc, Iso.inv_hom_id_assoc, biproduct.ι_desc_assoc]
  rw [biproduct.ι_desc]
  have hex : ∃ i', idx i' = idx i := ⟨i, rfl⟩
  rw [dite_eq_left hex]
  have hi_eq : hex.choose = i := hidx_inj hex.choose_spec
  have hcomp_eq : ∀ i' (hi' : i' = i),
      (eF i).hom ≫ eqToHom (congrArg Q (congrArg idx hi'.symm)) ≫
        (eF i').inv ≫ biproduct.ι F i' ≫ eU.inv = biproduct.ι F i ≫ eU.inv := by
    rintro _ rfl; simp
  exact hcomp_eq hex.choose hi_eq

/-- For basic finite-dimensional pairs `(U, Q)` and `(M, P)`, `IsDirectSummandPair U Q M P` holds
if and only if `U ∈ add(M)` and `Q ∈ add(P)`. -/
theorem isDirectSummandPair_iff_additiveClosure {U Q M P : ModuleCat.{u} Λ}
    [FiniteDimensional k U] [FiniteDimensional k Q]
    [FiniteDimensional k M] [FiniteDimensional k P]
    (hU : let : IsArtinian Λ U := isArtinian_of_tower k inferInstance; IsBasic U)
    (hQ : let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance; IsBasic Q) :
    IsDirectSummandPair U Q M P ↔
      TauCeti.additiveClosure M U ∧ TauCeti.additiveClosure P Q := by
  refine ⟨fun ⟨⟨rU⟩, ⟨rQ⟩⟩ ↦ ⟨(TauCeti.additiveClosure M).prop_of_retract rU
      (TauCeti.additiveClosure_self M),
    (TauCeti.additiveClosure P).prop_of_retract rQ (TauCeti.additiveClosure_self P)⟩,
    fun ⟨hMU, hPQ⟩ ↦ ⟨retract_of_isBasicModule_of_additiveClosure (k := k) hU hMU,
      retract_of_isBasicModule_of_additiveClosure (k := k) hQ hPQ⟩⟩

section PairVectors

variable [IsArtinianRing Λ]

/-- The **$\delta$-vector** of a pair `(M, P)` of finitely generated `Λ`-modules, defined as
`deltaVector Pfam M - deltaVector Pfam P`. -/
noncomputable def pairDeltaVector {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] : Fin n → ℤ :=
  deltaVector Pfam M - deltaVector Pfam P

lemma pairDeltaVector_def {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] :
    pairDeltaVector Pfam M P = deltaVector Pfam M - deltaVector Pfam P := rfl

@[simp, grind =]
lemma pairDeltaVector_apply {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] (i : Fin n) :
    pairDeltaVector Pfam M P i = deltaVector Pfam M i - deltaVector Pfam P i := rfl

theorem pairDeltaVector_of_iso {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    {M M' P P' : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ M']
    [Module.Finite Λ P] [Module.Finite Λ P'] (eM : M ≅ M') (eP : P ≅ P') :
    pairDeltaVector Pfam M P = pairDeltaVector Pfam M' P' := by
  rw [pairDeltaVector_def, pairDeltaVector_def, deltaVector_of_iso Pfam eM,
    deltaVector_of_iso Pfam eP]

theorem pairDeltaVector_zero_left {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (P : ModuleCat.{u} Λ) [Module.Finite Λ (0 : ModuleCat.{u} Λ)] [Module.Finite Λ P] :
    pairDeltaVector Pfam 0 P = - deltaVector Pfam P := by
  rw [pairDeltaVector_def, deltaVector_zero, zero_sub]

theorem pairDeltaVector_zero_right {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ (0 : ModuleCat.{u} Λ)] :
    pairDeltaVector Pfam M 0 = deltaVector Pfam M := by
  rw [pairDeltaVector_def, deltaVector_zero, sub_zero]

/-- The **$g$-vector** of a pair `(M, P)` of finitely generated `Λ`-modules, defined as
`- pairDeltaVector Pfam M P`. -/
noncomputable def pairGVector {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] : Fin n → ℤ :=
  - pairDeltaVector Pfam M P

lemma pairGVector_def {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] :
    pairGVector Pfam M P = - pairDeltaVector Pfam M P := rfl

@[simp, grind =]
lemma pairGVector_apply {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (M P : ModuleCat.{u} Λ) [Module.Finite Λ M] [Module.Finite Λ P] (i : Fin n) :
    pairGVector Pfam M P i = - pairDeltaVector Pfam M P i := rfl

theorem pairGVector_of_iso {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    {M M' P P' : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ M']
    [Module.Finite Λ P] [Module.Finite Λ P'] (eM : M ≅ M') (eP : P ≅ P') :
    pairGVector Pfam M P = pairGVector Pfam M' P' := by
  rw [pairGVector_def, pairGVector_def, pairDeltaVector_of_iso Pfam eM eP]

/-- For the `j`-th indecomposable projective `Pfam j`,
`pairGVector Pfam 0 (Pfam j) = Pi.single j 1`. -/
theorem pairGVector_zero_indecProj {n : ℕ} (Pfam : Fin n → ModuleCat.{u} Λ)
    (hPfin : ∀ i, Module.Finite Λ (Pfam i)) (hPproj : ∀ i, Projective (Pfam i))
    (hPind : ∀ i, Indecomposable (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j)) (j : Fin n) :
    let _ := hPfin j
    let : Subsingleton (0 : ModuleCat.{u} Λ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
    pairGVector Pfam 0 (Pfam j) = Pi.single j 1 := by
  dsimp only
  let : Subsingleton (0 : ModuleCat.{u} Λ) :=
    ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
  let : Module.Finite Λ (0 : ModuleCat.{u} Λ) := inferInstance
  let _ := hPfin j
  have hModProj : ∀ i, Module.Projective Λ (Pfam i) := fun i ↦
    have := hPproj i; ModuleCat.projective_of_module_projective (Pfam i)
  rw [pairGVector_def, pairDeltaVector_zero_left, neg_neg,
    deltaVector_indecProj Pfam hPfin hModProj hPind hPneq j]

end PairVectors

section PairIsoInvariance

variable [FiniteDimensional k Λ]

lemma IsTauRigid.of_iso {M N : ModuleCat.{u} Λ} [Module.Finite Λ M] [Module.Finite Λ N]
    (hM : IsTauRigid k M) (e : M ≅ N) : IsTauRigid k N := by
  rw [isTauRigid_iff] at hM ⊢
  obtain ⟨eT⟩ := nonempty_iso_arTranslate_of_iso k k e
  exact ⟨fun f g ↦ by
    have h1 := Subsingleton.elim (e.hom ≫ f ≫ eT.inv) (e.hom ≫ g ≫ eT.inv)
    have h2 := congrArg (fun φ ↦ e.inv ≫ φ ≫ eT.hom) h1
    simpa [Category.assoc] using h2⟩

theorem IsTauRigidModulePair.of_iso {M M' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ M] [Module.Finite Λ M'] (h : IsTauRigidModulePair k M P)
    (eM : M ≅ M') (eP : P ≅ P') : IsTauRigidModulePair k M' P' :=
  ⟨Projective.of_iso eP h.1, IsTauRigid.of_iso h.2.1 eM,
    ⟨fun f g ↦ by
      have h1 := h.2.2.elim (eP.hom ≫ f ≫ eM.inv) (eP.hom ≫ g ≫ eM.inv)
      have h2 := congrArg (fun φ ↦ eP.inv ≫ φ ≫ eM.hom) h1
      simpa [Category.assoc] using h2⟩⟩

theorem IsTauTiltingPair.of_iso {M M' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ M] [Module.Finite Λ M'] (h : IsTauTiltingPair k M P)
    (eM : M ≅ M') (eP : P ≅ P') : IsTauTiltingPair k M' P' :=
  ⟨h.1.of_iso eM eP, by
    rw [← numIndecSummands_of_iso eM, ← numIndecSummands_of_iso eP]; exact h.2⟩

theorem IsBasicTauRigidPair.of_iso {M M' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ M] [Module.Finite Λ M']
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ M']
    [IsNoetherian Λ P] [IsArtinian Λ P] [IsArtinian Λ P']
    (h : IsBasicTauRigidPair k M P) (eM : M ≅ M') (eP : P ≅ P') :
    IsBasicTauRigidPair k M' P' :=
  ⟨h.1.of_iso eM eP, h.2.1.of_iso eM, h.2.2.of_iso eP⟩

theorem IsBasicTauTiltingPair.of_iso {M M' P P' : ModuleCat.{u} Λ}
    [Module.Finite Λ M] [Module.Finite Λ M']
    [IsNoetherian Λ M] [IsArtinian Λ M] [IsArtinian Λ M']
    [IsNoetherian Λ P] [IsArtinian Λ P] [IsArtinian Λ P']
    (h : IsBasicTauTiltingPair k M P) (eM : M ≅ M') (eP : P ≅ P') :
    IsBasicTauTiltingPair k M' P' :=
  ⟨h.1.of_iso eM eP, h.2.1.of_iso eM, h.2.2.of_iso eP⟩

end PairIsoInvariance

end PairAPI

/-! ### 2. Auslander–Reiten Hom-Cokernel $\delta$-Vector Formula -/

section HomCokernelDelta

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- The `k`-dimension `dim_k End_Λ(S i)` of the endomorphism division ring of each simple module
in a family `Sfam : Fin n → ModuleCat.{u} Λ`. -/
noncomputable def endSimpleDim {n : ℕ} (Sfam : Fin n → ModuleCat.{u} Λ) (i : Fin n) : ℕ :=
  Module.finrank k (Module.End Λ (Sfam i))

lemma endSimpleDim_def {n : ℕ} (Sfam : Fin n → ModuleCat.{u} Λ) :
    endSimpleDim k Sfam = fun i ↦ Module.finrank k (Module.End Λ (Sfam i)) := rfl

@[simp, grind =]
lemma endSimpleDim_apply {n : ℕ} (Sfam : Fin n → ModuleCat.{u} Λ) (i : Fin n) :
    endSimpleDim k Sfam i = Module.finrank k (Module.End Λ (Sfam i)) := rfl

theorem endSimpleDim_pos {n : ℕ} (Sfam : Fin n → ModuleCat.{u} Λ)
    (hSfin : ∀ i, FiniteDimensional k (Sfam i)) (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i))
    (i : Fin n) : 0 < endSimpleDim k Sfam i :=
  have := hSfin i
  have := hSsimp i
  TauCeti.finrank_end_pos

private noncomputable def directSumLinearEquivPiHom {m : ℕ} (F : Fin m → ModuleCat.{u} Λ)
    (X : ModuleCat.{u} Λ) :
    (DirectSum (Fin m) (fun a ↦ (F a : Type u)) →ₗ[Λ] X) ≃ₗ[k]
      (∀ a : Fin m, (F a →ₗ[Λ] X)) where
  toFun φ a := φ.comp (DirectSum.lof Λ (Fin m) (fun b ↦ (F b : Type u)) a)
  invFun ψ := DirectSum.toModule Λ (Fin m) X ψ
  left_inv φ := DirectSum.linearMap_ext Λ fun a ↦ LinearMap.ext fun x ↦ by simp
  right_inv ψ := funext fun a ↦ LinearMap.ext fun x ↦ by simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma finrank_hom_eq_sum_multiplicity_mul_endSimpleDim
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    (Q X : ModuleCat.{u} Λ) [FiniteDimensional k Q] [Projective Q] [FiniteDimensional k X] :
    let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    (Module.finrank k (Q ⟶ X) : ℤ) =
      ∑ i : Fin n, (TauCeti.indecomposableMultiplicity Λ Q (Pfam i) : ℤ) *
        (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) := by
  classical
  let : IsNoetherian Λ Q := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  obtain ⟨m, F, hFind, ⟨eQ⟩⟩ := TauCeti.exists_indecomposable_iso_biproduct Q
  have hFfin : ∀ a, FiniteDimensional k (F a) := fun a ↦ finiteDimensional_of_retract_pair (k := k)
    { i := biproduct.ι F a ≫ eQ.inv, r := eQ.hom ≫ biproduct.π F a, retract := by simp }
  have hFproj : ∀ a, Projective (F a) := fun a ↦ Retract.projective
    { i := biproduct.ι F a ≫ eQ.inv, r := eQ.hom ≫ biproduct.π F a, retract := by simp }
  choose idx hidx using fun a : Fin m ↦ hPexh (F a) (hFfin a) (hFproj a) (hFind a)
  let eBipDS : ((biproduct F : ModuleCat.{u} Λ) : Type u) ≃ₗ[Λ]
      DirectSum (Fin m) fun a ↦ (F a : Type u) :=
    TauCeti.biproductDirectSumEquiv F
  let eQds : (Q : Type u) ≃ₗ[Λ] DirectSum (Fin m) fun a ↦ (F a : Type u) :=
    eQ.toLinearEquiv.trans eBipDS
  let eHom1 : (Q ⟶ X) ≃ₗ[k] ((Q : Type u) →ₗ[Λ] (X : Type u)) := ModuleCat.homLinearEquiv (S := k)
  let eHom2 : ((Q : Type u) →ₗ[Λ] (X : Type u)) ≃ₗ[k]
      (DirectSum (Fin m) (fun a ↦ (F a : Type u)) →ₗ[Λ] (X : Type u)) :=
    LinearEquiv.congrLeft (X : Type u) k eQds
  let eHom3 : (DirectSum (Fin m) (fun a ↦ (F a : Type u)) →ₗ[Λ] (X : Type u)) ≃ₗ[k]
      ∀ a : Fin m, ((F a : Type u) →ₗ[Λ] (X : Type u)) :=
    directSumLinearEquivPiHom k F X
  let eHom4 : (∀ a : Fin m, ((F a : Type u) →ₗ[Λ] (X : Type u))) ≃ₗ[k]
      ∀ a : Fin m, ((Pfam (idx a) : Type u) →ₗ[Λ] (X : Type u)) :=
    LinearEquiv.piCongrRight fun a ↦ LinearEquiv.congrLeft (X : Type u) k
      (hidx a).some.toLinearEquiv
  have hHomEquiv : (Q ⟶ X) ≃ₗ[k] ∀ a : Fin m, (Pfam (idx a) →ₗ[Λ] X) :=
    eHom1.trans (eHom2.trans (eHom3.trans eHom4))
  have hHomDim : Module.finrank k (Q ⟶ X) =
      ∑ a : Fin m, Module.finrank k (Pfam (idx a) →ₗ[Λ] X) := by
    have : ∀ a : Fin m, FiniteDimensional k (Pfam (idx a) →ₗ[Λ] X) := fun a ↦
      have := hPfin (idx a)
      Module.Finite.of_injective
        ({ toFun := fun f ↦ f.restrictScalars k,
           map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
          (Pfam (idx a) →ₗ[Λ] X) →ₗ[k] (Pfam (idx a) →ₗ[k] X))
        fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
    rw [hHomEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hEach : ∀ a : Fin m,
      Module.finrank k (Pfam (idx a) →ₗ[Λ] X) =
        dimVector Sfam X (idx a) * endSimpleDim k Sfam (idx a) := fun a ↦ by
    have := hSsimp (idx a)
    rw [dimVector_apply, endSimpleDim_apply]
    exact (hπcov (idx a)).finrank_linearMap_eq_jordanHolderMultiplicity_mul_finrank_end X
  have hMult : ∀ i : Fin n,
      TauCeti.indecomposableMultiplicity Λ Q (Pfam i) =
        (Finset.univ.filter (fun a : Fin m ↦ idx a = i)).card := fun i ↦ by
    rw [Module.indecomposableMultiplicity_eq_natCard_of_directSum (A := Λ) (M := Q) (N := Pfam i)
      eQds (fun a ↦ (TauCeti.indecomposable_iff_isIndecomposableModule (F a)).mp (hFind a)),
      Nat.card_eq_fintype_card, ← Fintype.card_coe (Finset.univ.filter (fun a : Fin m ↦ idx a = i))]
    refine Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl (Fin m)) fun a ↦ ?_)
    simp only [Equiv.refl_apply, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨ea⟩
      by_contra hne
      exact hPneq (idx a) i hne ⟨(hidx a).some.symm ≪≫ ea.toModuleIso⟩
    · intro hai; subst hai; exact ⟨(hidx a).some.toLinearEquiv⟩
  rw [hHomDim]
  simp_rw [hEach]
  push_cast
  have hfib : (∑ a : Fin m, (dimVector Sfam X (idx a) : ℤ) * (endSimpleDim k Sfam (idx a) : ℤ)) =
      ∑ i : Fin n, ∑ _a ∈ Finset.univ.filter (fun a ↦ idx a = i),
        (dimVector Sfam X i : ℤ) * (endSimpleDim k Sfam i : ℤ) := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin m)) idx
      (fun a ↦ (dimVector Sfam X (idx a) : ℤ) * (endSimpleDim k Sfam (idx a) : ℤ))]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(Finset.mem_filter.mp ha).2]
  rw [hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, ← hMult i]
  ring

/-- **Auslander–Reiten Hom-Cokernel `δ`-Vector Formula** (`\label{lem:tt-hom-cokernel}`):
for any matched exhaustive projective/simple families `(Pfam, Sfam)` with projective covers
`πfam i : Pfam i →ₗ[Λ] Sfam i` and finite-dimensional `U, X`,
`∑ i, deltaVector Pfam U i * endSimpleDim k Sfam i * dimVector Sfam X i =`
`dim_k Hom(U, X) - dim_k Hom(X, τ U)`. -/
theorem hom_sub_hom_arTranslate_eq_sum_deltaVector [FiniteDimensional k Λ]
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    (U X : ModuleCat.{u} Λ) [FiniteDimensional k U] [FiniteDimensional k X] :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    ∑ i : Fin n, deltaVector Pfam U i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) =
      (Module.finrank k (U ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k U) : ℤ) := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  let : Module.Finite Λ X := Module.Finite.of_restrictScalars_finite k Λ X
  let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  have : Module.FinitePresentation Λ U := Module.finitePresentation_of_finite Λ U
  obtain ⟨pres, hpres⟩ := FiniteProjectivePresentation.exists_isMinimal (M := U)
  let : Module.Finite Λ pres.P₀ := pres.finite₀
  let : Module.Projective Λ pres.P₀ := pres.projective₀
  let : Module.Finite Λ pres.P₁ := pres.finite₁
  let : Module.Projective Λ pres.P₁ := pres.projective₁
  have hP0fin : FiniteDimensional k pres.P₀ := Module.Finite.trans Λ pres.P₀
  have hP1fin : FiniteDimensional k pres.P₁ := Module.Finite.trans Λ pres.P₁
  have hP0proj : Projective pres.P₀ :=
    (IsProjective.iff_projective (R := Λ) pres.P₀).mp inferInstance
  have hP1proj : Projective pres.P₁ :=
    (IsProjective.iff_projective (R := Λ) pres.P₁).mp inferInstance
  let : IsNoetherian Λ pres.P₀ := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ pres.P₀ := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ pres.P₁ := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ pres.P₁ := isArtinian_of_tower k inferInstance
  have hdelta := deltaVector_eq_of_isMinimalProjectivePresentation Pfam (M := U) hpres
  simp_rw [hdelta, sub_mul, Finset.sum_sub_distrib]
  have h0 := finrank_hom_eq_sum_multiplicity_mul_endSimpleDim k Pfam Sfam πfam hPfin
    hPneq hPexh hSsimp hπcov pres.P₀ X
  have h1 := finrank_hom_eq_sum_multiplicity_mul_endSimpleDim k Pfam Sfam πfam hPfin
    hPneq hPexh hSsimp hπcov pres.P₁ X
  rw [← h0, ← h1]
  let pstar : (pres.P₀ →ₗ[Λ] X) →ₗ[k] (pres.P₁ →ₗ[Λ] X) := pres.p.lcomp k X
  have hpstar_ker : LinearMap.ker pstar =
      LinearMap.range ((pres.π.lcomp k X : (U →ₗ[Λ] X) →ₗ[k] (pres.P₀ →ₗ[Λ] X))) := by
    ext g
    simp only [LinearMap.mem_ker, pstar, LinearMap.mem_range]
    constructor
    · intro hg
      have hker_le : LinearMap.ker pres.π ≤ LinearMap.ker g := by
        rw [← hpres.range_eq_ker]
        rintro _ ⟨y, rfl⟩
        exact LinearMap.congr_fun hg y
      let q := LinearMap.quotKerEquivOfSurjective pres.π pres.surjective
      refine ⟨((LinearMap.ker pres.π).liftQ g hker_le).comp q.symm.toLinearMap, ?_⟩
      ext z
      have hz : q ((LinearMap.ker pres.π).mkQ z) = pres.π z := rfl
      change ((LinearMap.ker pres.π).liftQ g hker_le) (q.symm (pres.π z)) = g z
      rw [← hz, q.symm_apply_apply]
      rfl
    · rintro ⟨h, rfl⟩
      ext z
      change h (pres.π (pres.p z)) = 0
      rw [(pres.exact _).mpr ⟨z, rfl⟩, map_zero]
  have hpi_inj : Function.Injective (pres.π.lcomp k X) :=
    LinearMap.lcomp_injective_of_surjective pres.π pres.surjective
  have hHomFin0 : FiniteDimensional k (pres.P₀ →ₗ[Λ] X) :=
    Module.Finite.of_injective
      ({ toFun := fun f ↦ f.restrictScalars k,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (pres.P₀ →ₗ[Λ] X) →ₗ[k] (pres.P₀ →ₗ[k] X))
      fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  have hHomFin1 : FiniteDimensional k (pres.P₁ →ₗ[Λ] X) :=
    Module.Finite.of_injective
      ({ toFun := fun f ↦ f.restrictScalars k,
         map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        (pres.P₁ →ₗ[Λ] X) →ₗ[k] (pres.P₁ →ₗ[k] X))
      fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  have hdim_UX : Module.finrank k (U ⟶ X) = Module.finrank k (LinearMap.ker pstar) := by
    rw [(ModuleCat.homLinearEquiv (S := k)).finrank_eq, hpstar_ker,
      LinearMap.finrank_range_of_inj hpi_inj]
  obtain ⟨eT⟩ := nonempty_iso_arTranslate k k U pres hpres
  have hdim_coker : Module.finrank k ((pres.P₁ →ₗ[Λ] X) ⧸ LinearMap.range pstar) =
      Module.finrank k (X ⟶ arTranslate k k U) := by
    have e1 := LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := X) (E := k) pres.p
    have e2 : (X →ₗ[Λ] MatlisDual k k (AuslanderReitenTranspose pres.p)) ≃ₗ[k]
        (X ⟶ arTranslate k k U) :=
      (LinearEquiv.homCongrRight k (S := X) eT.symm.toLinearEquiv).trans
        (ModuleCat.homLinearEquiv (S := k)).symm
    have hdual : Module.finrank k (Module.Dual k ((pres.P₁ →ₗ[Λ] X) ⧸ LinearMap.range pstar)) =
        Module.finrank k ((pres.P₁ →ₗ[Λ] X) ⧸ LinearMap.range pstar) :=
      Subspace.dual_finrank_eq
    rw [← hdual, e1.finrank_eq, e2.finrank_eq]
  have hrk0 := LinearMap.finrank_range_add_finrank_ker pstar
  have hrk1 := Submodule.finrank_quotient_add_finrank (LinearMap.range pstar)
  have hdim_P0 : Module.finrank k (pres.P₀ ⟶ X) = Module.finrank k (pres.P₀ →ₗ[Λ] X) :=
    (ModuleCat.homLinearEquiv (S := k)).finrank_eq
  have hdim_P1 : Module.finrank k (pres.P₁ ⟶ X) = Module.finrank k (pres.P₁ →ₗ[Λ] X) :=
    (ModuleCat.homLinearEquiv (S := k)).finrank_eq
  omega

/-- Weighted pairing formula for `pairDeltaVector Pfam M P` when `P` is projective. -/
theorem pairDeltaVector_weighted_pairing_eq [FiniteDimensional k Λ]
    {n : ℕ} (Pfam Sfam : Fin n → ModuleCat.{u} Λ)
    (πfam : ∀ i, (Pfam i : Type u) →ₗ[Λ] (Sfam i : Type u))
    (hPfin : ∀ i, FiniteDimensional k (Pfam i))
    (hPneq : ∀ i j, i ≠ j → ¬ Nonempty (Pfam i ≅ Pfam j))
    (hPexh : ∀ Q : ModuleCat.{u} Λ, FiniteDimensional k Q → Projective Q → Indecomposable Q →
      ∃ i, Nonempty (Q ≅ Pfam i))
    (hSsimp : ∀ i, IsSimpleModule Λ (Sfam i)) (hπcov : ∀ i, TauCeti.IsProjectiveCover (πfam i))
    (M P X : ModuleCat.{u} Λ) [FiniteDimensional k M] [FiniteDimensional k P]
    [FiniteDimensional k X] (hP : Projective P) :
    let : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
    let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
    let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
    ∑ i : Fin n,
        pairDeltaVector Pfam M P i * (endSimpleDim k Sfam i : ℤ) * (dimVector Sfam X i : ℤ) =
      (Module.finrank k (M ⟶ X) : ℤ) - (Module.finrank k (X ⟶ arTranslate k k M) : ℤ) -
        (Module.finrank k (P ⟶ X) : ℤ) := by
  dsimp only
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : Module.Finite Λ P := Module.Finite.of_restrictScalars_finite k Λ P
  let : IsNoetherian Λ X := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ X := isArtinian_of_tower k inferInstance
  have hM := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
    hPexh hSsimp hπcov M X
  have hPeq := hom_sub_hom_arTranslate_eq_sum_deltaVector k Pfam Sfam πfam hPfin hPneq
    hPexh hSsimp hπcov P X
  have hE : ∀ 𝔪 : Ideal k, 𝔪.IsMaximal → Nontrivial (k ⧸ 𝔪 →ₗ[k] k) := fun 𝔪 h𝔪 ↦ by
    have hbot : 𝔪 = ⊥ := (Ideal.eq_bot_or_top 𝔪).resolve_right h𝔪.ne_top
    rw [hbot]
    exact ⟨⟨(Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap, 0, fun h ↦
      by simpa using LinearMap.congr_fun h (Submodule.Quotient.mk 1)⟩⟩
  have hP0 : IsZero (arTranslate k k P) :=
    (isZero_arTranslate_iff (A := Λ) (E := k) hE P).mpr hP
  have hSubP : Subsingleton (X ⟶ arTranslate k k P) := ⟨fun a b ↦ hP0.eq_of_tgt a b⟩
  have hfinP0 : Module.finrank k (X ⟶ arTranslate k k P) = 0 := Module.finrank_zero_of_subsingleton
  change _ = (Module.finrank k (P ⟶ X) : ℤ) - ↑(Module.finrank k (X ⟶ arTranslate k k P)) at hPeq
  rw [hfinP0, Nat.cast_zero, sub_zero] at hPeq
  simp_rw [pairDeltaVector_apply, sub_mul, Finset.sum_sub_distrib]
  rw [hM, hPeq]

end HomCokernelDelta

end ModuleCat
