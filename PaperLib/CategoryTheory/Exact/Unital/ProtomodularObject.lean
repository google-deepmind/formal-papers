module

public import PaperLib.CategoryTheory.Exact.Unital.Basic
public import TauCeti.CategoryTheory.Category.Pointed.Limits

import Mathlib.Algebra.Category.Grp.Zero

/-!
# Protomodular and Weakly Protomodular Objects

This module introduces objectwise protomodularity (`PaperLib.CategoryTheory.IsProtomodularObj`)
and weak protomodularity (`PaperLib.CategoryTheory.IsWeaklyProtomodularObj`) in pointed categories,
establishes their global characterizations in terms of Bourn and pointed protomodularity as well as
Bourn's characterization of unital categories via protomodularity of the zero object, and
instantiates these concepts on `GrpCat` and `Pointed`:

1. **Protomodular and weakly protomodular objects**: An object `X : C` is protomodular if every
   point `P : PtCat X` is stably strong, and weakly protomodular if every point `P : PtCat X` is
   strong. Both properties are isomorphism-invariant
   (`PaperLib.CategoryTheory.IsProtomodularObj.of_iso`,
   `PaperLib.CategoryTheory.IsWeaklyProtomodularObj.of_iso`), every protomodular object is weakly
   protomodular (`PaperLib.CategoryTheory.IsProtomodularObj.isWeaklyProtomodularObj`), and every
   zero object is weakly protomodular (`PaperLib.CategoryTheory.isWeaklyProtomodularObj_of_isZero`,
   `PaperLib.CategoryTheory.isWeaklyProtomodularObj_zero`).
2. **Global and unital characterizations**: In a pointed category with kernels and pullbacks,
   pointed protomodularity holds if and only if every object is weakly protomodular
   (`PaperLib.CategoryTheory.isProtomodular_iff_forall_isWeaklyProtomodularObj`), and Bourn
   protomodularity holds if and only if every object is protomodular
   (`PaperLib.CategoryTheory.isBournProtomodular_iff_forall_isProtomodularObj`). In a pointed
   finitely complete category, `C` is unital if and only if its zero object `0 : C` is protomodular
   (`PaperLib.CategoryTheory.isUnitalCategory_iff_isProtomodularObj_zero`).
3. **Witnesses and separation**: Every group in `GrpCat.{u}` is protomodular and weakly
   protomodular, and `GrpCat.{u}` is unital (`PaperLib.CategoryTheory.GrpCat.isProtomodularObj`,
   `PaperLib.CategoryTheory.GrpCat.isWeaklyProtomodularObj`,
   `PaperLib.CategoryTheory.GrpCat.isUnitalCategory`). Conversely, in `Pointed.{u}`, the one-point
   zero object `Pointed.of (PUnit.unit : PUnit.{u + 1})` is weakly protomodular
   (`PaperLib.CategoryTheory.Pointed.isWeaklyProtomodularObj_basepoint`) yet fails to be
   protomodular (`PaperLib.CategoryTheory.Pointed.not_isProtomodularObj_basepoint`), and
   `Pointed.{u}` is not unital (`PaperLib.CategoryTheory.Pointed.not_isUnitalCategory`).

## Main definitions

- `PaperLib.CategoryTheory.IsProtomodularObj`,
  `PaperLib.CategoryTheory.isProtomodularObj_def`,
  `PaperLib.CategoryTheory.isProtomodularObj_iff`: protomodular objects.
- `PaperLib.CategoryTheory.IsWeaklyProtomodularObj`,
  `PaperLib.CategoryTheory.isWeaklyProtomodularObj_def`,
  `PaperLib.CategoryTheory.isWeaklyProtomodularObj_iff`: weakly protomodular objects.

## Main results

- `PaperLib.CategoryTheory.IsProtomodularObj.of_iso`,
  `PaperLib.CategoryTheory.IsWeaklyProtomodularObj.of_iso`,
  `PaperLib.CategoryTheory.IsProtomodularObj.isWeaklyProtomodularObj`,
  `PaperLib.CategoryTheory.isWeaklyProtomodularObj_of_isZero`,
  `PaperLib.CategoryTheory.isWeaklyProtomodularObj_zero`: isomorphism invariance, hierarchy, and
  zero-object weak protomodularity.
- `PaperLib.CategoryTheory.isProtomodular_iff_forall_isWeaklyProtomodularObj`,
  `PaperLib.CategoryTheory.isBournProtomodular_iff_forall_isProtomodularObj`,
  `PaperLib.CategoryTheory.isUnitalCategory_iff_isProtomodularObj_zero`: global protomodularity and
  unital characterizations.
- `PaperLib.CategoryTheory.GrpCat.isProtomodularObj`,
  `PaperLib.CategoryTheory.GrpCat.isWeaklyProtomodularObj`,
  `PaperLib.CategoryTheory.GrpCat.isUnitalCategory`: positive group-theoretic witnesses.
- `PaperLib.CategoryTheory.Pointed.isZero_punit`,
  `PaperLib.CategoryTheory.Pointed.hasZeroObject`,
  `PaperLib.CategoryTheory.Pointed.isWeaklyProtomodularObj_basepoint`,
  `PaperLib.CategoryTheory.Pointed.not_isProtomodularObj_basepoint`,
  `PaperLib.CategoryTheory.Pointed.not_isUnitalCategory`: pointed-set zero-object structure and
  separation witnesses (using `Pointed.hasLimitsOfSize` from
  `TauCeti.CategoryTheory.Category.Pointed.Limits`).

## References

* Dominique Bourn, *Normalization equivalence, kernel equivalence and affine categories*, Lecture
  Notes in Mathematics **1488**, Springer, 1991, doi:10.1007/bfb0084212.
* Dominique Bourn, *$3 \times 3$ Lemma and Protomodularity*, Journal of Algebra **236** (2001),
  778–795, doi:10.1006/jabr.2000.8526.
* Francis Borceux, *Handbook of Categorical Algebra*, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858.
* Francis Borceux and Dominique Bourn, *Mal'cev, Protomodular, Homological and Semi-Abelian
  Categories*, Mathematics and its Applications **566**, Springer, 2004,
  doi:10.1007/978-1-4020-1962-3.
* Xabier García-Martínez, Andrea Montoli, Diana Rodelo, Tim Van der Linden, *A comparison
  between weakly protomodular and protomodular objects in unital categories*, arXiv:2409.19076
  (2024) (source licensed under CC BY 4.0).
-/

public section

open _root_.CategoryTheory _root_.CategoryTheory.Category _root_.CategoryTheory.Limits
open ZeroObject

namespace PaperLib.CategoryTheory
universe v u

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc kernel.lift_ι kernel.lift_ι_assoc prod.lift_fst prod.lift_snd

private noncomputable def ptPullbackObjIso {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E X : C} (g : E ⟶ X) (P : PtCat X) :
    ((PtCat.pullback g).obj P).obj ≅ Limits.pullback P.p g :=
  eqToIso (PtCat.pullback_obj_obj g P)

private lemma ptPullbackObjIso_hom_snd {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E X : C} (g : E ⟶ X) (P : PtCat X) :
    (ptPullbackObjIso g P).hom ≫ pullback.snd P.p g = ((PtCat.pullback g).obj P).p :=
  eq_of_heq ((eqToHom_comp_heq (pullback.snd P.p g) (PtCat.pullback_obj_obj g P)).trans
    (heq_of_eq (PtCat.pullback_obj_p g P).symm))

private lemma ptPullbackObjIso_s_hom {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E X : C} (g : E ⟶ X) (P : PtCat X) :
    ((PtCat.pullback g).obj P).s ≫ (ptPullbackObjIso g P).hom =
      pullback.lift (g ≫ P.s) (𝟙 E) (by simp) :=
  eq_of_heq ((comp_eqToHom_heq ((PtCat.pullback g).obj P).s (PtCat.pullback_obj_obj g P)).trans
    (heq_of_eq (PtCat.pullback_obj_s g P).symm))

private lemma ptPullbackObjIso_inv_hom_assoc {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E X Z : C} (g : E ⟶ X) (P : PtCat X) (f : Limits.pullback P.p g ⟶ Z) :
    (ptPullbackObjIso g P).inv ≫ (ptPullbackObjIso g P).hom ≫ f = f := by
  rw [← assoc, Iso.inv_hom_id, id_comp]

private lemma ptPullbackObjIso_hom_inv_assoc {C : Type u} [Category.{v} C] [HasPullbacks C]
    {E X Z : C} (g : E ⟶ X) (P : PtCat X) (f : ((PtCat.pullback g).obj P).obj ⟶ Z) :
    (ptPullbackObjIso g P).hom ≫ (ptPullbackObjIso g P).inv ≫ f = f := by
  rw [← assoc, Iso.hom_inv_id, id_comp]

section ObjectwiseProtomodularity
variable {C : Type u} [Category.{v} C]

/-- An object `X : C` in a pointed category with kernels and pullbacks is protomodular if every
point `P : PtCat X` over `X` is a stably strong point. -/
@[expose] def IsProtomodularObj [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C] (X : C) :
    Prop :=
  ∀ P : PtCat X, IsStablyStrongPoint P

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsProtomodularObj`. -/
lemma isProtomodularObj_def [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C] (X : C) :
    IsProtomodularObj X = ∀ P : PtCat X, IsStablyStrongPoint P :=
  rfl

/-- Characterization of `PaperLib.CategoryTheory.IsProtomodularObj`. -/
@[grind =]
lemma isProtomodularObj_iff [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C] (X : C) :
    IsProtomodularObj X ↔ ∀ P : PtCat X, IsStablyStrongPoint P :=
  Iff.rfl

/-- Being a protomodular object is invariant under isomorphism. -/
lemma IsProtomodularObj.of_iso [HasZeroMorphisms C] [HasKernels C] [HasPullbacks C]
    {X Y : C} (e : X ≅ Y) (hX : IsProtomodularObj X) : IsProtomodularObj Y := by
  intro P
  let Q : PtCat X := (PtCat.pullback e.hom).obj P
  let R : PtCat Y := (PtCat.pullback e.inv).obj Q
  let eQ := ptPullbackObjIso e.hom P
  let eR := ptPullbackObjIso e.inv Q
  let liftP : P.obj ⟶ Limits.pullback P.p e.hom :=
    pullback.lift (𝟙 P.obj) (P.p ≫ e.inv) (by rw [id_comp, assoc, e.inv_hom_id, comp_id])
  let h0 : Limits.pullback Q.p e.inv ⟶ P.obj :=
    pullback.fst Q.p e.inv ≫ eQ.hom ≫ pullback.fst P.p e.hom
  let i0 : P.obj ⟶ Limits.pullback Q.p e.inv :=
    pullback.lift (liftP ≫ eQ.inv) P.p
      (by rw [assoc, ← ptPullbackObjIso_hom_snd e.hom P, Iso.inv_hom_id_assoc, pullback.lift_snd])
  have hh0i0 : h0 ≫ i0 = 𝟙 (Limits.pullback Q.p e.inv) := by
    refine pullback.hom_ext ?_ ?_
    · dsimp [h0, i0]
      rw [assoc, assoc, assoc, pullback.lift_fst, id_comp]
      simp only [← assoc]
      rw [Iso.comp_inv_eq]
      simp only [assoc]
      refine pullback.hom_ext ?_ ?_
      · dsimp [liftP]
        rw [assoc, assoc, assoc, pullback.lift_fst, comp_id, assoc]
      · dsimp [liftP, eQ]
        rw [assoc, assoc, assoc, pullback.lift_snd, ← assoc (pullback.fst P.p e.hom),
          pullback.condition, assoc (pullback.snd P.p e.hom), e.hom_inv_id, comp_id, assoc]
    · dsimp [h0, i0]
      rw [assoc, assoc, assoc, pullback.lift_snd, id_comp, pullback.condition,
        ← assoc eQ.hom, ptPullbackObjIso_hom_snd e.hom P, ← assoc, pullback.condition, assoc,
        e.inv_hom_id, comp_id]
  have hi0h0 : i0 ≫ h0 = 𝟙 P.obj := by
    calc i0 ≫ h0
      _ = (i0 ≫ pullback.fst Q.p e.inv) ≫ eQ.hom ≫ pullback.fst P.p e.hom := by
            dsimp [h0]; rw [assoc]
      _ = (liftP ≫ eQ.inv) ≫ eQ.hom ≫ pullback.fst P.p e.hom := by
            dsimp [i0]; rw [pullback.lift_fst]
      _ = liftP ≫ pullback.fst P.p e.hom := by
            rw [assoc, ← assoc eQ.inv, eQ.inv_hom_id, id_comp]
      _ = 𝟙 P.obj := pullback.lift_fst _ _ _
  let eObj : R.obj ≅ P.obj := eR ≪≫ ⟨h0, i0, hh0i0, hi0h0⟩
  have hHomP : eObj.hom ≫ P.p = R.p := by
    calc eObj.hom ≫ P.p
      _ = eR.hom ≫ pullback.fst Q.p e.inv ≫ eQ.hom ≫ pullback.fst P.p e.hom ≫ P.p := by
            dsimp [eObj, h0]; simp only [assoc]
      _ = eR.hom ≫ pullback.fst Q.p e.inv ≫ (eQ.hom ≫ pullback.snd P.p e.hom) ≫ e.hom := by
            rw [pullback.condition, assoc]
      _ = eR.hom ≫ (pullback.fst Q.p e.inv ≫ Q.p) ≫ e.hom := by
            rw [ptPullbackObjIso_hom_snd e.hom P]
            change eR.hom ≫ pullback.fst Q.p e.inv ≫ Q.p ≫ e.hom = _
            rw [← assoc (pullback.fst Q.p e.inv)]
      _ = eR.hom ≫ pullback.snd Q.p e.inv ≫ e.inv ≫ e.hom := by
            rw [pullback.condition, assoc]
      _ = R.p := by
            rw [e.inv_hom_id, comp_id, ptPullbackObjIso_hom_snd e.inv Q]
  have hHomS : R.s ≫ eObj.hom = P.s := by
    dsimp [eObj, h0]
    rw [← assoc, ptPullbackObjIso_s_hom e.inv Q, pullback.lift_fst_assoc, assoc,
      ← assoc Q.s eQ.hom, ptPullbackObjIso_s_hom e.hom P, pullback.lift_fst, ← assoc e.inv,
      e.inv_hom_id, id_comp]
  exact ((hX Q).pullback e.inv).of_iso (PtCat.isoMk eObj hHomP hHomS)

/-- An object `X : C` in a pointed category with kernels is weakly protomodular if every point
`P : PtCat X` over `X` is a strong point. -/
@[expose] def IsWeaklyProtomodularObj [HasZeroMorphisms C] [HasKernels C] (X : C) : Prop :=
  ∀ P : PtCat X, IsStrongPoint P

/-- Definitional unfolding of `PaperLib.CategoryTheory.IsWeaklyProtomodularObj`. -/
lemma isWeaklyProtomodularObj_def [HasZeroMorphisms C] [HasKernels C] (X : C) :
    IsWeaklyProtomodularObj X = ∀ P : PtCat X, IsStrongPoint P :=
  rfl

/-- Characterization of `PaperLib.CategoryTheory.IsWeaklyProtomodularObj`. -/
@[grind =]
lemma isWeaklyProtomodularObj_iff [HasZeroMorphisms C] [HasKernels C] (X : C) :
    IsWeaklyProtomodularObj X ↔ ∀ P : PtCat X, IsStrongPoint P :=
  Iff.rfl

/-- Being a weakly protomodular object is invariant under isomorphism. -/
lemma IsWeaklyProtomodularObj.of_iso [HasZeroMorphisms C] [HasKernels C]
    {X Y : C} (e : X ≅ Y) (hX : IsWeaklyProtomodularObj X) : IsWeaklyProtomodularObj Y := by
  intro P
  let Q : PtCat X := ⟨P.obj, P.p ≫ e.inv, e.hom ≫ P.s,
    by rw [assoc, ← assoc P.s, P.sec, id_comp, e.hom_inv_id]⟩
  let eKer : kernel Q.p ≅ kernel P.p :=
    { hom := kernel.lift P.p (kernel.ι Q.p) (by
        have hqp : (kernel.ι Q.p ≫ P.p) ≫ e.inv = 0 := by rw [assoc]; exact kernel.condition Q.p
        rw [← comp_id (kernel.ι Q.p ≫ P.p), ← e.inv_hom_id, ← assoc, hqp, zero_comp])
      inv := kernel.lift Q.p (kernel.ι P.p)
        (by dsimp [Q]; rw [← assoc, kernel.condition, zero_comp])
      hom_inv_id := equalizer.hom_ext (by simp)
      inv_hom_id := equalizer.hom_ext (by simp) }
  have hRes := (hX Q).of_iso_source eKer.symm e.symm
  have hKer : eKer.symm.hom ≫ kernel.ι Q.p = kernel.ι P.p := by
    dsimp [eKer]; exact kernel.lift_ι _ _ _
  have hSec : e.symm.hom ≫ Q.s = P.s := by
    dsimp [Q]; rw [← assoc, e.inv_hom_id, id_comp]
  rw [hKer, hSec] at hRes
  exact hRes

/-- Every protomodular object is weakly protomodular. -/
lemma IsProtomodularObj.isWeaklyProtomodularObj [HasZeroMorphisms C] [HasKernels C]
    [HasPullbacks C] {X : C} (hX : IsProtomodularObj X) : IsWeaklyProtomodularObj X :=
  fun P ↦ (hX P).isStrongPoint

/-- Every zero object is weakly protomodular. -/
lemma isWeaklyProtomodularObj_of_isZero [HasZeroMorphisms C] [HasKernels C]
    {X : C} (hX : IsZero X) : IsWeaklyProtomodularObj X :=
  fun P ↦ IsStrongPoint.of_isZero hX P

/-- The distinguished zero object `0 : C` is weakly protomodular. -/
lemma isWeaklyProtomodularObj_zero [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] :
    IsWeaklyProtomodularObj (0 : C) :=
  isWeaklyProtomodularObj_of_isZero (isZero_zero C)

end ObjectwiseProtomodularity

section GlobalAndUnitalCharacterizations
variable {C : Type u} [Category.{v} C]

/-- A pointed category with kernels and pullbacks is pointed-protomodular if and only if every
object is weakly protomodular. -/
theorem isProtomodular_iff_forall_isWeaklyProtomodularObj
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasPullbacks C] :
    IsProtomodular C ↔ ∀ X : C, IsWeaklyProtomodularObj X := by
  refine ⟨fun hC X P M m hm ⟨u, hu⟩ ⟨v, hv⟩ ↦
    @SplitShortExact.isIso_of_mono_of_fac_of_isProtomodular _ _ _ hC P.toSplitShortExact
      M m hm u v hu hv, fun hW ↦ ?_⟩
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦ ?_
  have hMonoK₂ : Mono S₂.k := S₂.mono_k
  let Pker : PtCat S₁.A :=
    ⟨pullback φ.τA φ.τA, pullback.fst φ.τA φ.τA,
      pullback.lift (𝟙 S₁.A) (𝟙 S₁.A) rfl, pullback.lift_fst _ _ _⟩
  have hk0 : IsLimit (KernelFork.ofι (0 : (0 : C) ⟶ Pker.obj)
      (zero_comp : (0 : (0 : C) ⟶ Pker.obj) ≫ Pker.p = 0)) := by
    refine KernelFork.IsLimit.ofι _ _ (fun _ _ ↦ 0) (fun {W} g hg ↦ ?_)
      (fun _ _ m _ ↦ (isZero_zero C).eq_of_tgt m 0)
    have hfst : g ≫ pullback.fst φ.τA φ.τA = 0 := hg
    let y : W ⟶ S₁.A := g ≫ pullback.snd φ.τA φ.τA
    have hyA : y ≫ φ.τA = 0 := by
      dsimp [y]
      rw [assoc, ← pullback.condition, ← assoc, hfst, zero_comp]
    have hyf : y ≫ S₁.f = 0 := by
      rw [← cancel_mono φ.τB, assoc, ← φ.comm_f, ← assoc, hyA, zero_comp, zero_comp]
    let x : W ⟶ S₁.K := S₁.lift y hyf
    have hxK : x ≫ φ.τK = 0 := by
      rw [← cancel_mono S₂.k, assoc, φ.comm_k, ← assoc, S₁.lift_k, hyA, zero_comp]
    have hx : x = 0 := by
      rw [← cancel_mono φ.τK, hxK, zero_comp]
    have hsnd : g ≫ pullback.snd φ.τA φ.τA = 0 := by
      change y = 0
      rw [← S₁.lift_k y hyf]
      change x ≫ S₁.k = 0
      rw [hx, zero_comp]
    rw [zero_comp]
    exact (pullback.hom_ext (f := φ.τA) (g := φ.τA)
      (hfst.trans zero_comp.symm) (hsnd.trans zero_comp.symm)).symm
  have hJSEker : IsJointlyStronglyEpi (0 : (0 : C) ⟶ Pker.obj) Pker.s :=
    (isStrongPoint_iff_of_isKernel Pker hk0).mp (hW S₁.A Pker)
  rw [isJointlyStronglyEpi_iff] at hJSEker
  have hSplitS : IsSplitMono Pker.s := ⟨⟨{ retraction := Pker.p, id := Pker.sec }⟩⟩
  have hMonoS : Mono Pker.s := (RegularMono.ofIsSplitMono Pker.s).mono
  have hIsoS : IsIso Pker.s := @hJSEker _ Pker.s hMonoS ⟨0, zero_comp⟩ ⟨𝟙 S₁.A, id_comp Pker.s⟩
  have hFstSnd : pullback.fst φ.τA φ.τA = pullback.snd φ.τA φ.τA :=
    (cancel_epi Pker.s).mp (by
      dsimp [Pker]
      rw [pullback.lift_fst, pullback.lift_snd])
  have hMonoA : Mono φ.τA := (IsKernelPair.of_hasPullback φ.τA).mono_of_eq_fst_snd hFstSnd
  let P₂ : PtCat S₂.B := ⟨S₂.A, S₂.f, S₂.s, S₂.sec⟩
  have hJSE₂ : IsJointlyStronglyEpi S₂.k S₂.s :=
    (isStrongPoint_iff_of_isKernel P₂ S₂.isKernel).mp (hW S₂.B P₂)
  rw [isJointlyStronglyEpi_iff] at hJSE₂
  exact @hJSE₂ _ φ.τA hMonoA
    ⟨inv φ.τK ≫ S₁.k, by rw [assoc, ← φ.comm_k, IsIso.inv_hom_id_assoc]⟩
    ⟨inv φ.τB ≫ S₁.s, by rw [assoc, ← φ.comm_s, IsIso.inv_hom_id_assoc]⟩

/-- A pointed category with kernels and pullbacks is Bourn-protomodular if and only if every
object is protomodular. -/
theorem isBournProtomodular_iff_forall_isProtomodularObj
    [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasPullbacks C] :
    IsBournProtomodular C ↔ ∀ X : C, IsProtomodularObj X := by
  refine ⟨fun hC X P E g ↦ ?_, fun hPO ↦ isBournProtomodular_iff_isProtomodular.mpr
    (isProtomodular_iff_forall_isWeaklyProtomodularObj.mpr
      fun X ↦ (hPO X).isWeaklyProtomodularObj)⟩
  have hW : ∀ Y : C, IsWeaklyProtomodularObj Y :=
    isProtomodular_iff_forall_isWeaklyProtomodularObj.mp
      (isBournProtomodular_iff_isProtomodular.mp hC)
  exact hW E ((PtCat.pullback g).obj P)

private noncomputable def pullbackZeroIsoProd [HasZeroObject C] [HasPullbacks C]
    [HasBinaryProducts C] {Y X : C} (p : Y ⟶ (0 : C)) (g : X ⟶ (0 : C)) :
    Limits.pullback p g ≅ X ⨯ Y where
  hom := prod.lift (pullback.snd p g) (pullback.fst p g)
  inv := pullback.lift prod.snd prod.fst ((isZero_zero C).eq_of_tgt _ _)
  hom_inv_id := pullback.hom_ext
    (by rw [assoc, pullback.lift_fst, prod.lift_snd, id_comp])
    (by rw [assoc, pullback.lift_snd, prod.lift_fst, id_comp])
  inv_hom_id := prod.hom_ext
    (by rw [assoc, prod.lift_fst, pullback.lift_snd, id_comp])
    (by rw [assoc, prod.lift_snd, pullback.lift_fst, id_comp])

private noncomputable def isKernelPullbackIsZero [HasZeroMorphisms C] [HasPullbacks C]
    {Z : C} (hZ : IsZero Z) {X : C} (g : X ⟶ Z) (P : PtCat Z) :
    let eQ := ptPullbackObjIso g P
    let k₀ : P.obj ⟶ ((PtCat.pullback g).obj P).obj :=
      pullback.lift (f := P.p) (g := g) (𝟙 P.obj) (0 : P.obj ⟶ X) (hZ.eq_of_tgt _ _) ≫ eQ.inv
    have hk₀_w : k₀ ≫ ((PtCat.pullback g).obj P).p = 0 := by
      dsimp [k₀, eQ]
      rw [assoc, ← ptPullbackObjIso_hom_snd g P, ptPullbackObjIso_inv_hom_assoc g P,
        pullback.lift_snd]
    IsLimit (KernelFork.ofι k₀ hk₀_w) := by
  intro eQ k₀ hk₀_w
  let lift₀ : P.obj ⟶ Limits.pullback P.p g :=
    pullback.lift (f := P.p) (g := g) (𝟙 P.obj) (0 : P.obj ⟶ X) (hZ.eq_of_tgt _ _)
  refine KernelFork.IsLimit.ofι k₀ hk₀_w (fun {W} u _ ↦ u ≫ eQ.hom ≫ pullback.fst P.p g)
    (fun {W} u hu ↦ ?_) (fun {W} _ _ m hm ↦ ?_)
  · have hL : (u ≫ eQ.hom ≫ pullback.fst P.p g) ≫ lift₀ = u ≫ eQ.hom := by
      refine pullback.hom_ext ?_ ?_
      · simp only [assoc, lift₀, pullback.lift_fst, comp_id]
      · simp only [assoc, lift₀, pullback.lift_snd, comp_zero]
        rw [ptPullbackObjIso_hom_snd, hu]
    change (u ≫ eQ.hom ≫ pullback.fst P.p g) ≫ lift₀ ≫ eQ.inv = u
    rw [← assoc _ lift₀ eQ.inv, hL, assoc, eQ.hom_inv_id, comp_id]
  · have hm1 := (hm =≫ eQ.hom) =≫ pullback.fst P.p g
    dsimp [k₀, eQ] at hm1
    simp only [assoc, ptPullbackObjIso_inv_hom_assoc g P, pullback.lift_fst, comp_id] at hm1
    exact hm1

/-- A pointed finitely complete category is unital if and only if its zero object is
protomodular. -/
theorem isUnitalCategory_iff_isProtomodularObj_zero
    [HasZeroMorphisms C] [HasZeroObject C] [HasFiniteLimits C] :
    IsUnitalCategory C ↔ IsProtomodularObj (0 : C) := by
  constructor
  · intro hU P X g
    let Y : C := P.obj
    let Q : PtCat X := (PtCat.pullback g).obj P
    let eQ := ptPullbackObjIso g P
    let e : Q.obj ≅ X ⨯ Y := eQ ≪≫ pullbackZeroIsoProd P.p g
    let k₀ : Y ⟶ Q.obj :=
      pullback.lift (f := P.p) (g := g) (𝟙 Y) (0 : Y ⟶ X) ((isZero_zero C).eq_of_tgt _ _) ≫ eQ.inv
    have hk₀ := isKernelPullbackIsZero (isZero_zero C) g P
    have hkComp : k₀ ≫ e.hom = prod.lift (0 : Y ⟶ X) (𝟙 Y) := by
      dsimp [k₀, e, eQ, pullbackZeroIsoProd]
      rw [assoc, ptPullbackObjIso_inv_hom_assoc g P]
      refine prod.hom_ext ?_ ?_
      · rw [assoc, prod.lift_fst, pullback.lift_snd, prod.lift_fst]
      · rw [assoc, prod.lift_snd, pullback.lift_fst, prod.lift_snd]
    have hsComp : Q.s ≫ e.hom = prod.lift (𝟙 X) (0 : X ⟶ Y) := by
      have hPs : P.s = 0 := (isZero_zero C).eq_of_src P.s 0
      dsimp [e, eQ, pullbackZeroIsoProd]
      rw [← assoc, ptPullbackObjIso_s_hom]
      refine prod.hom_ext ?_ ?_
      · rw [assoc, prod.lift_fst, pullback.lift_snd, prod.lift_fst]
      · rw [assoc, prod.lift_snd, pullback.lift_fst, hPs, comp_zero, prod.lift_snd]
    have hJSE : IsJointlyStronglyEpi (k₀ ≫ e.hom) (Q.s ≫ e.hom) := by
      rw [hkComp, hsComp]
      exact (hU X Y).symm
    have hJSE' : IsJointlyStronglyEpi k₀ Q.s := by
      have hTgt := hJSE.of_iso_target e.symm
      change IsJointlyStronglyEpi ((k₀ ≫ e.hom) ≫ e.inv) ((Q.s ≫ e.hom) ≫ e.inv) at hTgt
      rwa [assoc, e.hom_inv_id, comp_id, assoc, e.hom_inv_id, comp_id] at hTgt
    exact (isStrongPoint_iff_of_isKernel Q hk₀).mpr hJSE'
  · intro h0 X Y
    let P : PtCat (0 : C) := ⟨Y, 0, 0, by simp⟩
    let Q : PtCat X := (PtCat.pullback (0 : X ⟶ (0 : C))).obj P
    have hQ : IsStrongPoint Q := h0 P (0 : X ⟶ (0 : C))
    let eQ := ptPullbackObjIso (0 : X ⟶ (0 : C)) P
    let e : Q.obj ≅ X ⨯ Y := eQ ≪≫ pullbackZeroIsoProd P.p (0 : X ⟶ (0 : C))
    let k₀ : Y ⟶ Q.obj :=
      pullback.lift (f := P.p) (g := (0 : X ⟶ (0 : C))) (𝟙 Y) (0 : Y ⟶ X)
        ((isZero_zero C).eq_of_tgt _ _) ≫ eQ.inv
    have hk₀ := isKernelPullbackIsZero (isZero_zero C) (0 : X ⟶ (0 : C)) P
    have hkComp : k₀ ≫ e.hom = prod.lift (0 : Y ⟶ X) (𝟙 Y) := by
      dsimp [k₀, e, eQ, pullbackZeroIsoProd]
      rw [assoc, ptPullbackObjIso_inv_hom_assoc (0 : X ⟶ (0 : C)) P]
      refine prod.hom_ext ?_ ?_
      · rw [assoc, prod.lift_fst, pullback.lift_snd, prod.lift_fst]
      · rw [assoc, prod.lift_snd, pullback.lift_fst, prod.lift_snd]
    have hsComp : Q.s ≫ e.hom = prod.lift (𝟙 X) (0 : X ⟶ Y) := by
      dsimp [e, eQ, pullbackZeroIsoProd]
      rw [← assoc, ptPullbackObjIso_s_hom]
      refine prod.hom_ext ?_ ?_
      · rw [assoc, prod.lift_fst, pullback.lift_snd, prod.lift_fst]
      · rw [assoc, prod.lift_snd, pullback.lift_fst, prod.lift_snd]
        dsimp [P]
        rw [comp_zero]
    have hJSE := ((isStrongPoint_iff_of_isKernel Q hk₀).mp hQ).of_iso_target e
    rw [hkComp, hsComp] at hJSE
    exact hJSE.symm

end GlobalAndUnitalCharacterizations

section Witnesses

namespace GrpCat

/-- Every object in `GrpCat.{u}` is protomodular. -/
theorem isProtomodularObj (G : _root_.GrpCat.{u}) : IsProtomodularObj G :=
  isBournProtomodular_iff_forall_isProtomodularObj.mp _root_.GrpCat.isBournProtomodular G

/-- Every object in `GrpCat.{u}` is weakly protomodular. -/
theorem isWeaklyProtomodularObj (G : _root_.GrpCat.{u}) : IsWeaklyProtomodularObj G :=
  (isProtomodularObj G).isWeaklyProtomodularObj

/-- The category `GrpCat.{u}` of groups is unital. -/
theorem isUnitalCategory : IsUnitalCategory _root_.GrpCat.{u} :=
  isUnitalCategory_iff_isProtomodularObj_zero.mpr (isProtomodularObj (0 : _root_.GrpCat.{u}))

end GrpCat

namespace Pointed

open _root_.Pointed (Hom)

attribute [local instance] pointedHasZeroMorphisms

/-- The one-point object `Pointed.of (PUnit.unit : PUnit.{u + 1})` is a zero object in
`Pointed.{u}`. -/
lemma isZero_punit : IsZero (_root_.Pointed.of (PUnit.unit : PUnit.{u + 1})) where
  unique_to Y :=
    ⟨⟨⟨⟨fun _ ↦ Y.point, rfl⟩⟩, fun f ↦ Hom.ext (funext fun ⟨⟩ ↦ f.map_point)⟩⟩
  unique_from _ :=
    ⟨⟨⟨⟨fun _ ↦ PUnit.unit, rfl⟩⟩, fun _ ↦ Hom.ext (funext fun _ ↦ rfl)⟩⟩

/-- The category `Pointed.{u}` has a zero object given by
`Pointed.of (PUnit.unit : PUnit.{u + 1})`. -/
theorem hasZeroObject : HasZeroObject _root_.Pointed.{u} :=
  ⟨⟨_root_.Pointed.of (PUnit.unit : PUnit.{u + 1}), isZero_punit⟩⟩

section PointedWitnesses
attribute [local instance] hasZeroObject

/-- Positive witness: in `Pointed.{u}`, the zero object `Pointed.of (PUnit.unit : PUnit.{u + 1})`
is weakly protomodular. -/
theorem isWeaklyProtomodularObj_basepoint :
    IsWeaklyProtomodularObj (_root_.Pointed.of (PUnit.unit : PUnit.{u + 1})) :=
  isWeaklyProtomodularObj_of_isZero isZero_punit

/-- Negative witness: in `Pointed.{u}`, the zero object `Pointed.of (PUnit.unit : PUnit.{u + 1})`
is not protomodular. -/
theorem not_isProtomodularObj_basepoint :
    ¬ IsProtomodularObj (_root_.Pointed.of (PUnit.unit : PUnit.{u + 1})) := by
  intro h
  let P₀ : _root_.Pointed.{u} := _root_.Pointed.of (PUnit.unit : PUnit.{u + 1})
  let B : _root_.Pointed.{u} := _root_.Pointed.of (ULift.up false : ULift.{u} Bool)
  let P : PtCat P₀ := ⟨B, ⟨fun _ ↦ PUnit.unit, rfl⟩, ⟨fun _ ↦ ULift.up false, rfl⟩, rfl⟩
  let g : B ⟶ P₀ := ⟨fun _ ↦ PUnit.unit, rfl⟩
  let Q : PtCat B := (PtCat.pullback g).obj P
  have hQ : IsStrongPoint Q := h P g
  let eQ := ptPullbackObjIso g P
  let fst : Limits.pullback P.p g ⟶ B := pullback.fst P.p g
  let snd : Limits.pullback P.p g ⟶ B := pullback.snd P.p g
  let k : B ⟶ Q.obj :=
    pullback.lift (f := P.p) (g := g) (𝟙 B) (0 : B ⟶ B)
      (isZero_punit.eq_of_tgt _ _) ≫ eQ.inv
  have hk := isKernelPullbackIsZero isZero_punit g P
  have hJSE : IsJointlyStronglyEpi (k ≫ eQ.hom) (Q.s ≫ eQ.hom) :=
    ((isStrongPoint_iff_of_isKernel Q hk).mp hQ).of_iso_target eQ
  rw [isJointlyStronglyEpi_iff] at hJSE
  let M : _root_.Pointed.{u} :=
    ⟨{ x : (Limits.pullback P.p g).X //
        fst.toFun x = ULift.up false ∨ snd.toFun x = ULift.up false },
      ⟨(Limits.pullback P.p g).point, Or.inl fst.map_point⟩⟩
  let m : M ⟶ Limits.pullback P.p g := ⟨Subtype.val, rfl⟩
  have hMonoM : Mono m := ConcreteCategory.mono_of_injective m Subtype.val_injective
  have hkFac : ∃ u : B ⟶ M, u ≫ m = k ≫ eQ.hom := by
    have hkSnd : (k ≫ eQ.hom) ≫ snd = 0 := by
      simp only [k, eQ, snd, assoc, ptPullbackObjIso_inv_hom_assoc g P, pullback.lift_snd]
    refine ⟨⟨fun b ↦ ⟨(k ≫ eQ.hom).toFun b, Or.inr (by
      exact congr_fun (congr_arg Hom.toFun hkSnd) b)⟩,
      Subtype.ext (k ≫ eQ.hom).map_point⟩, Hom.ext rfl⟩
  have hsFac : ∃ v : B ⟶ M, v ≫ m = Q.s ≫ eQ.hom := by
    have hsFst : (Q.s ≫ eQ.hom) ≫ fst = g ≫ P.s := by
      rw [ptPullbackObjIso_s_hom]
      exact pullback.lift_fst _ _ _
    refine ⟨⟨fun b ↦ ⟨(Q.s ≫ eQ.hom).toFun b, Or.inl (by
      exact congr_fun (congr_arg Hom.toFun hsFst) b)⟩,
      Subtype.ext (Q.s ≫ eQ.hom).map_point⟩, Hom.ext rfl⟩
  have hIsoM : IsIso m := @hJSE _ m hMonoM hkFac hsFac
  have hbij : Function.Bijective m.toFun :=
    (isIso_iff_bijective ((forget _root_.Pointed.{u}).map m)).mp inferInstance
  let liftTrue : B ⟶ Limits.pullback P.p g :=
    pullback.lift (f := P.p) (g := g) (𝟙 B) (𝟙 B) rfl
  let x₀ : (Limits.pullback P.p g).X := liftTrue.toFun (ULift.up true)
  obtain ⟨⟨y, hy⟩, heq⟩ := hbij.2 x₀
  have hLiftFst : liftTrue ≫ fst = 𝟙 B := pullback.lift_fst _ _ _
  have hLiftSnd : liftTrue ≫ snd = 𝟙 B := pullback.lift_snd _ _ _
  have hfst : fst.toFun x₀ = ULift.up true :=
    congr_fun (congr_arg Hom.toFun hLiftFst) (ULift.up true)
  have hsnd : snd.toFun x₀ = ULift.up true :=
    congr_fun (congr_arg Hom.toFun hLiftSnd) (ULift.up true)
  have hy' : y = x₀ := heq
  rw [hy', hfst, hsnd] at hy
  rcases hy with h1 | h1 <;> exact Bool.noConfusion (congrArg ULift.down h1)

/-- Negative witness: the category `Pointed.{u}` of pointed sets is not unital. -/
theorem not_isUnitalCategory : ¬ IsUnitalCategory _root_.Pointed.{u} := by
  intro h
  have hFin : HasFiniteLimits _root_.Pointed.{u} := hasFiniteLimits_of_hasTerminal_and_pullbacks
  have h0 : IsProtomodularObj (0 : _root_.Pointed.{u}) :=
    (isUnitalCategory_iff_isProtomodularObj_zero).mp h
  have e : (0 : _root_.Pointed.{u}) ≅ _root_.Pointed.of (PUnit.unit : PUnit.{u + 1}) :=
    (isZero_zero _root_.Pointed.{u}).iso isZero_punit
  exact not_isProtomodularObj_basepoint (h0.of_iso e)

end PointedWitnesses

end Pointed

end Witnesses

end PaperLib.CategoryTheory
