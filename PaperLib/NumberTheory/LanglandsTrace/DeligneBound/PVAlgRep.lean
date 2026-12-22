module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.AlgebraicGroupLie
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PVHopfGroup
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.PicardVessiot

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Picard–Vessiot Algebraic Representations and Galois Semisimplicity

This file connects the Picard–Vessiot affine algebraic group (`PVHopfGroup`) to the representation
theory of algebraic groups (`AlgebraicGroupLie`) and establishes the direct Galois correspondence
between differential submodules and `PVGal D A`-invariant subspaces of `pvSolSpace D A dM`.

## Main results

1. `Dwork.AlgGroupRep.restrictSubmodule`, `Dwork.AlgGroupRep.restrictSubmodule_actLin`:
   restriction of an algebraic representation to an invariant subspace.
2. `Dwork.pvMatrixSolCol`, `Dwork.pvMatrixSolBasis`, `Dwork.pvMatrixAlgRep`,
   `Dwork.pvMatrixAlgRep_actLin`, `Dwork.pvMatrixAlgRep_faithful_lie`: the fundamental algebraic
   representation of the Picard–Vessiot group on `pvSolSpace D A (DiffMod.ofMatrix D A)`.
3. `Dwork.pvGalSolHom`, `Dwork.pvDiffSubspace`, `Dwork.pvDiffSubspace_inv`,
   `Dwork.isDiffSemisimple_iff_galoisRepSemisimple`: equivalence between differential
   semisimplicity and `PVGal D A`-representation semisimplicity.
-/

public section

open scoped TensorProduct

namespace Dwork

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

private lemma exists_linMap_one_eq_one {A : Type*} [Ring A] [Nontrivial A] [Algebra K A] :
    ∃ φ : A →ₗ[K] K, φ 1 = 1 := by
  classical
  let b := Module.Basis.ofVectorSpace K A
  have hne : b.repr (1 : A) ≠ 0 := fun h0 =>
    one_ne_zero (b.repr.injective (h0.trans (map_zero b.repr).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  exact ⟨(b.repr 1 i)⁻¹ • b.coord i, by simp [inv_mul_cancel₀ hi]⟩

private lemma tensor_eq_zero_of_forall_coord_zero {H V : Type*} [CommRing H] [Algebra K H]
    [AddCommGroup V] [Module K V] (t : V ⊗[K] H)
    (ht : ∀ β : V →ₗ[K] K, TensorProduct.lid K H (LinearMap.rTensor H β t) = 0) :
    t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace K V
  let bH := b.baseChange H
  apply (TensorProduct.comm K V H).injective
  rw [map_zero]
  apply bH.repr.injective
  rw [map_zero]
  ext i
  have hrep : ∀ z : V ⊗[K] H,
      bH.repr (TensorProduct.comm K V H z) i =
        TensorProduct.lid K H (LinearMap.rTensor H (b.coord i) z) := fun z => by
    induction z using TensorProduct.inductionOn with
    | tmul v h =>
      have hv0 : v = ∑ j ∈ (b.repr v).support, b.repr v j • b j := by
        conv_lhs => rw [← b.linearCombination_repr v]
        rfl
      have hv : h ⊗ₜ[K] v = ∑ j ∈ (b.repr v).support, (b.repr v j • h) • bH j := by
        conv_lhs => rw [hv0, TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Module.Basis.baseChange_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      change bH.repr (h ⊗ₜ[K] v) i = _
      rw [hv, map_sum]
      change (FunLike.evalAddMonoidHom _ i)
          (∑ j ∈ (b.repr v).support, bH.repr ((b.repr v j • h) • bH j)) = _
      rw [map_sum]
      change ∑ j ∈ (b.repr v).support, bH.repr ((b.repr v j • h) • bH j) i = _
      have hterm : ∀ j, bH.repr ((b.repr v j • h) • bH j) i =
          if j = i then b.repr v j • h else 0 := fun j => by
        rw [map_smul, bH.repr_self, smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, Ne.symm hji]
      simp_rw [hterm]
      by_cases hi : i ∈ (b.repr v).support
      · rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (fun h => absurd hi h)]
        simp
      · rw [Finset.sum_eq_zero (fun j hj => by simp [ne_of_mem_of_not_mem hj hi])]
        have h0i : b.repr v i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [h0i]
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
  rw [hrep t, ht (b.coord i), zero_apply]

private noncomputable def restrictSubmoduleProj {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) : V →ₗ[K] W :=
  W.projectionOnto (Submodule.exists_isCompl W).choose (Submodule.exists_isCompl W).choose_spec

private lemma restrictSubmoduleProj_apply_left {V : Type*} [AddCommGroup V] [Module K V]
    (W : Submodule K V) (w : W) : restrictSubmoduleProj W w.val = w :=
  Submodule.projectionOnto_apply_left (Submodule.exists_isCompl W).choose_spec w

private lemma restrictSubmodule_coact_eq [IsAlgClosed K] {H V : Type*} [CommRing H]
    [Algebra K H] [Algebra.FiniteType K H] [IsReduced H] {hg : AffineGroupAlg K H}
    [AddCommGroup V] [Module K V]
    (rep : AlgGroupRep hg V) (W : Submodule K V) (hW : IsGroupInv rep.toGroupHom W) (w : W) :
    LinearMap.rTensor H W.subtype
        ((LinearMap.rTensor H (restrictSubmoduleProj W)).comp (rep.coact.comp W.subtype) w) =
      rep.coact w.val := by
  let π := restrictSubmoduleProj W
  let coactW : W →ₗ[K] W ⊗[K] H := (LinearMap.rTensor H π).comp (rep.coact.comp W.subtype)
  let u : V ⊗[K] H := rep.coact w.val - LinearMap.rTensor H W.subtype (coactW w)
  suffices hu : u = 0 from (sub_eq_zero.mp hu).symm
  apply tensor_eq_zero_of_forall_coord_zero u
  intro β
  let α : V →ₗ[K] K := β.comp (LinearMap.id - W.subtype.comp π)
  have hα_u : TensorProduct.lid K H (LinearMap.rTensor H β u) = rep.matCoeff α w.val := by
    have h1 : ∀ t : V ⊗[K] H,
        LinearMap.rTensor H β (t - LinearMap.rTensor H (W.subtype.comp π) t) =
          LinearMap.rTensor H α t := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul v h =>
        simp only [LinearMap.rTensor_tmul, map_sub, LinearMap.comp_apply, LinearMap.sub_apply,
          LinearMap.id_apply, TensorProduct.sub_tmul, α]
      | add x y hx hy =>
        rw [map_add, map_add, ← sub_add_sub_comm, map_add, hx, hy]
    have hu_eq : u =
        rep.coact w.val - LinearMap.rTensor H (W.subtype.comp π) (rep.coact w.val) := by
      simp only [u, coactW, LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply]; rfl
    rw [hu_eq, h1 (rep.coact w.val)]; rfl
  rw [hα_u]
  by_contra hne
  obtain ⟨χ, hχ⟩ := exists_algHom_ne_zero_of_isReduced (K := K) hne
  apply hχ
  let g : AffineGroupPt hg := ⟨χ⟩
  change g.toAlgHom (rep.matCoeff α w.val) = 0
  rw [rep.eval_matCoeff]
  have hmem : rep.actLin g w.val ∈ W := hW g w.val w.property
  change β (rep.actLin g w.val - (π (rep.actLin g w.val)).val) = 0
  rw [restrictSubmoduleProj_apply_left W ⟨rep.actLin g w.val, hmem⟩, sub_self, map_zero]

/-- Restrict an algebraic representation of `Spec H` (for reduced finite-type `H` over an
algebraically closed field `K`) to any `AffineGroupPt hg`-invariant subspace `W`. -/
noncomputable def AlgGroupRep.restrictSubmodule [IsAlgClosed K] {H V : Type*} [CommRing H]
    [Algebra K H] [Algebra.FiniteType K H] [IsReduced H] {hg : AffineGroupAlg K H}
    [AddCommGroup V] [Module K V]
    (rep : AlgGroupRep hg V) (W : Submodule K V) (hW : IsGroupInv rep.toGroupHom W) :
    AlgGroupRep hg W where
  coact := (LinearMap.rTensor H (restrictSubmoduleProj W)).comp (rep.coact.comp W.subtype)
  counit_coact w := by
    apply Subtype.ext
    have h1 : ∀ t : W ⊗[K] H,
        (TensorProduct.rid K W (LinearMap.lTensor W hg.counit.toLinearMap t)).val =
          TensorProduct.rid K V
            (LinearMap.lTensor V hg.counit.toLinearMap (LinearMap.rTensor H W.subtype t)) :=
      fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul x h => rfl
        | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
    rw [h1, restrictSubmodule_coact_eq rep W hW w, rep.counit_coact]
  coassoc_coact w := by
    let π := restrictSubmoduleProj W
    let coactW : W →ₗ[K] W ⊗[K] H := (LinearMap.rTensor H π).comp (rep.coact.comp W.subtype)
    have hπ_comp : π.comp W.subtype = LinearMap.id :=
      LinearMap.ext (restrictSubmoduleProj_apply_left W)
    have hL : ∀ t : W ⊗[K] H,
        LinearMap.rTensor (H ⊗[K] H) W.subtype (LinearMap.lTensor W hg.comul.toLinearMap t) =
          LinearMap.lTensor V hg.comul.toLinearMap (LinearMap.rTensor H W.subtype t) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul x h => rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    have hR : ∀ t : W ⊗[K] H,
        LinearMap.rTensor (H ⊗[K] H) W.subtype
            (TensorProduct.assoc K W H H (LinearMap.rTensor H coactW t)) =
          TensorProduct.assoc K V H H
            (LinearMap.rTensor H rep.coact (LinearMap.rTensor H W.subtype t)) := fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul x h =>
        have hu : ∀ z : W ⊗[K] H,
            LinearMap.rTensor (H ⊗[K] H) W.subtype (TensorProduct.assoc K W H H (z ⊗ₜ[K] h)) =
              TensorProduct.assoc K V H H (LinearMap.rTensor H W.subtype z ⊗ₜ[K] h) := fun z => by
          induction z using TensorProduct.inductionOn with
          | tmul y h' => rfl
          | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
        rw [LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hu (coactW x),
          restrictSubmodule_coact_eq rep W hW x]; rfl
      | add a b ha hb => simp only [map_add, ha, hb]
    have heq := (hL (coactW w)).trans
      (by rw [restrictSubmodule_coact_eq rep W hW w, rep.coassoc_coact w.val,
        ← restrictSubmodule_coact_eq rep W hW w, ← hR (coactW w)])
    have hleft : ∀ t : W ⊗[K] (H ⊗[K] H),
        LinearMap.rTensor (H ⊗[K] H) π (LinearMap.rTensor (H ⊗[K] H) W.subtype t) = t := fun t => by
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hπ_comp, LinearMap.rTensor_id,
        LinearMap.id_apply]
    have hret := congrArg (LinearMap.rTensor (H ⊗[K] H) π) heq
    rw [hleft, hleft] at hret
    exact hret

@[simp]
lemma AlgGroupRep.restrictSubmodule_actLin [IsAlgClosed K] {H V : Type*} [CommRing H]
    [Algebra K H] [Algebra.FiniteType K H] [IsReduced H] {hg : AffineGroupAlg K H}
    [AddCommGroup V] [Module K V]
    (rep : AlgGroupRep hg V) (W : Submodule K V) (hW : IsGroupInv rep.toGroupHom W)
    (g : AffineGroupPt hg) (w : W) :
    ((rep.restrictSubmodule W hW).actLin g w).val = rep.actLin g w.val := by
  have h1 : ∀ t : W ⊗[K] H,
      (TensorProduct.rid K W (LinearMap.lTensor W g.toAlgHom.toLinearMap t)).val =
        TensorProduct.rid K V
          (LinearMap.lTensor V g.toAlgHom.toLinearMap (LinearMap.rTensor H W.subtype t)) :=
    fun t => by
      induction t using TensorProduct.inductionOn with
      | tmul x h => rfl
      | add a b ha hb => simp only [map_add, Submodule.coe_add, ha, hb]
  change (TensorProduct.rid K W
      (LinearMap.lTensor W g.toAlgHom.toLinearMap ((rep.restrictSubmodule W hW).coact w))).val = _
  rw [h1]
  have hco : LinearMap.rTensor H W.subtype ((rep.restrictSubmodule W hW).coact w) =
      rep.coact w.val := restrictSubmodule_coact_eq rep W hW w
  rw [hco]; rfl

/-- Canonical `K`-basis vectors of `pvSolSpace D A (DiffMod.ofMatrix D A)` given by the columns of
`pvFundMat D A`. -/
noncomputable def pvMatrixSolCol [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) (j : Fin n) :
    pvSolSpace D A (DiffMod.ofMatrix D A) :=
  ⟨∑ i : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
      (Pi.single i (1 : L) : Fin n → L), by
    rw [mem_pvSolSpace, map_sum]
    have hterm : ∀ i : Fin n,
        pvExtNabla D A (DiffMod.ofMatrix D A)
          (algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
            (Pi.single i (1 : L) : Fin n → L)) =
        (∑ k : Fin n, (algebraMap L (PVFrac D A) (A i k) *
            algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A k j)) ⊗ₜ[L]
          (Pi.single i (1 : L) : Fin n → L)) +
        algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
          (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) := fun i => by
      rw [pvExtNabla_tmul, pvFracDeriv_algebraMap_ring, pvFundMat_deriv]
      congr 1
      · rw [map_sum, TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ← IsScalarTower.algebraMap_apply L (PVRing D A) (PVFrac D A)]
      · congr 1
        ext r
        rw [DiffMod.ofMatrix_nabla]
        simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        have hD : D (if r = i then (1 : L) else 0) = 0 := by
          split_ifs
          · exact D.map_one_eq_zero
          · exact map_zero D
        rw [hD, zero_sub]
        congr 1
        rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki])
          (fun h => absurd (Finset.mem_univ i) h),
          Finset.sum_eq_single r (fun k _ hkr => by simp [Ne.symm hkr])
            (fun h => absurd (Finset.mem_univ r) h)]
        simp
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib]
    have h2 : ∑ i : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
        (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) =
        -(∑ i : Fin n, ∑ k : Fin n,
          (algebraMap L (PVFrac D A) (A i k) *
            algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A k j)) ⊗ₜ[L]
            (Pi.single i (1 : L) : Fin n → L)) := by
      have h2a : ∀ i : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
          (-(∑ r : Fin n, A r i • (Pi.single r (1 : L) : Fin n → L))) =
          ∑ r : Fin n, -((algebraMap L (PVFrac D A) (A r i) *
            algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j)) ⊗ₜ[L]
            (Pi.single r (1 : L) : Fin n → L)) := fun i => by
        rw [TensorProduct.tmul_neg, TensorProduct.tmul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => congrArg Neg.neg ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def]
      rw [Finset.sum_congr rfl fun i _ => h2a i, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.sum_neg_distrib]
    rw [h2, add_neg_cancel]⟩

private noncomputable def pvCoordMap {E : Type*} [Field E] [Algebra L E] (n : ℕ) :
    E ⊗[L] (Fin n → L) →ₗ[E] (Fin n → E) :=
  TensorProduct.AlgebraTensorModule.lift
    (LinearMap.mk₂' E L (fun (f : E) (v : Fin n → L) => fun i : Fin n => f * algebraMap L E (v i))
      (fun _ _ _ => by ext i; simp [add_mul])
      (fun _ _ _ => by ext i; simp [smul_eq_mul, mul_assoc])
      (fun _ _ _ => by ext i; simp [mul_add])
      (fun _ _ _ => by ext i; simp [Algebra.smul_def, mul_left_comm]))

private lemma pvCoordMap_tmul {E : Type*} [Field E] [Algebra L E] {n : ℕ}
    (f : E) (v : Fin n → L) (i : Fin n) :
    pvCoordMap (L := L) n (f ⊗ₜ[L] v) i = f * algebraMap L E (v i) := rfl

private lemma pvCoordMap_injective {E : Type*} [Field E] [Algebra L E] (n : ℕ) :
    Function.Injective (pvCoordMap (L := L) (E := E) n) := by
  intro x y hxy
  have hdecomp : ∀ z : E ⊗[L] (Fin n → L),
      z = ∑ i : Fin n, pvCoordMap (L := L) n z i ⊗ₜ[L] (Pi.single i (1 : L) : Fin n → L) :=
    fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul f u =>
        conv_lhs =>
          rw [show u = ∑ i : Fin n, u i • (Pi.single i (1 : L) : Fin n → L) by
            ext r; simp [Finset.sum_apply, Pi.single_apply]]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_comm, pvCoordMap_tmul]
      | add a b ha hb =>
        conv_lhs => rw [ha, hb]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by
          rw [map_add, Pi.add_apply, TensorProduct.add_tmul]
  rw [hdecomp x, hdecomp y, hxy]

private lemma pvFundMat_mul_vec_eq_zero {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L) (c : Fin n → PVFrac D A)
    (hc : ∀ i : Fin n, ∑ k : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i k) *
      c k = 0) (j : Fin n) : c j = 0 := by
  let ι := algebraMap (PVRing D A) (PVFrac D A)
  have hmul : ∑ i : Fin n, ι (pvFundMatInv D A j i) *
      (∑ k : Fin n, ι (pvFundMat D A i k) * c k) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hc i, mul_zero]
  simp_rw [Finset.mul_sum, ← mul_assoc] at hmul
  rw [Finset.sum_comm] at hmul
  have hinner : ∀ k : Fin n,
      ∑ i : Fin n, ι (pvFundMatInv D A j i) * ι (pvFundMat D A i k) * c k =
        ((1 : Matrix (Fin n) (Fin n) (PVFrac D A)) j k) * c k := fun k => by
    rw [← Finset.sum_mul]
    congr 1
    have h := congrFun (congrFun (pvFundMatInv_mul D A) j) k
    rw [Matrix.mul_apply] at h
    have h' := congrArg ι h
    rw [map_sum] at h'
    simp_rw [map_mul] at h'
    rw [h']
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [Matrix.one_apply_ne hjk]
  simp_rw [hinner] at hmul
  rwa [Finset.sum_eq_single j (fun k _ hkj => by simp [Matrix.one_apply_ne (Ne.symm hkj)])
    (fun h => absurd (Finset.mem_univ j) h), Matrix.one_apply_eq, one_mul] at hmul

/-- The `K`-basis of `pvSolSpace D A (DiffMod.ofMatrix D A)` formed by `pvMatrixSolCol`. -/
noncomputable def pvMatrixSolBasis [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    Module.Basis (Fin n) K (pvSolSpace D A (DiffMod.ofMatrix D A)) := by
  let E := PVFrac D A
  let ι := algebraMap (PVRing D A) E
  let sol := pvMatrixSolCol D A
  let coordE := pvCoordMap (L := L) (E := E) n
  have hcoord_sol : ∀ j i : Fin n, coordE (sol j).val i = ι (pvFundMat D A i j) := fun j i => by
    change coordE (∑ r : Fin n, ι (pvFundMat D A r j) ⊗ₜ[L]
        (Pi.single r (1 : L) : Fin n → L)) i = _
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ r : Fin n,
        coordE (ι (pvFundMat D A r j) ⊗ₜ[L] (Pi.single r (1 : L) : Fin n → L)) i =
          ι (pvFundMat D A r j) * algebraMap L E ((Pi.single r (1 : L) : Fin n → L) i) :=
      fun r => pvCoordMap_tmul _ _ _
    simp_rw [hterm]
    rw [Finset.sum_eq_single i
      (fun r _ hri => by rw [Pi.single_eq_of_ne (Ne.symm hri), map_zero, mul_zero])
      (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, map_one, mul_one]
  have hli : LinearIndependent K sol := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h0 : ∀ i : Fin n, ∑ k : Fin n, ι (pvFundMat D A i k) * algebraMap K E (c k) = 0 :=
      fun i => by
        have h1 := congrArg (fun x : pvSolSpace D A (DiffMod.ofMatrix D A) => coordE x.val i) hc
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, map_sum,
          map_zero, Finset.sum_apply, Pi.zero_apply] at h1
        have hsm : ∀ k : Fin n, coordE (c k • (sol k).val) i =
            ι (pvFundMat D A i k) * algebraMap K E (c k) := fun k => by
          have : c k • (sol k).val = (algebraMap K E (c k)) • (sol k).val :=
            (algebraMap_smul E (c k) (sol k).val).symm
          rw [this, map_smul, Pi.smul_apply, smul_eq_mul, hcoord_sol, mul_comm]
        simpa [hsm] using h1
    exact RingHom.injective (algebraMap K E)
      ((pvFundMat_mul_vec_eq_zero D A (fun k => algebraMap K E (c k)) h0 j).trans
        (map_zero _).symm)
  have hsp : ⊤ ≤ Submodule.span K (Set.range sol) := by
    intro v _
    let d : Fin n → E := fun k => ∑ i : Fin n, ι (pvFundMatInv D A k i) * coordE v.val i
    have hd_eq : v.val = ∑ k : Fin n, d k • (sol k).val := by
      apply pvCoordMap_injective n
      ext i
      change coordE v.val i = coordE (∑ k : Fin n, d k • (sol k).val) i
      rw [map_sum, Finset.sum_apply]
      have hterm : ∀ k : Fin n, coordE (d k • (sol k).val) i =
          d k * ι (pvFundMat D A i k) := fun k => by
        rw [map_smul, Pi.smul_apply, smul_eq_mul, hcoord_sol]
      rw [Finset.sum_congr rfl fun k _ => hterm k]
      simp_rw [d, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hinner : ∀ r : Fin n,
          ∑ k : Fin n, ι (pvFundMatInv D A k r) * coordE v.val r * ι (pvFundMat D A i k) =
            ((1 : Matrix (Fin n) (Fin n) E) i r) * coordE v.val r := fun r => by
        have hre : ∀ k : Fin n,
            ι (pvFundMatInv D A k r) * coordE v.val r * ι (pvFundMat D A i k) =
            (ι (pvFundMat D A i k) * ι (pvFundMatInv D A k r)) * coordE v.val r := fun k => by ring
        simp_rw [hre, ← Finset.sum_mul]
        congr 1
        have h := congrFun (congrFun (pvFundMat_mul_inv D A) i) r
        rw [Matrix.mul_apply] at h
        have h' := congrArg ι h
        rw [map_sum] at h'
        simp_rw [map_mul] at h'
        rw [h']
        by_cases hir : i = r
        · subst hir; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
        · rw [Matrix.one_apply_ne hir, Matrix.one_apply_ne hir, map_zero]
      simp_rw [hinner]
      rw [Finset.sum_eq_single i
        (fun r _ hri => by rw [Matrix.one_apply_ne (Ne.symm hri), zero_mul])
        (fun h => absurd (Finset.mem_univ i) h), Matrix.one_apply_eq, one_mul]
    have hd_const : ∀ k : Fin n, d k ∈ Set.range (algebraMap K E) := fun k => by
      apply const_eq_K_pvFrac D hconst A
      have hnab : pvExtNabla D A (DiffMod.ofMatrix D A) v.val = 0 :=
          (mem_pvSolSpace D A _).mp v.property
      rw [hd_eq, map_sum] at hnab
      have hterm : ∀ r : Fin n,
          pvExtNabla D A (DiffMod.ofMatrix D A) (d r • (sol r).val) =
            pvFracDeriv D A (d r) • (sol r).val := fun r => by
        rw [pvExtNabla_smul, (mem_pvSolSpace D A _).mp (sol r).property, smul_zero, add_zero]
      simp_rw [hterm] at hnab
      have hcoord0 : ∀ i : Fin n,
          ∑ r : Fin n, ι (pvFundMat D A i r) * pvFracDeriv D A (d r) = 0 := fun i => by
        have hc := congrArg (fun z : E ⊗[L] (Fin n → L) => coordE z i) hnab
        rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at hc
        have hsm : ∀ r : Fin n, coordE (pvFracDeriv D A (d r) • (sol r).val) i =
            ι (pvFundMat D A i r) * pvFracDeriv D A (d r) := fun r => by
          rw [map_smul, Pi.smul_apply, smul_eq_mul, hcoord_sol, mul_comm]
        rwa [Finset.sum_congr rfl fun r _ => hsm r] at hc
      exact pvFundMat_mul_vec_eq_zero D A (fun r => pvFracDeriv D A (d r)) hcoord0 k
    have hv_eq : v = ∑ k : Fin n, (hd_const k).choose • sol k := by
      apply Subtype.ext
      rw [Submodule.coe_sum, hd_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul_of_tower, ← algebraMap_smul E (hd_const k).choose,
        (hd_const k).choose_spec]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact Module.Basis.mk hli hsp

@[simp]
lemma pvMatrixSolBasis_apply [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (j : Fin n) :
    pvMatrixSolBasis D hconst A j = pvMatrixSolCol D A j := by
  simp [pvMatrixSolBasis]

private noncomputable def matrixAlgRepOfBasis {H V : Type*} [CommRing H] [Algebra K H]
    (hg : AffineGroupAlg K H) [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V) (Z : Fin n → Fin n → H)
    (hcounit : ∀ i j, hg.counit (Z i j) = (1 : Matrix (Fin n) (Fin n) K) i j)
    (hcomul : ∀ i j, hg.comul (Z i j) = ∑ k : Fin n, Z i k ⊗ₜ[K] Z k j) :
    AlgGroupRep hg V :=
  let coactM : V →ₗ[K] V ⊗[K] H := b.constr K fun j => ∑ k : Fin n, b k ⊗ₜ[K] Z k j
  { coact := coactM
    counit_coact := fun v => by
      let g : V ⊗[K] H →ₗ[K] V :=
        (TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V hg.counit.toLinearMap)
      suffices h : g.comp coactM = LinearMap.id from LinearMap.congr_fun h v
      apply b.ext; intro j
      change g (coactM (b j)) = b j
      rw [Module.Basis.constr_basis, map_sum]
      have hterm : ∀ k : Fin n, g (b k ⊗ₜ[K] Z k j) =
          ((1 : Matrix (Fin n) (Fin n) K) k j) • b k := fun k => by
        simp only [g, LinearMap.comp_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
          hcounit, LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
      rw [Finset.sum_congr rfl fun k _ => hterm k,
        Finset.sum_eq_single j (fun k _ hkj => by rw [Matrix.one_apply_ne hkj, zero_smul])
          (fun h => absurd (Finset.mem_univ j) h), Matrix.one_apply_eq, one_smul]
    coassoc_coact := fun v => by
      let gL : V ⊗[K] H →ₗ[K] V ⊗[K] (H ⊗[K] H) := LinearMap.lTensor V hg.comul.toLinearMap
      let gR : V ⊗[K] H →ₗ[K] V ⊗[K] (H ⊗[K] H) :=
        (TensorProduct.assoc K V H H).toLinearMap.comp (LinearMap.rTensor H coactM)
      suffices h : gL.comp coactM = gR.comp coactM from LinearMap.congr_fun h v
      apply b.ext; intro j
      change gL (coactM (b j)) = gR (coactM (b j))
      rw [Module.Basis.constr_basis, map_sum, map_sum]
      have hL : ∀ k : Fin n, gL (b k ⊗ₜ[K] Z k j) =
          ∑ m : Fin n, b k ⊗ₜ[K] (Z k m ⊗ₜ[K] Z m j) := fun k => by
        simp only [gL, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply, hcomul,
          TensorProduct.tmul_sum]
      have hR : ∀ m : Fin n, gR (b m ⊗ₜ[K] Z m j) =
          ∑ k : Fin n, b k ⊗ₜ[K] (Z k m ⊗ₜ[K] Z m j) := fun m => by
        simp only [gR, LinearMap.comp_apply, LinearMap.rTensor_tmul, coactM,
          Module.Basis.constr_basis, TensorProduct.sum_tmul, LinearEquiv.coe_toLinearMap, map_sum]
        rfl
      rw [Finset.sum_congr rfl fun k _ => hL k, Finset.sum_congr rfl fun m _ => hR m]
      exact Finset.sum_comm }

private lemma matrixAlgRepOfBasis_actLin_basis {H V : Type*} [CommRing H] [Algebra K H]
    (hg : AffineGroupAlg K H) [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V) (Z : Fin n → Fin n → H)
    (hcounit : ∀ i j, hg.counit (Z i j) = (1 : Matrix (Fin n) (Fin n) K) i j)
    (hcomul : ∀ i j, hg.comul (Z i j) = ∑ k : Fin n, Z i k ⊗ₜ[K] Z k j)
    (g : AffineGroupPt hg) (j : Fin n) :
    (matrixAlgRepOfBasis hg b Z hcounit hcomul).actLin g (b j) =
      ∑ k : Fin n, g.toAlgHom (Z k j) • b k := by
  let f : V ⊗[K] H →ₗ[K] V :=
    (TensorProduct.rid K V).toLinearMap.comp (LinearMap.lTensor V g.toAlgHom.toLinearMap)
  change f ((b.constr K fun r => ∑ k : Fin n, b k ⊗ₜ[K] Z k r) (b j)) = _
  rw [Module.Basis.constr_basis, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [f, LinearMap.comp_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]

private lemma matrixAlgRepOfBasis_faithful_lie [IsAlgClosed K] {H V : Type*} [CommRing H]
    [Algebra K H] [Algebra.FiniteType K H]
    (hg : AffineGroupAlg K H) [AddCommGroup V] [Module K V] {n : ℕ}
    (b : Module.Basis (Fin n) K V) (Z ZInv : Fin n → Fin n → H)
    (hcounit : ∀ i j, hg.counit (Z i j) = (1 : Matrix (Fin n) (Fin n) K) i j)
    (hcomul : ∀ i j, hg.comul (Z i j) = ∑ k : Fin n, Z i k ⊗ₜ[K] Z k j)
    (hanti : ∀ i j, hg.antipode (Z i j) = ZInv i j)
    (hgen : Algebra.adjoin K
      (Set.range (fun p : Fin n × Fin n => Z p.1 p.2) ∪
        Set.range (fun p : Fin n × Fin n => ZInv p.1 p.2)) = ⊤)
    (δ : PointDeriv hg.idCompHopf)
    (hδ : ∀ v : V, (matrixAlgRepOfBasis hg b Z hcounit hcomul).restrictIdComp.lieAct δ v = 0) :
    δ = 0 := by
  let π := Ideal.Quotient.mkₐ K hg.idCompIdeal
  have hZ0 : ∀ i j : Fin n, δ.toLinearMap (π (Z i j)) = 0 := fun i j => by
    have hv := hδ (b j)
    let f : V ⊗[K] H →ₗ[K] V :=
      (TensorProduct.rid K V).toLinearMap.comp
        ((LinearMap.lTensor V δ.toLinearMap).comp (LinearMap.lTensor V π.toLinearMap))
    have hact : (matrixAlgRepOfBasis hg b Z hcounit hcomul).restrictIdComp.lieAct δ (b j) =
        ∑ k : Fin n, δ.toLinearMap (π (Z k j)) • b k := by
      change f ((b.constr K fun r => ∑ k : Fin n, b k ⊗ₜ[K] Z k r) (b j)) = _
      rw [Module.Basis.constr_basis, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, LinearMap.comp_apply, LinearMap.lTensor_tmul, AlgHom.toLinearMap_apply,
        LinearEquiv.coe_toLinearMap, TensorProduct.rid_tmul]
    rw [hact] at hv
    have hc := congrArg (b.coord i) hv
    rw [map_sum, map_zero] at hc
    have hterm : ∀ k : Fin n, b.coord i (δ.toLinearMap (π (Z k j)) • b k) =
        if k = i then δ.toLinearMap (π (Z k j)) else 0 := fun k => by
      rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply]
      by_cases hki : k = i
      · simp [hki]
      · simp [hki, Ne.symm hki]
    rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_eq_single i
      (fun k _ hki => by simp [hki]) (fun h => absurd (Finset.mem_univ i) h)] at hc
    simpa using hc
  have hZInv0 : ∀ i j : Fin n, δ.toLinearMap (π (ZInv i j)) = 0 := fun i j => by
    have ha : π (ZInv i j) = hg.idCompHopf.antipode (π (Z i j)) := by
      rw [← hanti i j]; rfl
    rw [ha, δ.toLinearMap_antipode, hZ0 i j, neg_zero]
  apply PointDeriv.ext
  intro q
  obtain ⟨h, rfl⟩ := Ideal.Quotient.mk_surjective q
  change δ.toLinearMap (π h) = 0
  have hh : h ∈ Algebra.adjoin K
      (Set.range (fun p : Fin n × Fin n => Z p.1 p.2) ∪
        Set.range (fun p : Fin n × Fin n => ZInv p.1 p.2)) := hgen.symm ▸ trivial
  exact Algebra.adjoin_induction
    (by
      rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
      · exact hZ0 i j
      · exact hZInv0 i j)
    (fun c => by rw [AlgHom.commutes]; exact δ.map_algebraMap c)
    (fun x y _ _ hx hy => by rw [map_add, map_add, hx, hy, add_zero])
    (fun x y _ _ hx hy => by rw [map_mul, δ.leibniz', hx, hy, zero_mul, mul_zero, add_zero]) hh

/-- The fundamental algebraic representation of `Spec (pvHopfAlg D A)` on
`pvSolSpace D A (DiffMod.ofMatrix D A)`. -/
noncomputable def pvMatrixAlgRep [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L) :
    AlgGroupRep (pvAffineGroupAlg D hconst A) (pvSolSpace D A (DiffMod.ofMatrix D A)) :=
  matrixAlgRepOfBasis (pvAffineGroupAlg D hconst A) (pvMatrixSolBasis D hconst A) (pvHopfZ D A)
    (fun i j => by rw [pvAffineGroupAlg_counit, pvHopfCounit_Z])
    (fun i j => by rw [pvAffineGroupAlg_comul, pvHopfComul_Z])

@[simp]
lemma pvMatrixAlgRep_actLin [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    (σ : PVGal D A) (v : pvSolSpace D A (DiffMod.ofMatrix D A)) :
    (pvMatrixAlgRep D hconst A).actLin (pvGalEquivAffinePt D hconst A σ) v =
      pvGalSolAct D A (DiffMod.ofMatrix D A) σ v := by
  let b := pvMatrixSolBasis D hconst A
  suffices h : (pvMatrixAlgRep D hconst A).actLin (pvGalEquivAffinePt D hconst A σ) =
      (pvGalSolAct D A (DiffMod.ofMatrix D A) σ).toLinearMap from LinearMap.congr_fun h v
  apply b.ext; intro j
  have hL : (pvMatrixAlgRep D hconst A).actLin (pvGalEquivAffinePt D hconst A σ) (b j) =
      ∑ k : Fin n, (pvGalToGL D hconst A σ).val k j • b k := by
    rw [pvMatrixAlgRep, matrixAlgRepOfBasis_actLin_basis]
    refine Finset.sum_congr rfl fun k _ => by rw [pvGalEquivAffinePt_Z]
  rw [hL]
  apply Subtype.ext
  rw [Submodule.coe_sum, LinearEquiv.coe_toLinearMap, pvGalSolAct_coe]
  have hspec := pvGalToGL_spec D hconst A σ
  have hR : pvGalExt D A σ (b j).val =
      ∑ i : Fin n, ∑ k : Fin n,
        (algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i k) *
          algebraMap K (PVFrac D A) ((pvGalToGL D hconst A σ).val k j)) ⊗ₜ[L]
          (Pi.single i (1 : L) : Fin n → L) := by
    rw [pvMatrixSolBasis_apply]
    change pvGalExt D A σ
      (∑ i : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i j) ⊗ₜ[L]
        (Pi.single i (1 : L) : Fin n → L)) = _
    rw [map_sum (pvGalExt D A σ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pvGalExt_tmul, pvGalFrac_algebraMap, hspec i j, map_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← IsScalarTower.algebraMap_apply K (PVRing D A) (PVFrac D A)]
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Submodule.coe_smul_of_tower, ← algebraMap_smul (PVFrac D A), pvMatrixSolBasis_apply]
  change algebraMap K (PVFrac D A) ((pvGalToGL D hconst A σ).val k j) •
    (∑ i : Fin n, algebraMap (PVRing D A) (PVFrac D A) (pvFundMat D A i k) ⊗ₜ[L]
      (Pi.single i (1 : L) : Fin n → L)) = _
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_comm]

lemma pvMatrixAlgRep_faithful_lie [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    [Algebra.FiniteType K (pvHopfAlg D A)]
    (δ : PointDeriv (pvAffineGroupAlg D hconst A).idCompHopf)
    (hδ : ∀ v : pvSolSpace D A (DiffMod.ofMatrix D A),
      (pvMatrixAlgRep D hconst A).restrictIdComp.lieAct δ v = 0) :
    δ = 0 :=
  matrixAlgRepOfBasis_faithful_lie (pvAffineGroupAlg D hconst A) (pvMatrixSolBasis D hconst A)
    (pvHopfZ D A) (pvHopfZInv D A)
    (fun i j => by rw [pvAffineGroupAlg_counit, pvHopfCounit_Z])
    (fun i j => by rw [pvAffineGroupAlg_comul, pvHopfComul_Z])
    (fun i j => by rw [pvAffineGroupAlg_antipode, pvHopfAntipode_Z])
    (pvHopfAlg_adjoin_Z D hconst A) δ hδ

/-- The Picard–Vessiot Galois action on `pvSolSpace D A dM` packaged as a group homomorphism. -/
noncomputable def pvGalSolHom [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M) :
    PVGal D A →* (pvSolSpace D A dM ≃ₗ[K] pvSolSpace D A dM) where
  toFun := pvGalSolAct D A dM
  map_one' := LinearEquiv.ext fun v => Subtype.ext (by
    rw [pvGalSolAct_coe]
    change pvGalExt D A 1 v.val = v.val
    generalize v.val = z
    induction z using TensorProduct.inductionOn with
    | tmul f m => rw [pvGalExt_tmul, pvGalFrac_one]
    | add x y hx hy => rw [map_add, hx, hy])
  map_mul' σ τ := LinearEquiv.ext fun v => Subtype.ext (by
    change (pvGalSolAct D A dM (σ * τ) v).val = (pvGalSolAct D A dM σ (pvGalSolAct D A dM τ v)).val
    rw [pvGalSolAct_coe, pvGalSolAct_coe, pvGalSolAct_coe]
    generalize v.val = z
    induction z using TensorProduct.inductionOn with
    | tmul f m => rw [pvGalExt_tmul, pvGalExt_tmul, pvGalExt_tmul, pvGalFrac_mul]
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy])

@[simp]
lemma pvGalSolHom_apply [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (σ : PVGal D A) (v : pvSolSpace D A dM) :
    pvGalSolHom D A dM σ v = pvGalSolAct D A dM σ v := by rfl

/-- The `PVGal D A`-invariant `K`-subspace of `pvSolSpace D A dM` cut out by a differential
submodule `N : DiffSubmodule dM`. -/
noncomputable def pvDiffSubspace [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (N : DiffSubmodule dM) : Submodule K (pvSolSpace D A dM) :=
  (Submodule.span (PVFrac D A)
    ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N.toSubmodule : Set M))).restrictScalars K
    |>.comap (pvSolSpace D A dM).subtype

@[simp]
lemma mem_pvDiffSubspace [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (N : DiffSubmodule dM) (v : pvSolSpace D A dM) :
    v ∈ pvDiffSubspace D A dM N ↔
      v.val ∈ Submodule.span (PVFrac D A)
        ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N.toSubmodule : Set M)) := by rfl

lemma pvDiffSubspace_inv [CharZero K] {n : ℕ}
    (D : Derivation K L L) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (N : DiffSubmodule dM) :
    IsGroupInv (pvGalSolHom D A dM) (pvDiffSubspace D A dM N) := by
  let E := PVFrac D A
  intro σ v hv
  rw [mem_pvDiffSubspace, pvGalSolHom_apply, pvGalSolAct_coe]
  rw [mem_pvDiffSubspace] at hv
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
    (fun f _ _ hx => by rw [pvGalExt_smul]; exact Submodule.smul_mem _ _ hx) hv
  rintro _ ⟨m, hm, rfl⟩
  rw [pvGalExt_tmul, map_one]
  exact Submodule.subset_span ⟨m, hm, rfl⟩

private lemma mem_span_one_tmul_iff_local {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] (N : Submodule L M) (m : M) :
    (1 : E) ⊗ₜ[L] m ∈ Submodule.span E ((fun x : M => (1 : E) ⊗ₜ[L] x) '' (N : Set M)) ↔
      m ∈ N := by
  constructor
  · intro hm
    classical
    obtain ⟨N', hNN'⟩ := Submodule.exists_isCompl N
    let pr : M →ₗ[L] M := LinearMap.id - N.subtype.comp (N.projectionOnto N' hNN')
    let prE : E ⊗[L] M →ₗ[E] E ⊗[L] M :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) pr
    have hpr_zero : ∀ x ∈ N, pr x = 0 := fun x hx => by
      simp [pr, Submodule.projectionOnto_apply_left hNN' ⟨x, hx⟩]
    have hmap : prE ((1 : E) ⊗ₜ[L] m) = 0 := by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun f _ _ hx => by rw [map_smul, hx, smul_zero]) hm
      rintro _ ⟨x, hx, rfl⟩
      change (1 : E) ⊗ₜ[L] pr x = 0
      rw [hpr_zero x hx, TensorProduct.tmul_zero]
    change (1 : E) ⊗ₜ[L] pr m = 0 at hmap
    obtain ⟨φ, hφ1⟩ := exists_linMap_one_eq_one (K := L) (A := E)
    have h0 := congrArg (fun z => TensorProduct.lid L M (LinearMap.rTensor M φ z)) hmap
    simp only [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul, map_zero] at h0
    have heq : m = (N.projectionOnto N' hNN' m).val := sub_eq_zero.mp h0
    rw [heq]
    exact (N.projectionOnto N' hNN' m).property
  · intro hm; exact Submodule.subset_span ⟨m, hm, rfl⟩

private lemma pvSolEval_surjective_of_isSplitByPV [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    Function.Surjective (pvSolEval D A dM) := by
  classical
  let E := PVFrac D A
  let bM := Module.Basis.ofVectorSpace L M
  have : Finite (Module.Basis.ofVectorSpaceIndex L M) := Module.Finite.finite_basis bM
  have : Module.Finite E (E ⊗[L] M) := Module.Finite.of_basis (bM.baseChange E)
  have e := pvSolEvalEquiv D hconst A dM hsplit
  have : Module.Finite E (E ⊗[K] pvSolSpace D A dM) := Module.Finite.equiv e.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (LinearEquiv.finrank_eq e)).mp (pvSolEval_injective D hconst A dM)

/-- Canonical `E`-linear equivalence `E ⊗[K] V(M) ≃ₗ[E] E ⊗[L] M` whose underlying map is
definitionally `pvSolEval D A dM`. -/
noncomputable def pvSolEvalLinearEquiv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    PVFrac D A ⊗[K] pvSolSpace D A dM ≃ₗ[PVFrac D A] PVFrac D A ⊗[L] M :=
  LinearEquiv.ofBijective (pvSolEval D A dM)
    ⟨pvSolEval_injective D hconst A dM, pvSolEval_surjective_of_isSplitByPV D hconst A dM hsplit⟩

@[simp]
lemma pvSolEvalLinearEquiv_apply [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM)
    (t : PVFrac D A ⊗[K] pvSolSpace D A dM) :
    pvSolEvalLinearEquiv D hconst A dM hsplit t = pvSolEval D A dM t := by rfl

private lemma mem_subspace_of_mem_span_eval {E M : Type*} [Field E] [Algebra K E]
    [AddCommGroup M] [Module E M] [Module K M]
    (V : Submodule K M) (ev : E ⊗[K] V →ₗ[E] M)
    (hev_tmul : ∀ (f : E) (v : V), ev (f ⊗ₜ[K] v) = f • v.val)
    (hev_inj : Function.Injective ev)
    (W : Submodule K V) (v : V)
    (hv : v.val ∈ Submodule.span E (V.subtype '' (W : Set V))) :
    v ∈ W := by
  classical
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  let pr : V →ₗ[K] V := LinearMap.id - W.subtype.comp (W.projectionOnto W' hWW')
  let prE : E ⊗[K] V →ₗ[E] E ⊗[K] V :=
    TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) pr
  have hpr_zero : ∀ w ∈ W, pr w = 0 := fun w hw => by
    simp [pr, Submodule.projectionOnto_apply_left hWW' ⟨w, hw⟩]
  have hspan_mem : ∀ z ∈ Submodule.span E (V.subtype '' (W : Set V)),
      ∃ t : E ⊗[K] V, ev t = z ∧ prE t = 0 := by
    intro z hz
    refine Submodule.span_induction ?_ ⟨0, map_zero _, map_zero _⟩
      (fun _ _ _ _ ⟨t₁, ht₁, h1⟩ ⟨t₂, ht₂, h2⟩ =>
        ⟨t₁ + t₂, by rw [map_add, ht₁, ht₂], by rw [map_add, h1, h2, add_zero]⟩)
      (fun f _ _ ⟨t, ht, h0⟩ =>
        ⟨f • t, by rw [map_smul, ht], by rw [map_smul, h0, smul_zero]⟩) hz
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(1 : E) ⊗ₜ[K] w, by rw [hev_tmul, one_smul]; rfl, by
      change (1 : E) ⊗ₜ[K] pr w = 0
      rw [hpr_zero w hw, TensorProduct.tmul_zero]⟩
  obtain ⟨t, ht, hprt⟩ := hspan_mem v.val hv
  have ht_eq : t = (1 : E) ⊗ₜ[K] v := hev_inj (ht.trans (by rw [hev_tmul, one_smul]))
  rw [ht_eq] at hprt
  change (1 : E) ⊗ₜ[K] pr v = 0 at hprt
  obtain ⟨φ, hφ1⟩ := exists_linMap_one_eq_one (K := K) (A := E)
  have h0 := congrArg (fun u => TensorProduct.lid K V (LinearMap.rTensor V φ u)) hprt
  simp only [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul, map_zero] at h0
  have heq : v = (W.projectionOnto W' hWW' v).val := sub_eq_zero.mp h0
  rw [heq]; exact (W.projectionOnto W' hWW' v).property

private lemma mem_subspace_of_mem_span_sol [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] (dM : DiffMod K L D M)
    (W : Submodule K (pvSolSpace D A dM)) (v : pvSolSpace D A dM)
    (hv : v.val ∈ Submodule.span (PVFrac D A)
      ((pvSolSpace D A dM).subtype '' (W : Set (pvSolSpace D A dM)))) :
    v ∈ W :=
  mem_subspace_of_mem_span_eval (pvSolSpace D A dM) (pvSolEval D A dM)
    (pvSolEval_tmul D A dM) (pvSolEval_injective D hconst A dM) W v hv

private lemma exists_diffSubmodule_of_groupInv [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M] (dM : DiffMod K L D M)
    (W : Submodule K (pvSolSpace D A dM)) (hW : IsGroupInv (pvGalSolHom D A dM) W) :
    ∃ N : DiffSubmodule dM, pvDiffSubspace D A dM N = W ∧
      Submodule.span (PVFrac D A)
        ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N.toSubmodule : Set M)) =
      Submodule.span (PVFrac D A)
        ((pvSolSpace D A dM).subtype '' (W : Set (pvSolSpace D A dM))) := by
  let E := PVFrac D A
  let V := pvSolSpace D A dM
  let U : Submodule E (E ⊗[L] M) := Submodule.span E (V.subtype '' (W : Set V))
  have hU_gal : ∀ (σ : PVGal D A) {z : E ⊗[L] M}, z ∈ U → pvGalExt D A σ z ∈ U := fun σ z hz => by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun f _ _ hx => by rw [pvGalExt_smul]; exact Submodule.smul_mem _ _ hx) hz
    rintro _ ⟨v, hv, rfl⟩
    exact Submodule.subset_span ⟨pvGalSolAct D A dM σ v, hW σ v hv, pvGalSolAct_coe D A dM σ v⟩
  obtain ⟨N₀, hN₀⟩ := pivot_basis_descent D hconst A U hU_gal
  have hU_nab : ∀ z ∈ U, pvExtNabla D A dM z ∈ U := fun z hz => by
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun f x hxU hx => by
        rw [pvExtNabla_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hxU) (Submodule.smul_mem _ _ hx)) hz
    rintro _ ⟨v, _, rfl⟩
    change pvExtNabla D A dM v.val ∈ U
    rw [(mem_pvSolSpace D A dM).mp v.property]; exact Submodule.zero_mem _
  let N : DiffSubmodule dM :=
    { toSubmodule := N₀
      nabla_mem' := fun {m} hm => by
        have h1 : (1 : E) ⊗ₜ[L] m ∈ U := by rw [hN₀]; exact Submodule.subset_span ⟨m, hm, rfl⟩
        have h2 : pvExtNabla D A dM ((1 : E) ⊗ₜ[L] m) ∈ U := hU_nab _ h1
        rw [pvExtNabla_tmul, (pvFracDeriv D A).map_one_eq_zero, TensorProduct.zero_tmul,
          zero_add, hN₀] at h2
        exact (mem_span_one_tmul_iff_local N₀ (dM.nabla m)).mp h2 }
  refine ⟨N, ?_, hN₀.symm⟩
  ext v
  rw [mem_pvDiffSubspace, ← hN₀]
  exact ⟨mem_subspace_of_mem_span_sol D hconst A dM W v,
    fun hv => Submodule.subset_span ⟨v, hv, rfl⟩⟩

private lemma span_pvDiffSubspace_eq [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M] (dM : DiffMod K L D M)
    (hsplit : IsSplitByPV D A dM) (N : DiffSubmodule dM) :
    Submodule.span (PVFrac D A)
        ((pvSolSpace D A dM).subtype '' (pvDiffSubspace D A dM N : Set (pvSolSpace D A dM))) =
      Submodule.span (PVFrac D A)
        ((fun m : M => (1 : PVFrac D A) ⊗ₜ[L] m) '' (N.toSubmodule : Set M)) := by
  let E := PVFrac D A
  let V := pvSolSpace D A dM
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩; exact hv
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    let hsplitN := isSplitByPV_diffSubmodule D hconst A hsplit N
    obtain ⟨t, ht⟩ := pvSolEval_surjective_of_isSplitByPV D hconst A N.restrict hsplitN
      ((1 : E) ⊗ₜ[L] ⟨m, hm⟩)
    let ιL : E ⊗[L] N.toSubmodule →ₗ[E] E ⊗[L] M :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) N.toSubmodule.subtype
    have hι_img : ∀ u : E ⊗[K] pvSolSpace D A N.restrict,
        ιL (pvSolEval D A N.restrict u) ∈
          Submodule.span E (V.subtype '' (pvDiffSubspace D A dM N : Set V)) := fun u => by
      induction u using TensorProduct.inductionOn with
      | tmul f v =>
        rw [pvSolEval_tmul, map_smul]
        refine Submodule.smul_mem _ f ?_
        have hsol : ιL v.val ∈ V := by
          rw [mem_pvSolSpace]
          have hc : ∀ z : E ⊗[L] N.toSubmodule,
              pvExtNabla D A dM (ιL z) = ιL (pvExtNabla D A N.restrict z) := fun z => by
            induction z using TensorProduct.inductionOn with
            | tmul g x =>
              change pvExtNabla D A dM (g ⊗ₜ[L] x.val) =
                ιL (pvExtNabla D A N.restrict (g ⊗ₜ[L] x))
              rw [pvExtNabla_tmul, pvExtNabla_tmul, map_add]; rfl
            | add x y hx hy => simp only [map_add, hx, hy]
          rw [hc, (mem_pvSolSpace D A N.restrict).mp v.property, map_zero]
        have hmem_span : ∀ z : E ⊗[L] N.toSubmodule,
            ιL z ∈ Submodule.span E ((fun x : M => (1 : E) ⊗ₜ[L] x) '' (N.toSubmodule : Set M)) :=
          fun z => by
            induction z using TensorProduct.inductionOn with
            | tmul g x =>
              change g ⊗ₜ[L] x.val ∈ _
              rw [show g ⊗ₜ[L] x.val = g • ((1 : E) ⊗ₜ[L] x.val) by
                rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
              exact Submodule.smul_mem _ g (Submodule.subset_span ⟨x.val, x.property, rfl⟩)
            | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
        exact Submodule.subset_span ⟨⟨ιL v.val, hsol⟩, hmem_span v.val, rfl⟩
      | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
    have h1 : ιL (pvSolEval D A N.restrict t) = (1 : E) ⊗ₜ[L] m := by rw [ht]; rfl
    dsimp only; rw [← h1]
    exact hι_img t

private lemma span_one_tmul_sup {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] (N₁ N₂ : Submodule L M) :
    Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((N₁ ⊔ N₂ : Submodule L M) : Set M)) =
      Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N₁ : Set M)) ⊔
        Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' (N₂ : Set M)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    rcases Submodule.mem_sup.mp hm with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
    dsimp only; rw [TensorProduct.tmul_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨m₁, hm₁, rfl⟩)
      (Submodule.subset_span ⟨m₂, hm₂, rfl⟩)
  · exact sup_le
      (Submodule.span_mono (Set.image_mono fun _ h => Submodule.mem_sup_left h))
      (Submodule.span_mono (Set.image_mono fun _ h => Submodule.mem_sup_right h))

private lemma span_one_tmul_top {E M : Type*} [Field E] [Algebra L E]
    [AddCommGroup M] [Module L M] :
    Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊤ : Submodule L M) : Set M)) = ⊤ := by
  rw [eq_top_iff]
  have hall : ∀ z : E ⊗[L] M,
      z ∈ Submodule.span E ((fun m : M => (1 : E) ⊗ₜ[L] m) '' ((⊤ : Submodule L M) : Set M)) :=
    fun z => by
      induction z using TensorProduct.inductionOn with
      | tmul f m =>
        rw [show f ⊗ₜ[L] m = f • ((1 : E) ⊗ₜ[L] m) by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ f (Submodule.subset_span ⟨m, trivial, rfl⟩)
      | add x y hx hy => exact Submodule.add_mem _ hx hy
  exact fun z _ => hall z

private lemma span_sol_sup [CharZero K] {n : ℕ} (D : Derivation K L L)
    (A : Matrix (Fin n) (Fin n) L) {M : Type*} [AddCommGroup M] [Module L M]
    (dM : DiffMod K L D M) (W₁ W₂ : Submodule K (pvSolSpace D A dM)) :
    Submodule.span (PVFrac D A)
        ((pvSolSpace D A dM).subtype '' ((W₁ ⊔ W₂ : Submodule K (pvSolSpace D A dM)) : Set _)) =
      Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W₁ : Set _)) ⊔
        Submodule.span (PVFrac D A) ((pvSolSpace D A dM).subtype '' (W₂ : Set _)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    rcases Submodule.mem_sup.mp hv with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨v₁, hv₁, rfl⟩)
      (Submodule.subset_span ⟨v₂, hv₂, rfl⟩)
  · exact sup_le
      (Submodule.span_mono (Set.image_mono fun _ h => Submodule.mem_sup_left h))
      (Submodule.span_mono (Set.image_mono fun _ h => Submodule.mem_sup_right h))

private lemma galoisRepSemisimple_of_diffSemisimple [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) (hdiff : IsDiffSemisimple dM) :
    IsGroupRepSemisimple (pvGalSolHom D A dM) := by
  let E := PVFrac D A
  intro W hW
  obtain ⟨N, hNW, hspanN⟩ := exists_diffSubmodule_of_groupInv D hconst A dM W hW
  obtain ⟨Q, hinf, hsup⟩ := hdiff N
  have hNQ : IsCompl N.toSubmodule Q.toSubmodule :=
    (DiffSubmodule.isCompl_iff_toSubmodule N Q).mp
      ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  refine ⟨pvDiffSubspace D A dM Q, pvDiffSubspace_inv D A dM Q,
    isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩⟩
  · intro v ⟨hvW, hvQ⟩
    have hvN : v ∈ pvDiffSubspace D A dM N := hNW.symm ▸ hvW
    have hvQ' : v ∈ pvDiffSubspace D A dM Q := hvQ
    rw [mem_pvDiffSubspace] at hvN hvQ'
    let pr : M →ₗ[L] M :=
      N.toSubmodule.subtype.comp (N.toSubmodule.projectionOnto Q.toSubmodule hNQ)
    let prE : E ⊗[L] M →ₗ[E] E ⊗[L] M :=
      TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) pr
    have h1 : prE v.val = v.val := by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ hx hy => by rw [map_add, hx, hy])
        (fun f _ _ hx => by rw [map_smul, hx]) hvN
      rintro _ ⟨m, hm, rfl⟩
      change (1 : E) ⊗ₜ[L] pr m = (1 : E) ⊗ₜ[L] m
      rw [show pr m = m from
        congrArg Subtype.val (Submodule.projectionOnto_apply_left hNQ ⟨m, hm⟩)]
    have h2 : prE v.val = 0 := by
      refine Submodule.span_induction ?_ (map_zero _)
        (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun f _ _ hx => by rw [map_smul, hx, smul_zero]) hvQ'
      rintro _ ⟨m, hm, rfl⟩
      change (1 : E) ⊗ₜ[L] pr m = 0
      rw [show pr m = 0 from
        congrArg Subtype.val (Submodule.projectionOnto_apply_right hNQ ⟨m, hm⟩),
        TensorProduct.tmul_zero]
    exact (Submodule.mem_bot K).mpr (Subtype.ext (h1.symm.trans h2))
  · intro v _
    apply mem_subspace_of_mem_span_sol D hconst A dM (W ⊔ pvDiffSubspace D A dM Q) v
    rw [span_sol_sup, ← hspanN, span_pvDiffSubspace_eq D hconst A dM hsplit Q,
      ← span_one_tmul_sup, codisjoint_iff.mp hNQ.codisjoint, span_one_tmul_top]
    exact Submodule.mem_top

private lemma diffSemisimple_of_galoisRepSemisimple [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM)
    (hrep : IsGroupRepSemisimple (pvGalSolHom D A dM)) :
    IsDiffSemisimple dM := by
  let E := PVFrac D A
  let V := pvSolSpace D A dM
  let eEval := pvSolEvalLinearEquiv D hconst A dM hsplit
  have htop_V : Submodule.span E (V.subtype '' ((⊤ : Submodule K V) : Set V)) = ⊤ := by
    have hall : ∀ t : E ⊗[K] V,
        pvSolEval D A dM t ∈ Submodule.span E (V.subtype '' ((⊤ : Submodule K V) : Set V)) :=
      fun t => by
        induction t using TensorProduct.inductionOn with
        | tmul f v =>
          rw [pvSolEval_tmul]
          exact Submodule.smul_mem _ f (Submodule.subset_span ⟨v, trivial, rfl⟩)
        | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    rw [eq_top_iff]; intro z _
    obtain ⟨t, rfl⟩ := pvSolEval_surjective_of_isSplitByPV D hconst A dM hsplit z
    exact hall t
  intro N
  obtain ⟨W', hW', hcompl⟩ := hrep (pvDiffSubspace D A dM N) (pvDiffSubspace_inv D A dM N)
  obtain ⟨Q, _, hspanQ⟩ := exists_diffSubmodule_of_groupInv D hconst A dM W' hW'
  have hNQ : IsCompl N.toSubmodule Q.toSubmodule :=
    isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun m ⟨hmN, hmQ⟩ => by
      have hm1 : (1 : E) ⊗ₜ[L] m ∈
          Submodule.span E (V.subtype '' (pvDiffSubspace D A dM N : Set V)) := by
        rw [span_pvDiffSubspace_eq D hconst A dM hsplit N]
        exact Submodule.subset_span ⟨m, hmN, rfl⟩
      have hm2 : (1 : E) ⊗ₜ[L] m ∈ Submodule.span E (V.subtype '' (W' : Set V)) := by
        rw [← hspanQ]; exact Submodule.subset_span ⟨m, hmQ, rfl⟩
      let prV : V →ₗ[K] V :=
        (pvDiffSubspace D A dM N).subtype.comp
          ((pvDiffSubspace D A dM N).projectionOnto W' hcompl)
      let prE : E ⊗[L] M →ₗ[E] E ⊗[L] M :=
        eEval.toLinearMap.comp
          ((TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) prV).comp
            eEval.symm.toLinearMap)
      have hprE_v : ∀ v : V, prE v.val = (prV v).val := fun v => by
        have hv : eEval ((1 : E) ⊗ₜ[K] v) = v.val := by
          rw [pvSolEvalLinearEquiv_apply, pvSolEval_tmul, one_smul]
        change eEval ((TensorProduct.AlgebraTensorModule.map (LinearMap.id (R := E)) prV)
          (eEval.symm v.val)) = (prV v).val
        rw [← hv, eEval.symm_apply_apply]
        change eEval ((1 : E) ⊗ₜ[K] prV v) = (prV v).val
        rw [pvSolEvalLinearEquiv_apply, pvSolEval_tmul, one_smul]
      have h1 : prE ((1 : E) ⊗ₜ[L] m) = (1 : E) ⊗ₜ[L] m := by
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ hx hy => by rw [map_add, hx, hy])
          (fun f _ _ hx => by rw [map_smul, hx]) hm1
        rintro _ ⟨v, hv, rfl⟩
        change prE v.val = v.val
        rw [hprE_v v]
        exact congrArg Subtype.val
          (congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨v, hv⟩))
      have h2 : prE ((1 : E) ⊗ₜ[L] m) = 0 := by
        refine Submodule.span_induction ?_ (map_zero _)
          (fun _ _ _ _ hx hy => by rw [map_add, hx, hy, add_zero])
          (fun f _ _ hx => by rw [map_smul, hx, smul_zero]) hm2
        rintro _ ⟨v, hv, rfl⟩
        change prE v.val = 0
        rw [hprE_v v]
        exact congrArg Subtype.val
          (congrArg Subtype.val (Submodule.projectionOnto_apply_right hcompl ⟨v, hv⟩))
      have htmul0 : (1 : E) ⊗ₜ[L] m = 0 := h1.symm.trans h2
      obtain ⟨φ, hφ1⟩ := exists_linMap_one_eq_one (K := L) (A := E)
      have hm0 := congrArg (fun z => TensorProduct.lid L M (LinearMap.rTensor M φ z)) htmul0
      simp only [LinearMap.rTensor_tmul, hφ1, TensorProduct.lid_tmul, one_smul, map_zero] at hm0
      exact (Submodule.mem_bot L).mpr hm0),
    codisjoint_iff.mpr (eq_top_iff.mpr fun m _ => by
      rw [← mem_span_one_tmul_iff_local (E := E) (N.toSubmodule ⊔ Q.toSubmodule), span_one_tmul_sup,
        ← span_pvDiffSubspace_eq D hconst A dM hsplit N, hspanQ, ← span_sol_sup,
        codisjoint_iff.mp hcompl.codisjoint, htop_V]
      exact Submodule.mem_top)⟩
  have hNQ' := (DiffSubmodule.isCompl_iff_toSubmodule N Q).mpr hNQ
  exact ⟨Q, disjoint_iff.mp hNQ'.disjoint, codisjoint_iff.mp hNQ'.codisjoint⟩

/-- For any finite-dimensional differential module `(M, ∇)` split by `PVFrac D A`, differential
semisimplicity is equivalent to semisimplicity of the `PVGal D A`-representation on
`pvSolSpace D A dM`. -/
theorem isDiffSemisimple_iff_galoisRepSemisimple [CharZero K] [IsAlgClosed K] {n : ℕ}
    (D : Derivation K L L) (hconst : IsConstField K L D) (A : Matrix (Fin n) (Fin n) L)
    {M : Type*} [AddCommGroup M] [Module L M] [Module.Finite L M]
    (dM : DiffMod K L D M) (hsplit : IsSplitByPV D A dM) :
    IsDiffSemisimple dM ↔ IsGroupRepSemisimple (pvGalSolHom D A dM) :=
  ⟨galoisRepSemisimple_of_diffSemisimple D hconst A dM hsplit,
    diffSemisimple_of_galoisRepSemisimple D hconst A dM hsplit⟩

end Dwork
