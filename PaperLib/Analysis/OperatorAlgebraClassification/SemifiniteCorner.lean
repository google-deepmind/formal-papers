/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.SemifiniteAFD

import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.ColumnPartition
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Semifinite Exhaustion for Approximate Finite-Dimensionality

This module proves `VonNeumannAlgebra.IsAFD.of_forall_nonzero_central_exists_tracial_corner`:
any separable injective von Neumann algebra in which every nonzero central projection dominates a
nonzero projection with a finite faithful normal tracial corner is AFD.
-/
@[expose] public section
open scoped ComplexOrder ENNReal InnerProductSpace Matrix Topology
open Filter Metric TauCeti TopologicalSpace
namespace VonNeumannAlgebra
section SemifiniteExhaustion
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}
private lemma central_proj_mul_projSupFamily {z : M}
    (hz : StarProjection.IsCentralStarProjection z) {ι : Type*} (p : ι → M)
    (hp : ∀ i, IsStarProjection (p i)) :
    z * projSupFamily p = projSupFamily (fun i ↦ z * p i) := by
  let P := projSupFamily p
  let Q := projSupFamily (fun i ↦ z * p i)
  have hP := isStarProjection_projSupFamily p
  have hQ := isStarProjection_projSupFamily (fun i ↦ z * p i)
  have hzp : ∀ i, IsStarProjection (z * p i) := fun i ↦
    ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc (p i) z (p i), hz.mul_comm (p i),
        mul_assoc z (p i) (p i), (hp i).isIdempotentElem.eq, ← mul_assoc,
        hz.isStarProjection.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
        (hp i).isSelfAdjoint.star_eq, hz.mul_comm (p i)]⟩
  have hzP_proj : IsStarProjection (z * P) :=
    ⟨by rw [IsIdempotentElem, mul_assoc z P (z * P), ← mul_assoc P z P,
        hz.mul_comm P, mul_assoc z P P, hP.isIdempotentElem.eq,
        ← mul_assoc z z P, hz.isStarProjection.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
        hP.isSelfAdjoint.star_eq, hz.mul_comm P]⟩
  have hQ_le : StarProjection.ProjLe Q (z * P) := by
    refine projSupFamily_projLe hzp hzP_proj fun i ↦ ?_
    rw [StarProjection.projLe_iff]
    calc (z * p i) * (z * P)
        = (z * z) * (p i * P) := by
          rw [mul_assoc z (p i), ← mul_assoc (p i) z P, hz.mul_comm (p i),
            mul_assoc z (p i) P, ← mul_assoc]
      _ = z * p i := by
          rw [hz.isStarProjection.isIdempotentElem.eq, (projLe_projSupFamily p hp i).mul_eq]
  have hR_orth : P * (z * (1 - Q)) = 0 := by
    have hR : IsStarProjection (z * (1 - Q)) :=
      ⟨by rw [IsIdempotentElem, mul_assoc z (1 - Q), ← mul_assoc (1 - Q) z (1 - Q),
          hz.mul_comm (1 - Q), mul_assoc z (1 - Q) (1 - Q),
          hQ.one_sub.isIdempotentElem.eq, ← mul_assoc z z,
          hz.isStarProjection.isIdempotentElem.eq],
       by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
          hQ.one_sub.isSelfAdjoint.star_eq, hz.mul_comm (1 - Q)]⟩
    refine projSupFamily_mul_eq_zero hp hR fun i ↦ ?_
    calc p i * (z * (1 - Q))
        = (z * p i) * (1 - Q) := by rw [← mul_assoc, hz.mul_comm (p i), mul_assoc]
      _ = (z * p i) - (z * p i) * Q := by rw [mul_sub, mul_one]
      _ = 0 := by
          rw [(projLe_projSupFamily (fun j ↦ z * p j) hzp i).mul_eq, sub_self]
  have hzP_le : StarProjection.ProjLe (z * P) Q := by
    rw [StarProjection.projLe_iff]
    have h0 : z * P * (1 - Q) = 0 := by
      rw [← hz.mul_comm P, mul_assoc]
      exact hR_orth
    rw [mul_sub, mul_one, sub_eq_zero] at h0
    exact h0.symm
  exact hzP_le.antisymm hzP_proj hQ hQ_le
private lemma compressOp_mul_of_comm {z a b : H →L[ℂ] H}
    (hz : IsStarProjection z) (hza : z * a = a * z) (hzb : z * b = b * z) :
    compressOp z (a * b) = compressOp z a * compressOp z b := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_mul, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    liftCornerOp_compressOp hz]
  calc z * (a * b) * z
      = (z * a) * (b * z) := by simp only [mul_assoc]
    _ = (z * a) * (z * b) := by rw [← hzb]
    _ = ((z * z) * a) * ((z * z) * b) := by rw [hz.isIdempotentElem.eq]
    _ = (z * (a * z)) * (z * (b * z)) := by
        rw [mul_assoc z z a, hza, mul_assoc z z b, hzb]
    _ = (z * a * z) * (z * b * z) := by simp only [mul_assoc]
private lemma compressOp_star {z a : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z (star a) = star (compressOp z a) := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_star, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    star_mul, star_mul, hz.isSelfAdjoint.star_eq, mul_assoc]
private lemma compressOp_one {z : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z 1 = 1 := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_one hz, liftCornerOp_compressOp hz, mul_one, hz.isIdempotentElem.eq]
private noncomputable def centralProjStarAlgHom (M : VonNeumannAlgebra H) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    M →⋆ₐ[ℂ] cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) where
  toFun a := ⟨compressOp z.val a.val,
    compressOp_mem_cornerVonNeumannAlgebra z.property
      (isStarProjection_coe hz.isStarProjection) a.property⟩
  map_one' := Subtype.ext (compressOp_one (isStarProjection_coe hz.isStarProjection))
  map_mul' a b := Subtype.ext
    (compressOp_mul_of_comm (isStarProjection_coe hz.isStarProjection)
      (congrArg Subtype.val (hz.mul_comm a).symm) (congrArg Subtype.val (hz.mul_comm b).symm))
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  commutes' c := Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    simp [compressOp_apply, ← compressOp_one (isStarProjection_coe hz.isStarProjection)]
  map_star' a := Subtype.ext (compressOp_star (isStarProjection_coe hz.isStarProjection))
private lemma centralProjStarAlgHom_projSupFamily {M : VonNeumannAlgebra H} {z : M}
    (hz : StarProjection.IsCentralStarProjection z) {ι : Type*} (q : ι → M)
    (hq : ∀ i, IsStarProjection (q i)) (hqz : ∀ i, StarProjection.ProjLe (q i) z) :
    centralProjStarAlgHom M hz (projSupFamily q) =
      projSupFamily (fun i ↦ centralProjStarAlgHom M hz (q i)) := by
  let φ := centralProjStarAlgHom M hz
  have hP := isStarProjection_projSupFamily q
  have hφq : ∀ i, IsStarProjection (φ (q i)) := fun i ↦ (hq i).map φ
  have hQ := isStarProjection_projSupFamily (fun i ↦ φ (q i))
  have hle1 :
      StarProjection.ProjLe (projSupFamily (fun i ↦ φ (q i))) (φ (projSupFamily q)) := by
    refine projSupFamily_projLe hφq (hP.map φ) fun i ↦ ?_
    rw [StarProjection.projLe_iff, ← map_mul, (projLe_projSupFamily q hq i).mul_eq]
  have hPz : StarProjection.ProjLe (projSupFamily q) z :=
    projSupFamily_projLe hq hz.isStarProjection hqz
  have hq_le_lift : ∀ i, StarProjection.ProjLe (q i)
      (⟨liftCornerOp z.val (projSupFamily (fun i ↦ φ (q i))).val,
        (projSupFamily (fun i ↦ φ (q i))).property⟩ : M) := fun i ↦ by
    have hi := projLe_projSupFamily (fun j ↦ φ (q j)) hφq i
    have hi_coe := congrArg (fun x : cornerVonNeumannAlgebra M z.property
      (isStarProjection_coe hz.isStarProjection) ↦ liftCornerOp z.val x.val) hi.mul_eq
    rw [MulMemClass.coe_mul, liftCornerOp_mul] at hi_coe
    have hqi_lift : liftCornerOp z.val (φ (q i)).val = (q i).val := by
      change liftCornerOp z.val (compressOp z.val (q i).val) = (q i).val
      rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
      have h1 := congrArg Subtype.val ((hqz i).mul_eq_right (hq i) hz.isStarProjection)
      have h2 := congrArg Subtype.val (hqz i).mul_eq
      change z.val * (q i).val = (q i).val at h1
      change (q i).val * z.val = (q i).val at h2
      rw [h1, h2]
    rw [hqi_lift] at hi_coe
    rw [StarProjection.projLe_iff]
    exact Subtype.ext hi_coe
  have hlift_proj : IsStarProjection
      (⟨liftCornerOp z.val (projSupFamily (fun i ↦ φ (q i))).val,
        (projSupFamily (fun i ↦ φ (q i))).property⟩ : M) :=
    ⟨Subtype.ext (by
      change liftCornerOp z.val _ * liftCornerOp z.val _ = liftCornerOp z.val _
      rw [← liftCornerOp_mul, ← MulMemClass.coe_mul, hQ.isIdempotentElem.eq]),
     Subtype.ext (by
      change star (liftCornerOp z.val _) = liftCornerOp z.val _
      rw [← liftCornerOp_star, ← StarMemClass.coe_star, hQ.isSelfAdjoint.star_eq])⟩
  have hP_le_lift := projSupFamily_projLe hq hlift_proj hq_le_lift
  have hle2 :
      StarProjection.ProjLe (φ (projSupFamily q)) (projSupFamily (fun i ↦ φ (q i))) := by
    rw [StarProjection.projLe_iff]
    have hmul := hP_le_lift.mul_eq
    have hlift_P : liftCornerOp z.val (φ (projSupFamily q)).val = (projSupFamily q).val := by
      change liftCornerOp z.val (compressOp z.val (projSupFamily q).val) = (projSupFamily q).val
      rw [liftCornerOp_compressOp (isStarProjection_coe hz.isStarProjection)]
      have h1 := congrArg Subtype.val (hPz.mul_eq_right hP hz.isStarProjection)
      have h2 := congrArg Subtype.val hPz.mul_eq
      change z.val * (projSupFamily q).val = (projSupFamily q).val at h1
      change (projSupFamily q).val * z.val = (projSupFamily q).val at h2
      rw [h1, h2]
    apply Subtype.ext
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    rw [MulMemClass.coe_mul, liftCornerOp_mul, hlift_P]
    exact congrArg Subtype.val hmul
  exact hle2.antisymm (hP.map φ) hQ hle1
private lemma starAlgHom_murrayVonNeumannEquiv {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {p q : A}
    (h : StarProjection.MurrayVonNeumannEquiv p q) :
    StarProjection.MurrayVonNeumannEquiv (φ p) (φ q) := by
  obtain ⟨v, rfl, rfl⟩ := h
  exact ⟨φ v, by rw [← map_star, ← map_mul], by rw [← map_star, ← map_mul]⟩
private lemma starAlgHom_murrayVonNeumannSubequiv {A B : Type*} [Ring A] [Ring B] [StarRing A]
    [StarRing B] [Algebra ℂ A] [Algebra ℂ B] (φ : A →⋆ₐ[ℂ] B) {p q : A}
    (h : StarProjection.MurrayVonNeumannSubequiv p q) :
    StarProjection.MurrayVonNeumannSubequiv (φ p) (φ q) := by
  obtain ⟨r, hr, hrq, hpr⟩ := h
  refine ⟨φ r, hr.map φ, ?_, starAlgHom_murrayVonNeumannEquiv φ hpr⟩
  rw [StarProjection.projLe_iff, ← map_mul, hrq.mul_eq]
private lemma corner_mul_subequiv_self {p z : M} (hp : IsStarProjection p)
    (hz : StarProjection.IsCentralStarProjection z) :
    IsStarProjection (z * p) ∧ StarProjection.ProjLe (z * p) z ∧
      StarProjection.ProjLe (z * p) p := by
  have hzp : IsStarProjection (z * p) :=
    ⟨by rw [IsIdempotentElem, mul_assoc, ← mul_assoc p z p, hz.mul_comm p,
        mul_assoc z p p, hp.isIdempotentElem.eq, ← mul_assoc,
        hz.isStarProjection.isIdempotentElem.eq],
     by rw [IsSelfAdjoint, star_mul, hz.isStarProjection.isSelfAdjoint.star_eq,
        hp.isSelfAdjoint.star_eq, hz.mul_comm p]⟩
  refine ⟨hzp, ?_, ?_⟩
  · rw [StarProjection.projLe_iff, mul_assoc, hz.mul_comm p, ← mul_assoc,
      hz.isStarProjection.isIdempotentElem.eq]
  · rw [StarProjection.projLe_iff, mul_assoc, hp.isIdempotentElem.eq]
private noncomputable def cornerSubFwd (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →
      cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) := fun x ↦
  ⟨compressOp q.val (compressOp w.val (liftCornerOp p.val x.val)),
    compressOp_mem_cornerVonNeumannAlgebra q.property (isStarProjection_coe hq)
      (compressOp_mem_cornerVonNeumannAlgebra w.property (isStarProjection_coe hw) x.property)⟩
private noncomputable def cornerSubBwd (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q) :
    cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) →
      cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) := fun y ↦
  ⟨compressOp p.val (liftCornerOp w.val (liftCornerOp q.val y.val)),
    compressOp_mem_cornerVonNeumannAlgebra p.property (isStarProjection_coe hp) y.property⟩
private lemma cornerSubFwd_lift (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p) (hpw : StarProjection.ProjLe p w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val)
    (x : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)) :
    liftCornerOp w.val (liftCornerOp q.val (cornerSubFwd M hw hp q hq x).val) =
      liftCornerOp p.val x.val := by
  have hpw_coe : p.val * w.val = p.val := congrArg Subtype.val hpw.mul_eq
  have hwp_coe : w.val * p.val = p.val := congrArg Subtype.val (hpw.mul_eq_right hp hw)
  have hlift_x_w : w.val * liftCornerOp p.val x.val * w.val = liftCornerOp p.val x.val := by
    have hm := mul_liftCornerOp_eq (isStarProjection_coe hp) x.val
    calc w.val * liftCornerOp p.val x.val * w.val
        = w.val * (p.val * liftCornerOp p.val x.val * p.val) * w.val := by rw [hm.1, hm.2]
      _ = (w.val * p.val) * liftCornerOp p.val x.val * (p.val * w.val) := by simp only [mul_assoc]
      _ = p.val * liftCornerOp p.val x.val * p.val := by rw [hwp_coe, hpw_coe]
      _ = liftCornerOp p.val x.val := by rw [hm.1, hm.2]
  change liftCornerOp w.val (liftCornerOp q.val
    (compressOp q.val (compressOp w.val (liftCornerOp p.val x.val)))) = liftCornerOp p.val x.val
  rw [liftCornerOp_compressOp (isStarProjection_coe hq), liftCornerOp_mul, liftCornerOp_mul,
    hq_lift, liftCornerOp_compressOp (isStarProjection_coe hw), hlift_x_w,
    (mul_liftCornerOp_eq (isStarProjection_coe hp) x.val).1,
    (mul_liftCornerOp_eq (isStarProjection_coe hp) x.val).2]
private lemma cornerSubBwd_lift (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val)
    (y : cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property
      (isStarProjection_coe hw)) q.property (isStarProjection_coe hq)) :
    liftCornerOp p.val (cornerSubBwd M hw hp q hq y).val =
      liftCornerOp w.val (liftCornerOp q.val y.val) := by
  have hm := mul_liftCornerOp_eq (isStarProjection_coe hq) y.val
  have h1 : p.val * liftCornerOp w.val (liftCornerOp q.val y.val) =
      liftCornerOp w.val (liftCornerOp q.val y.val) := by
    calc p.val * liftCornerOp w.val (liftCornerOp q.val y.val)
        = liftCornerOp w.val q.val * liftCornerOp w.val (liftCornerOp q.val y.val) := by
          rw [hq_lift]
      _ = liftCornerOp w.val (q.val * liftCornerOp q.val y.val) :=
          (liftCornerOp_mul w.val q.val (liftCornerOp q.val y.val)).symm
      _ = liftCornerOp w.val (liftCornerOp q.val y.val) := congrArg (liftCornerOp w.val) hm.1
  have h2 : liftCornerOp w.val (liftCornerOp q.val y.val) * p.val =
      liftCornerOp w.val (liftCornerOp q.val y.val) := by
    calc liftCornerOp w.val (liftCornerOp q.val y.val) * p.val
        = liftCornerOp w.val (liftCornerOp q.val y.val) * liftCornerOp w.val q.val := by
          rw [hq_lift]
      _ = liftCornerOp w.val (liftCornerOp q.val y.val * q.val) :=
          (liftCornerOp_mul w.val (liftCornerOp q.val y.val) q.val).symm
      _ = liftCornerOp w.val (liftCornerOp q.val y.val) := congrArg (liftCornerOp w.val) hm.2
  exact (liftCornerOp_compressOp (isStarProjection_coe hp)
    (liftCornerOp w.val (liftCornerOp q.val y.val))).trans
    ((congrArg (· * p.val) h1).trans h2)
private lemma cornerSub_inj_q {M : VonNeumannAlgebra H} {w : M}
    (hw : IsStarProjection w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    {a b : cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property
      (isStarProjection_coe hw)) q.property (isStarProjection_coe hq)}
    (hab : liftCornerOp w.val (liftCornerOp q.val a.val) =
      liftCornerOp w.val (liftCornerOp q.val b.val)) : a = b :=
  Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp q.val) <|
    Function.LeftInverse.injective (compressOp_liftCornerOp w.val) hab
private noncomputable def cornerSubEquivAux (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p) (hpw : StarProjection.ProjLe p w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) where
  toFun := cornerSubFwd M hw hp q hq
  invFun := cornerSubBwd M hw hp q hq
  left_inv x := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp p.val) <|
    (cornerSubBwd_lift M hw hp q hq hq_lift (cornerSubFwd M hw hp q hq x)).trans
      (cornerSubFwd_lift M hw hp hpw q hq hq_lift x)
  right_inv y := cornerSub_inj_q hw q hq <|
    (cornerSubFwd_lift M hw hp hpw q hq hq_lift (cornerSubBwd M hw hp q hq y)).trans
      (cornerSubBwd_lift M hw hp q hq hq_lift y)
  map_mul' x₁ x₂ := cornerSub_inj_q hw q hq <| by
    have hL := (cornerSubFwd_lift M hw hp hpw q hq hq_lift (x₁ * x₂)).trans
      (liftCornerOp_mul p.val x₁.val x₂.val)
    have hcoe : (cornerSubFwd M hw hp q hq x₁ * cornerSubFwd M hw hp q hq x₂).val =
        (cornerSubFwd M hw hp q hq x₁).val * (cornerSubFwd M hw hp q hq x₂).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val
        (cornerSubFwd M hw hp q hq x₁ * cornerSubFwd M hw hp q hq x₂).val) =
        liftCornerOp p.val x₁.val * liftCornerOp p.val x₂.val := by
      rw [hcoe, liftCornerOp_mul q.val, liftCornerOp_mul w.val,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x₁,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x₂]
    exact hL.trans hR.symm
  map_add' x₁ x₂ := cornerSub_inj_q hw q hq <| by
    have hL := (cornerSubFwd_lift M hw hp hpw q hq hq_lift (x₁ + x₂)).trans
      (liftCornerOp_add p.val x₁.val x₂.val)
    have hcoe : (cornerSubFwd M hw hp q hq x₁ + cornerSubFwd M hw hp q hq x₂).val =
        (cornerSubFwd M hw hp q hq x₁).val + (cornerSubFwd M hw hp q hq x₂).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val
        (cornerSubFwd M hw hp q hq x₁ + cornerSubFwd M hw hp q hq x₂).val) =
        liftCornerOp p.val x₁.val + liftCornerOp p.val x₂.val := by
      rw [hcoe, liftCornerOp_add q.val, liftCornerOp_add w.val,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x₁,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x₂]
    exact hL.trans hR.symm
  map_smul' c x := cornerSub_inj_q hw q hq <| by
    have hL := (cornerSubFwd_lift M hw hp hpw q hq hq_lift (c • x)).trans
      (liftCornerOp_smul p.val c x.val)
    have hcoe : (c • cornerSubFwd M hw hp q hq x).val =
        c • (cornerSubFwd M hw hp q hq x).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val (c • cornerSubFwd M hw hp q hq x).val) =
        c • liftCornerOp p.val x.val := by
      rw [hcoe, liftCornerOp_smul q.val, liftCornerOp_smul w.val,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x]
    exact hL.trans hR.symm
  map_star' x := cornerSub_inj_q hw q hq <| by
    have hL := (cornerSubFwd_lift M hw hp hpw q hq hq_lift (star x)).trans
      (liftCornerOp_star p.val x.val)
    have hcoe : (star (cornerSubFwd M hw hp q hq x)).val =
        star (cornerSubFwd M hw hp q hq x).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val (star (cornerSubFwd M hw hp q hq x)).val) =
        star (liftCornerOp p.val x.val) := by
      rw [hcoe, liftCornerOp_star q.val, liftCornerOp_star w.val,
        cornerSubFwd_lift M hw hp hpw q hq hq_lift x]
    exact hL.trans hR.symm
private lemma corner_inner_eq_lift {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p : K →L[ℂ] K) (A : cornerSubspace p →L[ℂ] cornerSubspace p)
    (u v : cornerSubspace p) :
    ⟪u, A v⟫_ℂ = ⟪(u : K), (liftCornerOp p A) (v : K)⟫_ℂ := by
  have h1 : (liftCornerOp p A) (v : K) = ((A v : cornerSubspace p) : K) := by
    rw [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v]
  rw [h1]; rfl
private lemma corner_proj_inner_eq_lift {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (p : K →L[ℂ] K)
    (A : cornerSubspace p →L[ℂ] cornerSubspace p) (u v : K) :
    ⟪(cornerSubspace p).orthogonalProjectionOnto u,
        A ((cornerSubspace p).orthogonalProjectionOnto v)⟫_ℂ =
      ⟪u, (liftCornerOp p A) v⟫_ℂ := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, liftCornerOp_apply]
private lemma norm_compressOp_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p T : K →L[ℂ] K) : ‖compressOp p T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦
    (Submodule.norm_orthogonalProjectionOnto_apply_le (cornerSubspace p) (T v.val)).trans
      (ContinuousLinearMap.le_opNorm T v.val)
private lemma norm_liftCornerOp_le {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p : K →L[ℂ] K) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    ‖liftCornerOp p S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun v ↦ ?_
  rw [liftCornerOp_apply]
  change ‖S ((cornerSubspace p).orthogonalProjectionOnto v)‖ ≤ ‖S‖ * ‖v‖
  exact (ContinuousLinearMap.le_opNorm S _).trans
    (mul_le_mul_of_nonneg_left
      (Submodule.norm_orthogonalProjectionOnto_apply_le (cornerSubspace p) v) (norm_nonneg S))
private lemma isUltraweakNormLimit_scaledPullbackState_pos
    {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {M₁ : VonNeumannAlgebra K₁} {M₂ : VonNeumannAlgebra K₂}
    {τ : M₁ →ₚ[ℂ] ℂ} (hτ_ul : IsUltraweakNormLimit τ)
    (e : M₂ →⋆ₙₐ[ℂ] M₁) {c : ℝ} (hc_pos : 0 < c) (T : K₁ → K₂)
    (he_inner : ∀ (y : M₂) (u v : K₁), ⟪T u, y.val (T v)⟫_ℂ = ⟪u, (e y).val v⟫_ℂ)
    (he_norm : ∀ y : M₂, ‖e y‖ ≤ ‖y‖) :
    IsUltraweakNormLimit (scaledPullbackState τ e hc_pos.le) := by
  intro ε hε
  obtain ⟨n, η, ξ, happrox⟩ := hτ_ul (ε / c) (div_pos hε hc_pos)
  refine ⟨n, fun i ↦ (c : ℂ) • T (η i), fun i ↦ T (ξ i), fun y ↦ ?_⟩
  have hsum_eq : ∑ i : Fin n, ⟪(c : ℂ) • T (η i), y.val (T (ξ i))⟫_ℂ =
      (c : ℂ) * ∑ i : Fin n, ⟪η i, (e y).val (ξ i)⟫_ℂ := by
    have h1 : ∀ i : Fin n, ⟪(c : ℂ) • T (η i), y.val (T (ξ i))⟫_ℂ =
        (c : ℂ) * ⟪η i, (e y).val (ξ i)⟫_ℂ := fun i ↦ by
      rw [inner_smul_left, Complex.conj_ofReal, he_inner y (η i) (ξ i)]
    simp_rw [h1, ← Finset.mul_sum]
  rw [scaledPullbackState_apply, hsum_eq, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le]
  calc c * ‖τ (e y) - ∑ i : Fin n, ⟪η i, (e y).val (ξ i)⟫_ℂ‖
      ≤ c * ((ε / c) * ‖e y‖) := mul_le_mul_of_nonneg_left (happrox (e y)) hc_pos.le
    _ ≤ c * ((ε / c) * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (he_norm y) (div_pos hε hc_pos).le) hc_pos.le
    _ = ε * ‖y‖ := by rw [← mul_assoc, mul_div_cancel₀ _ hc_pos.ne']
private lemma partial_isom_proj_mul_eq_self {A : Type*} [CStarAlgebra A]
    {u P : A} (hr_proj : IsStarProjection (u * star u))
    (hr_le : StarProjection.ProjLe (u * star u) P) (hP : IsStarProjection P) :
    P * u = u := by
  let r := u * star u
  have h1 : (1 - r) * u = 0 := by
    have hprod : ((1 - r) * u) * star ((1 - r) * u) = 0 := by
      have h1r_sa : star (1 - r) = 1 - r := hr_proj.one_sub.isSelfAdjoint.star_eq
      calc ((1 - r) * u) * star ((1 - r) * u)
          = (1 - r) * (u * star u) * (1 - r) := by
            rw [star_mul, h1r_sa]; simp only [mul_assoc]
        _ = (1 - r) * r * (1 - r) := rfl
        _ = (r - r * r) * (1 - r) := by rw [sub_mul, one_mul]
        _ = 0 := by rw [hr_proj.isIdempotentElem.eq, sub_self, zero_mul]
    have hstar : star (star ((1 - r) * u)) * star ((1 - r) * u) = 0 := by
      simpa [star_star] using hprod
    exact star_eq_zero.mp (star_mul_self_eq_zero.mp hstar)
  have hru : r * u = u := by
    rw [sub_mul, one_mul, sub_eq_zero] at h1
    exact h1.symm
  calc P * u = P * (r * u) := by rw [hru]
    _ = (P * r) * u := (mul_assoc _ _ _).symm
    _ = r * u := by rw [hr_le.mul_eq_right hr_proj hP]
    _ = u := hru
private noncomputable def cornerSubNonUnitalHom (M : VonNeumannAlgebra H) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : StarProjection.ProjLe p q) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →⋆ₙₐ[ℂ]
      cornerVonNeumannAlgebra M q.property (isStarProjection_coe hq) :=
  let hp' := isStarProjection_coe hp
  let hq' := isStarProjection_coe hq
  let Mp := cornerVonNeumannAlgebra M p.property hp'
  let Mq := cornerVonNeumannAlgebra M q.property hq'
  let f : Mp → Mq := fun x ↦
    ⟨compressOp q.val (liftCornerOp p.val x.val),
      compressOp_mem_cornerVonNeumannAlgebra q.property hq' x.property⟩
  have hp_q : p.val * q.val = p.val := congrArg Subtype.val hpq.mul_eq
  have hq_p : q.val * p.val = p.val := congrArg Subtype.val (hpq.mul_eq_right hp hq)
  have hf_lift (x : Mp) : liftCornerOp q.val (f x).val = liftCornerOp p.val x.val := by
    change liftCornerOp q.val (compressOp q.val (liftCornerOp p.val x.val)) =
      liftCornerOp p.val x.val
    rw [liftCornerOp_compressOp hq']
    have hm := mul_liftCornerOp_eq hp' x.val
    calc q.val * liftCornerOp p.val x.val * q.val
        = q.val * (p.val * liftCornerOp p.val x.val * p.val) * q.val := by rw [hm.1, hm.2]
      _ = (q.val * p.val) * liftCornerOp p.val x.val * (p.val * q.val) := by simp only [mul_assoc]
      _ = liftCornerOp p.val x.val := by rw [hq_p, hp_q, hm.1, hm.2]
  { toFun := f
    map_zero' := Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.val)
      rw [hf_lift 0, ZeroMemClass.coe_zero, liftCornerOp_zero,
        ZeroMemClass.coe_zero, liftCornerOp_zero]
    map_add' := fun x y ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.val)
      rw [hf_lift (x + y), AddMemClass.coe_add, liftCornerOp_add, AddMemClass.coe_add,
        liftCornerOp_add, hf_lift x, hf_lift y]
    map_smul' := fun c x ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.val)
      rw [hf_lift (c • x), SetLike.val_smul, liftCornerOp_smul, SetLike.val_smul,
        liftCornerOp_smul, hf_lift x]
      rfl
    map_mul' := fun x y ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.val)
      rw [hf_lift (x * y), MulMemClass.coe_mul, liftCornerOp_mul, MulMemClass.coe_mul,
        liftCornerOp_mul, hf_lift x, hf_lift y]
    map_star' := fun x ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp q.val)
      rw [hf_lift (star x), StarMemClass.coe_star, liftCornerOp_star, StarMemClass.coe_star,
        liftCornerOp_star, hf_lift x] }
private lemma cornerSubNonUnitalHom_lift (M : VonNeumannAlgebra H) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : StarProjection.ProjLe p q)
    (x : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)) :
    liftCornerOp q.val (cornerSubNonUnitalHom M hp hq hpq x).val = liftCornerOp p.val x.val := by
  let hp' := isStarProjection_coe hp
  let hq' := isStarProjection_coe hq
  change liftCornerOp q.val (compressOp q.val (liftCornerOp p.val x.val)) = liftCornerOp p.val x.val
  rw [liftCornerOp_compressOp hq']
  have hm := mul_liftCornerOp_eq hp' x.val
  have hp_q : p.val * q.val = p.val := congrArg Subtype.val hpq.mul_eq
  have hq_p : q.val * p.val = p.val := congrArg Subtype.val (hpq.mul_eq_right hp hq)
  calc q.val * liftCornerOp p.val x.val * q.val
      = q.val * (p.val * liftCornerOp p.val x.val * p.val) * q.val := by rw [hm.1, hm.2]
    _ = (q.val * p.val) * liftCornerOp p.val x.val * (p.val * q.val) := by simp only [mul_assoc]
    _ = liftCornerOp p.val x.val := by rw [hq_p, hp_q, hm.1, hm.2]

private lemma cornerSubTrace_abs {Kp Kq : Type*}
    [NormedAddCommGroup Kp] [InnerProductSpace ℂ Kp] [CompleteSpace Kp]
    [NormedAddCommGroup Kq] [InnerProductSpace ℂ Kq] [CompleteSpace Kq]
    {Mp : VonNeumannAlgebra Kp} {Mq : VonNeumannAlgebra Kq}
    (ι : Mp →⋆ₙₐ[ℂ] Mq) (hι_inj : Function.Injective ι) (hι1 : ι 1 ≠ 0)
    (τq : Mq →ₚ[ℂ] ℂ) (hτq_tr : τq.IsTracialState) (hτq_fa : τq.IsFaithful)
    (hτq_ul : IsUltraweakNormLimit τq) (T : Kq → Kp)
    (hT_inner : ∀ (y : Mp) (u v : Kq), ⟪T u, y.val (T v)⟫_ℂ = ⟪u, (ι y).val v⟫_ℂ)
    (hT_norm : ∀ y : Mp, ‖ι y‖ ≤ ‖y‖) :
    ∃ τp : Mp →ₚ[ℂ] ℂ, τp.IsTracialState ∧ τp.IsFaithful ∧ IsUltraweakNormLimit τp := by
  let gp : Mq := ι 1
  have hgp_proj : IsStarProjection gp :=
    ⟨by rw [IsIdempotentElem]; dsimp only [gp]; rw [← nu_map_mul ι, one_mul],
     by rw [IsSelfAdjoint]; dsimp only [gp]; rw [← nu_map_star ι, star_one]⟩
  have hgp_pos : 0 < (τq gp).re := by
    have hre_nn := (positiveLinearMap_map_proj_nonneg_im_zero τq hgp_proj).1
    have him := (positiveLinearMap_map_proj_nonneg_im_zero τq hgp_proj).2
    have hne0 : (τq gp).re ≠ 0 := fun h0 ↦ hι1 <| hτq_fa gp <| by
      rw [hgp_proj.isSelfAdjoint.star_eq, hgp_proj.isIdempotentElem.eq]
      exact Complex.ext h0 him
    exact lt_of_le_of_ne hre_nn hne0.symm
  let c : ℝ := (τq gp).re⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hgp_pos
  refine ⟨scaledPullbackState τq ι hc_pos.le, ⟨?_, fun x y ↦ ?_⟩, fun x hx ↦ ?_,
    isUltraweakNormLimit_scaledPullbackState_pos hτq_ul ι hc_pos T hT_inner hT_norm⟩
  · have hgp_real : τq gp = ((τq gp).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τq hgp_proj).2
    rw [scaledPullbackState_apply]
    change (c : ℂ) * τq gp = 1
    conv_lhs => rhs; rw [hgp_real]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hgp_pos.ne', Complex.ofReal_one]
  · rw [scaledPullbackState_apply, scaledPullbackState_apply,
      nu_map_mul ι x y, nu_map_mul ι y x, hτq_tr.map_mul_comm (ι x) (ι y)]
  · rw [scaledPullbackState_apply, nu_map_mul ι (star x) x, nu_map_star ι x] at hx
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
    have h0 := hτq_fa (ι x) ((mul_eq_zero.mp hx).resolve_left hc0)
    exact hι_inj (h0.trans (map_zero ι).symm)

private lemma cornerSubTrace (M : VonNeumannAlgebra H) {p q : M}
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : StarProjection.ProjLe p q)
    (hp0 : p ≠ 0) (τq : cornerVonNeumannAlgebra M q.property (isStarProjection_coe hq) →ₚ[ℂ] ℂ)
    (hτq_tr : τq.IsTracialState) (hτq_fa : τq.IsFaithful)
    (hτq_ul : IsUltraweakNormLimit τq) :
    ∃ τp : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →ₚ[ℂ] ℂ,
      τp.IsTracialState ∧ τp.IsFaithful ∧ IsUltraweakNormLimit τp := by
  let ι := cornerSubNonUnitalHom M hp hq hpq
  let T : cornerSubspace q.val → cornerSubspace p.val :=
    fun v ↦ (cornerSubspace p.val).orthogonalProjectionOnto (v : H)
  refine cornerSubTrace_abs ι (fun x y hxy ↦ Subtype.ext <| by
      apply Function.LeftInverse.injective (compressOp_liftCornerOp p.val)
      rw [← cornerSubNonUnitalHom_lift M hp hq hpq x, ← cornerSubNonUnitalHom_lift M hp hq hpq y,
        hxy])
    (fun h0 ↦ hp0 <| Subtype.ext <| by
      rw [← liftCornerOp_one (isStarProjection_coe hp),
        show (1 : cornerSubspace p.val →L[ℂ] cornerSubspace p.val) =
          (1 : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)).val from rfl,
        ← cornerSubNonUnitalHom_lift M hp hq hpq 1]
      change liftCornerOp q.val (ι 1).val = (0 : H →L[ℂ] H)
      rw [h0, ZeroMemClass.coe_zero, liftCornerOp_zero])
    τq hτq_tr hτq_fa hτq_ul T (fun y u v ↦ ?_) (fun y ↦ ?_)
  · have hL := corner_proj_inner_eq_lift p.val y.val (u : H) (v : H)
    have hR := corner_inner_eq_lift q.val (ι y).val u v
    rw [hL, hR, cornerSubNonUnitalHom_lift M hp hq hpq y]
  · change ‖compressOp q.val (liftCornerOp p.val y.val)‖ ≤ ‖y.val‖
    exact (norm_compressOp_le _ _).trans (norm_liftCornerOp_le _ _)

private noncomputable def compressCornerLin {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P) :
    Mw →ₗ[ℂ] cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP) where
  toFun x := ⟨compressOp P.val x.val,
    compressOp_mem_cornerVonNeumannAlgebra P.property _ x.property⟩
  map_add' x y := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  map_smul' c x := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_smul]

private lemma compressCornerLin_lift {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P) (x : Mw) :
    liftCornerOp P.val (compressCornerLin hP x).val = P.val * x.val * P.val :=
  liftCornerOp_compressOp (isStarProjection_coe hP) x.val

private lemma compressCornerLin_mul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P) {x y : Mw} (hx : P * x * P = x) (hy : P * y * P = y) :
    compressCornerLin hP (x * y) = compressCornerLin hP x * compressCornerLin hP y := by
  apply Subtype.ext
  apply Function.LeftInverse.injective (compressOp_liftCornerOp P.val)
  have hPP : P.val * P.val = P.val := by
    rw [← MulMemClass.coe_mul]; exact congrArg Subtype.val hP.isIdempotentElem.eq
  have hx' : P.val * x.val * P.val = x.val := congrArg Subtype.val hx
  have hy' : P.val * y.val * P.val = y.val := congrArg Subtype.val hy
  have hPx : P.val * x.val = x.val := by
    calc P.val * x.val = P.val * (P.val * x.val * P.val) := by rw [hx']
      _ = (P.val * P.val) * x.val * P.val := by simp only [mul_assoc]
      _ = x.val := by rw [hPP, hx']
  have hyP : y.val * P.val = y.val := by
    calc y.val * P.val = (P.val * y.val * P.val) * P.val := by rw [hy']
      _ = P.val * y.val * (P.val * P.val) := by simp only [mul_assoc]
      _ = y.val := by rw [hPP, hy']
  have hR_coe : (compressCornerLin hP x * compressCornerLin hP y).val =
      (compressCornerLin hP x).val * (compressCornerLin hP y).val := rfl
  rw [compressCornerLin_lift hP (x * y), hR_coe, liftCornerOp_mul,
    compressCornerLin_lift hP x, compressCornerLin_lift hP y, hx', hy', MulMemClass.coe_mul]
  calc P.val * (x.val * y.val) * P.val
      = (P.val * x.val) * (y.val * P.val) := by simp only [mul_assoc]
    _ = x.val * y.val := by rw [hPx, hyP]

private lemma compressCornerLin_conj_nonneg {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P) (u : Mw) {x : Mw} (hx : 0 ≤ x) :
    0 ≤ compressCornerLin hP (u * x * star u) := by
  have h1 : 0 ≤ u * x * star u := star_right_conjugate_nonneg hx u
  have h1' : (0 : K →L[ℂ] K) ≤ (u * x * star u).val := by
    simpa only [ZeroMemClass.coe_zero] using Subtype.coe_le_coe.mpr h1
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at h1'
  refine Subtype.coe_le_coe.mp ?_
  rw [ZeroMemClass.coe_zero, ContinuousLinearMap.nonneg_iff_isPositive,
    ContinuousLinearMap.isPositive_iff]
  refine ⟨fun ξ η ↦ ?_, fun ξ ↦ ?_⟩
  · simpa [compressCornerLin, compressOp_apply] using h1'.1 (ξ : K) (η : K)
  · simpa [compressCornerLin, compressOp_apply] using h1'.2 (ξ : K)

private noncomputable def finiteSubequivRawTrace {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P)
    (τP : cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP) →ₚ[ℂ] ℂ)
    {J : Type*} [Fintype J] (u : J → Mw) : Mw →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun x ↦ ∑ j : J, τP (compressCornerLin hP (u j * x * star (u j)))
      map_add' := fun x y ↦ by
        simp only [mul_add, add_mul, map_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum] }
    fun x hx ↦
      Finset.sum_nonneg fun j _ ↦ τP.map_nonneg (compressCornerLin_conj_nonneg hP (u j) hx)

private lemma finiteSubequivRawTrace_comm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P)
    {τP : cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP) →ₚ[ℂ] ℂ}
    (hτP_tr : τP.IsTracialState) {J : Type*} [Fintype J] (u : J → Mw)
    (hsum : ∑ j : J, star (u j) * u j = 1)
    (hur_proj : ∀ j, IsStarProjection (u j * star (u j)))
    (hur_le : ∀ j, StarProjection.ProjLe (u j * star (u j)) P) (a b : Mw) :
    finiteSubequivRawTrace hP τP u (a * b) = finiteSubequivRawTrace hP τP u (b * a) := by
  have hPu : ∀ j : J, P * u j = u j := fun j ↦
    partial_isom_proj_mul_eq_self (hur_proj j) (hur_le j) hP
  have huP : ∀ j : J, star (u j) * P = star (u j) := fun j ↦ by
    simpa [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star (hPu j)
  have hP_xy (x : Mw) (j l : J) : P * (u j * x * star (u l)) * P = u j * x * star (u l) := by
    calc P * (u j * x * star (u l)) * P
        = ((P * u j) * x * (star (u l) * P)) := by simp only [mul_assoc]
      _ = u j * x * star (u l) := by rw [hPu j, huP l]
  have hsplit (a b : Mw) (j : J) :
      u j * (a * b) * star (u j) = ∑ l : J, (u j * a * star (u l)) * (u l * b * star (u j)) := by
    calc u j * (a * b) * star (u j)
        = u j * a * 1 * b * star (u j) := by simp only [mul_assoc, mul_one]
      _ = u j * a * (∑ l : J, star (u l) * u l) * b * star (u j) := by rw [hsum]
      _ = ∑ l : J, (u j * a * star (u l)) * (u l * b * star (u j)) := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hterm_eq (j l : J) :
      τP (compressCornerLin hP ((u j * a * star (u l)) * (u l * b * star (u j)))) =
        τP (compressCornerLin hP ((u l * b * star (u j)) * (u j * a * star (u l)))) := by
    rw [compressCornerLin_mul hP (hP_xy a j l) (hP_xy b l j),
      compressCornerLin_mul hP (hP_xy b l j) (hP_xy a j l)]
    exact hτP_tr.map_mul_comm _ _
  have hcomp_sum (f : J → Mw) :
      compressCornerLin hP (∑ l : J, f l) = ∑ l : J, compressCornerLin hP (f l) :=
    map_sum (compressCornerLin hP) f Finset.univ
  have hτP_sum (f : J → cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP)) :
      τP (∑ l : J, f l) = ∑ l : J, τP (f l) :=
    map_sum τP.toLinearMap f Finset.univ
  change ∑ j : J, τP (compressCornerLin hP (u j * (a * b) * star (u j))) =
    ∑ l : J, τP (compressCornerLin hP (u l * (b * a) * star (u l)))
  calc ∑ j : J, τP (compressCornerLin hP (u j * (a * b) * star (u j)))
      = ∑ j : J, τP (compressCornerLin hP
          (∑ l : J, (u j * a * star (u l)) * (u l * b * star (u j)))) :=
        Finset.sum_congr rfl fun j _ ↦
          congrArg (fun x ↦ τP (compressCornerLin hP x)) (hsplit a b j)
    _ = ∑ j : J, ∑ l : J,
          τP (compressCornerLin hP ((u j * a * star (u l)) * (u l * b * star (u j)))) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hcomp_sum (fun l ↦ (u j * a * star (u l)) * (u l * b * star (u j))),
          hτP_sum
            (fun l ↦ compressCornerLin hP ((u j * a * star (u l)) * (u l * b * star (u j))))]
    _ = ∑ j : J, ∑ l : J,
          τP (compressCornerLin hP ((u l * b * star (u j)) * (u j * a * star (u l)))) :=
        Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ hterm_eq j l
    _ = ∑ l : J, ∑ j : J,
          τP (compressCornerLin hP ((u l * b * star (u j)) * (u j * a * star (u l)))) :=
        Finset.sum_comm
    _ = ∑ l : J, τP (compressCornerLin hP (u l * (b * a) * star (u l))) := by
        refine Finset.sum_congr rfl fun l _ ↦ Eq.symm ?_
        rw [congrArg (fun x ↦ τP (compressCornerLin hP x)) (hsplit b a l),
          hcomp_sum (fun j ↦ (u l * b * star (u j)) * (u j * a * star (u l))),
          hτP_sum
            (fun j ↦ compressCornerLin hP ((u l * b * star (u j)) * (u j * a * star (u l))))]

private lemma finiteSubequivRawTrace_ul {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Mw : VonNeumannAlgebra K}
    {P : Mw} (hP : IsStarProjection P)
    {τP : cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP) →ₚ[ℂ] ℂ}
    (hτP_ul : IsUltraweakNormLimit τP) {J : Type*} [Fintype J] (j₀ : J) (u : J → Mw)
    (hur_proj : ∀ j, IsStarProjection (u j * star (u j)))
    (hur_le : ∀ j, StarProjection.ProjLe (u j * star (u j)) P)
    {c : ℝ} (hc_pos : 0 < c) :
    IsUltraweakNormLimit
      (PositiveLinearMap.mk₀ ((c : ℂ) • (finiteSubequivRawTrace hP τP u).toLinearMap)
        fun x hx ↦ mul_nonneg (Complex.nonneg_iff.mpr ⟨by simp [hc_pos.le], rfl⟩)
          ((finiteSubequivRawTrace hP τP u).map_nonneg hx)) := by
  intro ε hε
  let hP' := isStarProjection_coe hP
  have hPu : ∀ j : J, P * u j = u j := fun j ↦
    partial_isom_proj_mul_eq_self (hur_proj j) (hur_le j) hP
  have huP : ∀ j : J, star (u j) * P = star (u j) := fun j ↦ by
    simpa [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star (hPu j)
  have hP_xy (x : Mw) (j : J) : P * (u j * x * star (u j)) * P = u j * x * star (u j) := by
    calc P * (u j * x * star (u j)) * P
        = ((P * u j) * x * (star (u j) * P)) := by simp only [mul_assoc]
      _ = u j * x * star (u j) := by rw [hPu j, huP j]
  let Mbound : ℝ := ∑ j : J, (‖u j‖ * ‖u j‖ + 1)
  have hMbound_pos : 0 < Mbound := by
    have h0 : 0 < ‖u j₀‖ * ‖u j₀‖ + 1 := by positivity
    have hnn : ∀ j ∈ (Finset.univ : Finset J), 0 ≤ ‖u j‖ * ‖u j‖ + 1 :=
      fun _ _ ↦ by positivity
    exact lt_of_lt_of_le h0 (Finset.single_le_sum hnn (Finset.mem_univ j₀))
  let ε' : ℝ := ε / (c * Mbound)
  have hε' : 0 < ε' := div_pos hε (mul_pos hc_pos hMbound_pos)
  obtain ⟨n, η, ξ, happrox⟩ := hτP_ul ε' hε'
  let e_idx := Fintype.equivFin (J × Fin n)
  let m : ℕ := Fintype.card (J × Fin n)
  let η' : Fin m → K := fun k ↦
    let ji := e_idx.symm k; (c : ℂ) • ((star (u ji.1)).val (η ji.2 : K))
  let ξ' : Fin m → K := fun k ↦ let ji := e_idx.symm k; (star (u ji.1)).val (ξ ji.2 : K)
  refine ⟨m, η', ξ', fun x ↦ ?_⟩
  have hinner_j (j : J) (i : Fin n) :
      ⟪(c : ℂ) • ((star (u j)).val (η i : K)), x.val ((star (u j)).val (ξ i : K))⟫_ℂ =
        (c : ℂ) * ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_ofReal]
    congr 1
    have hcomp_lift : liftCornerOp P.val (compressCornerLin hP (u j * x * star (u j))).val =
        (u j * x * star (u j)).val := by
      rw [compressCornerLin_lift hP]; exact congrArg Subtype.val (hP_xy x j)
    have hR : ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ =
        ⟪(η i : K), (u j * x * star (u j)).val (ξ i : K)⟫_ℂ := by
      rw [← hcomp_lift]
      exact corner_inner_eq_lift P.val _ (η i) (ξ i)
    have hadj : ContinuousLinearMap.adjoint (star (u j)).val = (u j).val :=
      ContinuousLinearMap.adjoint_adjoint _
    rw [hR, MulMemClass.coe_mul, MulMemClass.coe_mul]
    change ⟪(star (u j)).val (η i : K), x.val ((star (u j)).val (ξ i : K))⟫_ℂ =
      ⟪(η i : K), (u j).val (x.val ((star (u j)).val (ξ i : K)))⟫_ℂ
    rw [← hadj, ContinuousLinearMap.adjoint_inner_right]
  have hsum_vec : ∑ k : Fin m, ⟪η' k, x.val (ξ' k)⟫_ℂ =
      (c : ℂ) * ∑ j : J, ∑ i : Fin n,
        ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ := by
    have hreindex : ∑ k : Fin m, ⟪η' k, x.val (ξ' k)⟫_ℂ =
        ∑ ji : J × Fin n, ⟪η' (e_idx ji), x.val (ξ' (e_idx ji))⟫_ℂ :=
      Fintype.sum_equiv e_idx.symm _ _ fun _ ↦ by simp
    rw [hreindex, Fintype.sum_prod_type]
    simp only [η', ξ', Equiv.symm_apply_apply, hinner_j, ← Finset.mul_sum]
  change ‖(c : ℂ) * (∑ j : J, τP (compressCornerLin hP (u j * x * star (u j)))) -
    ∑ k : Fin m, ⟪η' k, x.val (ξ' k)⟫_ℂ‖ ≤ ε * ‖x‖
  rw [hsum_vec, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hc_pos.le]
  have hnorm_sum : ‖∑ j : J, (τP (compressCornerLin hP (u j * x * star (u j))) -
      ∑ i : Fin n, ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ)‖ ≤
      ε' * Mbound * ‖x‖ := by
    calc ‖∑ j : J,
            (τP (compressCornerLin hP (u j * x * star (u j))) -
              ∑ i : Fin n,
                ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ)‖
        ≤ ∑ j : J,
            ‖τP (compressCornerLin hP (u j * x * star (u j))) -
              ∑ i : Fin n,
                ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : J, ε' * ‖compressCornerLin hP (u j * x * star (u j))‖ :=
          Finset.sum_le_sum fun j _ ↦ happrox _
      _ ≤ ∑ j : J, ε' * ((‖u j‖ * ‖u j‖ + 1) * ‖x‖) := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ hε'.le
          have h1 :
              ‖compressCornerLin hP (u j * x * star (u j))‖ ≤
                ‖(u j * x * star (u j)).val‖ :=
            norm_compressOp_le _ _
          have h2 : ‖(u j * x * star (u j)).val‖ ≤ ‖u j‖ * ‖x‖ * ‖u j‖ := by
            calc ‖(u j * x * star (u j)).val‖
                ≤ ‖(u j * x).val‖ * ‖(star (u j)).val‖ := norm_mul_le _ _
              _ ≤ (‖u j‖ * ‖x‖) * ‖star (u j)‖ :=
                  mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
              _ = ‖u j‖ * ‖x‖ * ‖u j‖ := by rw [norm_star]
          exact h1.trans (h2.trans (by nlinarith [norm_nonneg x]))
      _ = ε' * Mbound * ‖x‖ := by
          dsimp only [Mbound]
          simp_rw [← mul_assoc]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc c * ‖∑ j : J, (τP (compressCornerLin hP (u j * x * star (u j))) -
          ∑ i : Fin n, ⟪η i, (compressCornerLin hP (u j * x * star (u j))).val (ξ i)⟫_ℂ)‖
      ≤ c * (ε' * Mbound * ‖x‖) := mul_le_mul_of_nonneg_left hnorm_sum hc_pos.le
    _ = ε * ‖x‖ := by
        dsimp only [ε']
        have hcM : c * Mbound ≠ 0 := (mul_pos hc_pos hMbound_pos).ne'
        field_simp [hcM]

private lemma isAFD_of_finite_subequiv_tracial_corner {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]
    {Mw : VonNeumannAlgebra K} (hMw_inj : Mw.IsInjective)
    {P : Mw} (hP : IsStarProjection P)
    {τP : cornerVonNeumannAlgebra Mw P.property (isStarProjection_coe hP) →ₚ[ℂ] ℂ}
    (hτP_tr : τP.IsTracialState) (hτP_fa : τP.IsFaithful)
    (hτP_ul : IsUltraweakNormLimit τP)
    {J : Type*} [Fintype J] (j₀ : J) (u : J → Mw)
    (hsum : ∑ j : J, star (u j) * u j = 1)
    (hur_proj : ∀ j, IsStarProjection (u j * star (u j)))
    (hur_le : ∀ j, StarProjection.ProjLe (u j * star (u j)) P)
    (hu0 : u j₀ * star (u j₀) = P) :
    Mw.IsAFD := by
  let hP' := isStarProjection_coe hP
  let MP := cornerVonNeumannAlgebra Mw P.property hP'
  have hPu : ∀ j : J, P * u j = u j := fun j ↦
    partial_isom_proj_mul_eq_self (hur_proj j) (hur_le j) hP
  have huP : ∀ j : J, star (u j) * P = star (u j) := fun j ↦ by
    simpa [star_mul, hP.isSelfAdjoint.star_eq] using congrArg star (hPu j)
  have hP_xy (x : Mw) (j : J) : P * (u j * x * star (u j)) * P = u j * x * star (u j) := by
    calc P * (u j * x * star (u j)) * P
        = ((P * u j) * x * (star (u j) * P)) := by simp only [mul_assoc]
      _ = u j * x * star (u j) := by rw [hPu j, huP j]
  let T : Mw →ₚ[ℂ] ℂ := finiteSubequivRawTrace hP τP u
  have hT_one_pos : 0 < (T 1).re := by
    have hterm0 : τP (compressCornerLin hP (u j₀ * (1 : Mw) * star (u j₀))) = 1 := by
      rw [mul_one, hu0]
      have hPP : P.val * P.val = P.val := by
        rw [← MulMemClass.coe_mul]; exact congrArg Subtype.val hP.isIdempotentElem.eq
      have hcomp_P : compressCornerLin hP P = 1 := Subtype.ext <| by
        apply Function.LeftInverse.injective (compressOp_liftCornerOp P.val)
        rw [compressCornerLin_lift hP P, OneMemClass.coe_one, liftCornerOp_one hP', hPP, hPP]
      rw [hcomp_P, hτP_tr.map_one]
    have hge1 : 1 ≤ (T 1).re := by
      have hnn : ∀ j ∈ (Finset.univ : Finset J),
          0 ≤ (τP (compressCornerLin hP (u j * (1 : Mw) * star (u j)))).re := fun j _ ↦
        (Complex.le_def.mp (τP.map_nonneg (compressCornerLin_conj_nonneg hP (u j) zero_le_one))).1
      have hre : (T 1).re =
          ∑ j : J, (τP (compressCornerLin hP (u j * (1 : Mw) * star (u j)))).re := by
        change (∑ j : J, τP (compressCornerLin hP (u j * (1 : Mw) * star (u j)))).re = _
        rw [Complex.re_sum]
      rw [hre]
      calc (1 : ℝ) = (τP (compressCornerLin hP (u j₀ * (1 : Mw) * star (u j₀)))).re := by
            rw [hterm0, Complex.one_re]
        _ ≤ ∑ j : J, (τP (compressCornerLin hP (u j * (1 : Mw) * star (u j)))).re :=
            Finset.single_le_sum hnn (Finset.mem_univ j₀)
    linarith
  have hT_one_im : (T 1).im = 0 := (Complex.le_def.mp (T.map_nonneg zero_le_one)).2.symm
  let c : ℝ := (T 1).re⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hT_one_pos
  let τ : Mw →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀ ((c : ℂ) • T.toLinearMap) fun x hx ↦
      mul_nonneg (Complex.nonneg_iff.mpr ⟨by simp [hc_pos.le], rfl⟩) (T.map_nonneg hx)
  have hτ_tr : τ.IsTracialState := by
    refine ⟨?_, fun a b ↦ ?_⟩
    · change (c : ℂ) * T 1 = 1
      have hT1_eq : T 1 = ((T 1).re : ℂ) := Complex.ext rfl hT_one_im
      conv_lhs => rhs; rw [hT1_eq]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hT_one_pos.ne', Complex.ofReal_one]
    · change (c : ℂ) * T (a * b) = (c : ℂ) * T (b * a)
      rw [finiteSubequivRawTrace_comm hP hτP_tr u hsum hur_proj hur_le]
  have hτ_fa : τ.IsFaithful := fun x hx ↦ by
    have hT0 : T (star x * x) = 0 := by
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      change (c : ℂ) * T (star x * x) = 0 at hx
      exact (mul_eq_zero.mp hx).resolve_left hc0
    have hT_re0 :
        ∑ j : J, (τP (compressCornerLin hP (u j * (star x * x) * star (u j)))).re = 0 := by
      have hT0_re : (T (star x * x)).re = 0 := congrArg Complex.re hT0
      change (∑ j : J, τP (compressCornerLin hP (u j * (star x * x) * star (u j)))).re = 0
        at hT0_re
      rwa [← Complex.re_sum]
    have hterm_re0 : ∀ j : J,
        (τP (compressCornerLin hP (u j * (star x * x) * star (u j)))).re = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        (Complex.le_def.mp (τP.map_nonneg
          (compressCornerLin_conj_nonneg hP (u l) (star_mul_self_nonneg x)))).1).mp
        hT_re0 j (Finset.mem_univ j)
    have hterm0 : ∀ j : J, τP (compressCornerLin hP (u j * (star x * x) * star (u j))) = 0 :=
      fun j ↦ Complex.ext (hterm_re0 j)
        (Complex.le_def.mp (τP.map_nonneg
          (compressCornerLin_conj_nonneg hP (u j) (star_mul_self_nonneg x)))).2.symm
    have hxu_0 : ∀ j : J, x * star (u j) = 0 := fun j ↦ by
      let z : MP := compressCornerLin hP (u j * (star x * x) * star (u j))
      have hz_nn : 0 ≤ z := compressCornerLin_conj_nonneg hP (u j) (star_mul_self_nonneg x)
      let r : MP := CFC.sqrt z
      have hr_sa : star r = r := (CFC.sqrt_nonneg z).isSelfAdjoint.star_eq
      have hr_sq : r * r = z := CFC.sqrt_mul_sqrt_self z hz_nn
      have hr_0 : r = 0 := hτP_fa r (by rw [hr_sa, hr_sq]; exact hterm0 j)
      have hz_0 : z = 0 := by rw [← hr_sq, hr_0, zero_mul]
      have hlift_0 : u j * (star x * x) * star (u j) = 0 := by
        have hlift := congrArg (fun a : MP ↦ liftCornerOp P.val a.val) hz_0
        rw [compressCornerLin_lift hP, ZeroMemClass.coe_zero, liftCornerOp_zero] at hlift
        exact Subtype.ext <| by
          calc (u j * (star x * x) * star (u j)).val
              = (P * (u j * (star x * x) * star (u j)) * P).val := by
                rw [hP_xy (star x * x) j]
            _ = 0 := hlift
      have hstar_0 : star (x * star (u j)) * (x * star (u j)) = 0 := by
        simpa [star_mul, star_star, mul_assoc] using hlift_0
      exact star_mul_self_eq_zero.mp hstar_0
    calc x = x * 1 := (mul_one x).symm
      _ = x * ∑ j : J, star (u j) * u j := by rw [hsum]
      _ = ∑ j : J, (x * star (u j)) * u j := by simp only [Finset.mul_sum, mul_assoc]
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hxu_0 j, zero_mul]
  exact IsAFD.of_finite_tracial hMw_inj hτ_tr hτ_fa
    (finiteSubequivRawTrace_ul hP hτP_ul j₀ u hur_proj hur_le hc_pos)

private lemma zorn_max_equiv_family [SeparableSpace H] (M : VonNeumannAlgebra H)
    {q₀ : M} (hq₀_proj : IsStarProjection q₀) (hq₀0 : q₀ ≠ 0) :
    ∃ S : Set M,
      q₀ ∈ S ∧
      (∀ e
        ∈ S,
        IsStarProjection
        e ∧ StarProjection.ProjLe e (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
        StarProjection.MurrayVonNeumannEquiv e q₀) ∧
      (S.Pairwise fun a b ↦ a * b = 0) ∧
      S.Countable ∧
      (∀ r
        : M,
        IsStarProjection
        r → StarProjection.ProjLe r (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) →
        StarProjection.MurrayVonNeumannEquiv r q₀ → (∀ e ∈ S, r * e = 0) → r = 0) := by
  let c₀ : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
  let P : Set (Set M) := {S |
    q₀ ∈ S ∧
    (∀ e ∈ S, IsStarProjection e ∧ StarProjection.ProjLe e c₀ ∧
      StarProjection.MurrayVonNeumannEquiv e q₀) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  have hP0 : {q₀} ∈ P := ⟨Set.mem_singleton q₀, by
    rintro e rfl
    exact ⟨hq₀_proj, projLe_centralSupport M hq₀_proj,
      StarProjection.murrayVonNeumannEquiv_refl hq₀_proj⟩,
    Set.pairwise_singleton _ _⟩
  obtain ⟨S, -, hSmax⟩ := zorn_subset_nonempty P (fun c hc hch hcn ↦
    ⟨⋃₀ c, ⟨let ⟨T, hT⟩ := hcn; Set.mem_sUnion_of_mem (hc hT).1 hT,
      fun e ⟨T, hTc, heT⟩ ↦ (hc hTc).2.1 e heT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2.2 (h ha) hb hne) (fun h ↦ (hc hT₁).2.2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩) {q₀} hP0
  have hSP : S ∈ P := hSmax.1
  have hS_cnt : S.Countable :=
    countable_orthog_projections_of_separableSpace (fun e he ↦
      ⟨(hSP.2.1 e he).1, fun h0 ↦ hq₀0 <| by
        obtain ⟨v, hv1, hv2⟩ := (hSP.2.1 e he).2.2
        have hv0 : v = 0 := star_mul_self_eq_zero.mp (hv1.trans h0)
        rw [← hv2, hv0, zero_mul]⟩) hSP.2.2
  refine ⟨S, hSP.1, hSP.2.1, hSP.2.2, hS_cnt, fun r hr hr_le hr_eq hr_orth ↦ ?_⟩
  by_contra hr_ne
  have hr_not_mem : r ∉ S := fun hrS ↦ hr_ne <| by
    have h1 := hr_orth r hrS
    rwa [hr.isIdempotentElem.eq] at h1
  have hS'_mem : insert r S ∈ P := by
    refine ⟨Set.mem_insert_of_mem r hSP.1, ?_, ?_⟩
    · rintro e (rfl | heS)
      · exact ⟨hr, hr_le, hr_eq⟩
      · exact hSP.2.1 e heS
    · intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hr_orth b hb
      · exact StarProjection.mul_eq_zero_symm_of_isStarProjection
          hr (hSP.2.1 a ha).1 (hr_orth a ha)
      · exact hSP.2.2 ha hb hab
  exact hr_not_mem (hSmax.2 hS'_mem (Set.subset_insert r S) (Set.mem_insert r S))

private lemma central_corner_w_data (M : VonNeumannAlgebra H) {q₀ : M}
    (hq₀_proj : IsStarProjection q₀) (hq₀0 : q₀ ≠ 0)
    {S : Set M}
    (hS_prop : ∀ e ∈ S,
      IsStarProjection
        e ∧ StarProjection.ProjLe e (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
        StarProjection.MurrayVonNeumannEquiv e q₀)
    (hS_max : ∀ r : M, IsStarProjection r → StarProjection.ProjLe r
      (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀) →
      StarProjection.MurrayVonNeumannEquiv r q₀ → (∀ e ∈ S, r * e = 0) → r = 0) :
    let c₀ := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
    let PS := projSupFamily (fun x : S ↦ x.val)
    let rem := c₀ - PS
    ∃ z₁ : M,
      StarProjection.IsCentralStarProjection z₁ ∧
      StarProjection.IsCentralStarProjection (z₁ * c₀) ∧
      StarProjection.ProjLe (z₁ * c₀) c₀ ∧
      z₁ * c₀ ≠ 0 ∧
      StarProjection.MurrayVonNeumannSubequiv ((z₁ * c₀) * rem) ((z₁ * c₀) * q₀) := by
  let c₀ : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
  have hc₀ : StarProjection.IsCentralStarProjection c₀ :=
    isCentralStarProjection_centralSupport M q₀
  have hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_prop x.val x.property).1
  let PS : M := projSupFamily (fun x : S ↦ x.val)
  have hPS_proj : IsStarProjection PS := isStarProjection_projSupFamily _
  have hPS_le : StarProjection.ProjLe PS c₀ :=
    projSupFamily_projLe hS_proj hc₀.isStarProjection fun x ↦ (hS_prop x.val x.property).2.1
  let rem : M := c₀ - PS
  have hrem_proj : IsStarProjection rem :=
    hPS_le.isStarProjection_sub hPS_proj hc₀.isStarProjection
  have hrem_le : StarProjection.ProjLe rem c₀ := by
    rw [StarProjection.projLe_iff]; dsimp only [rem]
    rw [sub_mul, hc₀.isStarProjection.isIdempotentElem.eq, hPS_le.mul_eq]
  obtain ⟨z₁, hz₁, hsub1, hsub2⟩ := generalized_projection_comparison M hrem_proj hq₀_proj
  let w : M := z₁ * c₀
  have hw_cent : StarProjection.IsCentralStarProjection w :=
    ⟨⟨by dsimp only [w]
         rw [IsIdempotentElem, mul_assoc z₁ c₀ (z₁ * c₀), ← mul_assoc c₀ z₁ c₀,
           hz₁.mul_comm c₀, mul_assoc z₁ c₀ c₀,
           hc₀.isStarProjection.isIdempotentElem.eq,
           ← mul_assoc z₁ z₁ c₀, hz₁.isStarProjection.isIdempotentElem.eq],
       by dsimp only [w]
          rw [IsSelfAdjoint, star_mul, hz₁.isStarProjection.isSelfAdjoint.star_eq,
            hc₀.isStarProjection.isSelfAdjoint.star_eq, hz₁.mul_comm c₀]⟩,
     fun a ↦ by
       dsimp only [w]
       rw [← mul_assoc, hz₁.mul_comm a, mul_assoc, hc₀.mul_comm a, ← mul_assoc]⟩
  have hw_le_c0 : StarProjection.ProjLe w c₀ := by
    rw [StarProjection.projLe_iff]; dsimp only [w]
    rw [mul_assoc, hc₀.isStarProjection.isIdempotentElem.eq]
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hz₁c₀ : z₁ * c₀ = 0 := hw0
    have h1z₁c₀ : (1 - z₁) * c₀ = c₀ := by rw [sub_mul, one_mul, hz₁c₀, sub_zero]
    have h1z₁_q0 : (1 - z₁) * q₀ = q₀ := by
      calc (1 - z₁) * q₀
          = (1 - z₁) * (c₀ * q₀) := by rw [mul_centralSupport_eq_self M q₀]
        _ = ((1 - z₁) * c₀) * q₀ := (mul_assoc _ _ _).symm
        _ = c₀ * q₀ := by rw [h1z₁c₀]
        _ = q₀ := mul_centralSupport_eq_self M q₀
    have h1z₁_rem : (1 - z₁) * rem = rem := by
      calc (1 - z₁) * rem = (1 - z₁) * (c₀ * rem) := by
            rw [hrem_le.mul_eq_right hrem_proj hc₀.isStarProjection]
        _ = ((1 - z₁) * c₀) * rem := (mul_assoc _ _ _).symm
        _ = c₀ * rem := by rw [h1z₁c₀]
        _ = rem := hrem_le.mul_eq_right hrem_proj hc₀.isStarProjection
    rw [h1z₁_q0, h1z₁_rem] at hsub2
    obtain ⟨r, hr, hr_le_rem, hq0_r⟩ := hsub2
    have hrem_orth : ∀ e ∈ S, rem * e = 0 := fun e heS ↦ by
      have he_proj := (hS_prop e heS).1
      have he_le_c₀ := (hS_prop e heS).2.1
      have he_le_PS : StarProjection.ProjLe e PS :=
        projLe_projSupFamily (fun x : S ↦ x.val) hS_proj ⟨e, heS⟩
      dsimp only [rem]
      rw [sub_mul, he_le_c₀.mul_eq_right he_proj hc₀.isStarProjection,
        he_le_PS.mul_eq_right he_proj hPS_proj, sub_self]
    have hr_orth : ∀ e ∈ S, r * e = 0 := fun e heS ↦ by
      calc r * e = (r * rem) * e := by rw [hr_le_rem.mul_eq]
        _ = r * (rem * e) := mul_assoc _ _ _
        _ = 0 := by rw [hrem_orth e heS, mul_zero]
    have hr_ne : r ≠ 0 := fun hr0 ↦ hq₀0 <| by
      obtain ⟨v, hv1, hv2⟩ := hq0_r
      have hv0 : v = 0 := star_eq_zero.mp (star_mul_self_eq_zero.mp (by
        simpa [star_star] using hv2.trans hr0))
      rw [← hv1, hv0, star_zero, zero_mul]
    exact hr_ne (hS_max r hr (hr_le_rem.trans hrem_le) hq0_r.symm hr_orth)
  have hsub1_w : StarProjection.MurrayVonNeumannSubequiv (w * rem) (w * q₀) := by
    obtain ⟨r, hr, hr_le, ⟨v, hv1, hv2⟩⟩ := hsub1
    have hw_z1 : w * z₁ = w := by
      dsimp only [w]
      rw [mul_assoc, hz₁.mul_comm c₀, ← mul_assoc, hz₁.isStarProjection.isIdempotentElem.eq]
    refine ⟨w * r, (corner_mul_subequiv_self hr hw_cent).1, ?_, ⟨w * v, ?_, ?_⟩⟩
    · calc (w * r) * (w * q₀)
          = w * (r * (w * q₀)) := mul_assoc _ _ _
        _ = w * (r * ((w * z₁) * q₀)) := by rw [hw_z1]
        _ = w * (r * (w * (z₁ * q₀))) := by rw [mul_assoc w z₁ q₀]
        _ = w * ((r * w) * (z₁ * q₀)) := by rw [← mul_assoc r w (z₁ * q₀)]
        _ = w * ((w * r) * (z₁ * q₀)) := by rw [hw_cent.mul_comm r]
        _ = (w * w) * (r * (z₁ * q₀)) := by simp only [mul_assoc]
        _ = w * r := by rw [hw_cent.isStarProjection.isIdempotentElem.eq, hr_le.mul_eq]
    · calc star (w * v) * (w * v)
          = (star v * star w) * (w * v) := by rw [star_mul]
        _ = star v * (w * w) * v := by
            rw [hw_cent.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
        _ = w * (star v * v) := by
            rw [hw_cent.isStarProjection.isIdempotentElem.eq,
              hw_cent.mul_comm (star v), mul_assoc]
        _ = z₁ * c₀ * (z₁ * rem) := by rw [hv1]
        _ = (z₁ * z₁) * c₀ * rem := by
            rw [← mul_assoc (z₁ * c₀) z₁ rem, mul_assoc z₁ c₀ z₁,
              ← hc₀.mul_comm z₁, ← mul_assoc]
        _ = w * rem := by rw [hz₁.isStarProjection.isIdempotentElem.eq]
    · calc (w * v) * star (w * v)
          = w * (v * star v * w) := by
            rw [star_mul, hw_cent.isStarProjection.isSelfAdjoint.star_eq,
              mul_assoc w v, ← mul_assoc v (star v) w]
        _ = (w * w) * (v * star v) := by
            rw [hw_cent.mul_comm (v * star v), ← mul_assoc]
        _ = w * r := by rw [hw_cent.isStarProjection.isIdempotentElem.eq, hv2]
  exact ⟨z₁, hz₁, hw_cent, hw_le_c0, hw_ne, hsub1_w⟩

private lemma central_corner_afd_infinite [SeparableSpace H] {M : VonNeumannAlgebra H}
    {q₀ w : M} (hq₀_proj : IsStarProjection q₀)
    (hw_cent : StarProjection.IsCentralStarProjection w)
    {S : Set M} [Countable S] [Infinite S] (hq₀_mem : q₀ ∈ S)
    (hS_prop : ∀ e ∈ S,
      IsStarProjection
        e ∧ StarProjection.ProjLe e (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
        StarProjection.MurrayVonNeumannEquiv e q₀)
    (hS_orth : S.Pairwise fun a b ↦ a * b = 0)
    (hφ_c0
      : centralProjStarAlgHom
      M hw_cent (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀) = 1)
    (hφ_w_mul : ∀ a : M, centralProjStarAlgHom M hw_cent (w * a) =
      centralProjStarAlgHom M hw_cent a)
    (hsub1_w : StarProjection.MurrayVonNeumannSubequiv
      (w * (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀ - projSupFamily
        (fun x : S ↦ x.val))) (w * q₀))
    {P0 : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_cent.isStarProjection)}
    (hP0_proj : IsStarProjection P0)
    (hP0_eq : centralProjStarAlgHom M hw_cent q₀ = P0)
    (hP0_afd : (cornerVonNeumannAlgebra
      (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_cent.isStarProjection))
      P0.property (isStarProjection_coe hP0_proj)).IsAFD) :
    (cornerVonNeumannAlgebra M w.property
      (isStarProjection_coe hw_cent.isStarProjection)).IsAFD := by
  classical
  let hc₀ := isCentralStarProjection_centralSupport M q₀
  let hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_prop x.val x.property).1
  let PS : M := projSupFamily (fun x : S ↦ x.val)
  have hPS_proj : IsStarProjection PS := isStarProjection_projSupFamily _
  have
    hPS_le
    : StarProjection.ProjLe PS (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀)
    :=
    projSupFamily_projLe hS_proj hc₀.isStarProjection fun x ↦ (hS_prop x.val x.property).2.1
  let rem : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀ - PS
  have hrem_proj : IsStarProjection rem :=
    hPS_le.isStarProjection_sub hPS_proj hc₀.isStarProjection
  let φ := centralProjStarAlgHom M hw_cent
  let φn := φ.toNonUnitalStarAlgHom
  let hw' := isStarProjection_coe hw_cent.isStarProjection
  let Mw := cornerVonNeumannAlgebra M w.property hw'
  have _ : SeparableSpace (cornerSubspace w.val) := separableSpace_cornerSubspace w.val
  have hS_w_proj : ∀ x : S, IsStarProjection (w * x.val) := fun x ↦
    (corner_mul_subequiv_self (hS_proj x) hw_cent).1
  have hS_w_le : ∀ x : S, StarProjection.ProjLe (w * x.val) w := fun x ↦
    (corner_mul_subequiv_self (hS_proj x) hw_cent).2.1
  have hφ_PS : φ PS = projSupFamily (fun x : S ↦ φ x.val) := by
    calc φ PS = φ (w * PS) := (hφ_w_mul PS).symm
      _ = φ (projSupFamily (fun x : S ↦ w * x.val)) := by
          rw [central_proj_mul_projSupFamily hw_cent (fun x : S ↦ x.val) hS_proj]
      _ = projSupFamily (fun x : S ↦ φ (w * x.val)) :=
          centralProjStarAlgHom_projSupFamily hw_cent _ hS_w_proj hS_w_le
      _ = projSupFamily (fun x : S ↦ φ x.val) := by
          congr 1; funext x; exact hφ_w_mul x.val
  have hφ_sum_one : φ rem + projSupFamily (fun x : S ↦ φ x.val) = 1 := by
    have hadd : φ rem + φ PS = φ (rem + PS) := (φ.map_add' rem PS).symm
    rw [← hφ_PS, hadd, sub_add_cancel]
    exact hφ_c0
  have hrem_orth_S : ∀ x : S, rem * x.val = 0 := fun x ↦ by
    have he_le_PS : StarProjection.ProjLe x.val PS :=
      projLe_projSupFamily (fun y : S ↦ y.val) hS_proj x
    dsimp only [rem]
    rw [sub_mul, (hS_prop x.val x.property).2.1.mul_eq_right (hS_proj x) hc₀.isStarProjection,
      he_le_PS.mul_eq_right (hS_proj x) hPS_proj, sub_self]
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat S
  obtain ⟨g, hg_bij⟩ :=
    Function.Embedding.schroeder_bernstein (Infinite.natEmbedding S).injective hf
  let eqv0 : ℕ ≃ S := Equiv.ofBijective g hg_bij
  let eqv : ℕ ≃ S := eqv0.trans (Equiv.swap (eqv0 0) ⟨q₀, hq₀_mem⟩)
  have heqv0 : (eqv 0).val = q₀ := by simp [eqv]
  let q : ℕ → Mw := fun n ↦ φ (eqv n).val
  have hq_proj : ∀ n, IsStarProjection (q n) := fun n ↦ (hS_proj (eqv n)).map φ
  have hq_orth : ∀ i j, i ≠ j → q i * q j = 0 := fun i j hij ↦ by
    change φn (eqv i).val * φn (eqv j).val = 0
    rw [← nu_map_mul φn,
      hS_orth (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective (Subtype.ext h))),
      nu_map_zero φn]
  have hq0_eq_P0 : q 0 = P0 := by dsimp only [q]; rw [heqv0, hP0_eq]
  have hq_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv (q n) (q 0) := fun n ↦ by
    dsimp only [q]
    exact (starAlgHom_murrayVonNeumannEquiv φ (hS_prop (eqv n).val (eqv n).property).2.2).trans
      (hq_proj n) (hq₀_proj.map φ) (hq_proj 0)
      (starAlgHom_murrayVonNeumannEquiv φ (hS_prop (eqv 0).val (eqv 0).property).2.2).symm
  have hPS_eq : projSupFamily q = projSupFamily (fun x : S ↦ φ x.val) := by
    refine (projSupFamily_projLe hq_proj (isStarProjection_projSupFamily _) fun n ↦
      projLe_projSupFamily (fun x : S ↦ φ x.val) (fun x ↦ (hS_proj x).map φ) (eqv n)).antisymm
      (isStarProjection_projSupFamily q) (isStarProjection_projSupFamily _) ?_
    refine projSupFamily_projLe (fun x ↦ (hS_proj x).map φ) (isStarProjection_projSupFamily q)
      fun x ↦ ?_
    have hx : φ x.val = q (eqv.symm x) := by simp [q]
    rw [hx]
    exact projLe_projSupFamily q hq_proj (eqv.symm x)
  have hsum_one : φ rem + projSupFamily q = 1 := by rwa [hPS_eq]
  have hrem_sub : StarProjection.MurrayVonNeumannSubequiv (φ rem) (q 0) := by
    have h1 : StarProjection.MurrayVonNeumannSubequiv (φ rem) (φ q₀) := by
      rw [← hφ_w_mul rem, ← hφ_w_mul q₀]
      exact starAlgHom_murrayVonNeumannSubequiv φ hsub1_w
    exact h1.trans (hrem_proj.map φ) (hq₀_proj.map φ)
      ((starAlgHom_murrayVonNeumannEquiv φ
        (hS_prop (eqv 0).val (eqv 0).property).2.2).symm.murrayVonNeumannSubequiv (hq_proj 0))
  have hq0_afd :
      (cornerVonNeumannAlgebra Mw (q 0).property (isStarProjection_coe (hq_proj 0))).IsAFD := by
    have hstep : ∀ (r : Mw) (hr : IsStarProjection r), r = P0 →
        (cornerVonNeumannAlgebra Mw r.property (isStarProjection_coe hr)).IsAFD := by
      rintro r hr rfl; exact hP0_afd
    exact hstep (q 0) (hq_proj 0) hq0_eq_P0
  exact isAFD_of_infinite_equiv_family hq_proj hq_orth hq_eq
    (hrem_proj.map φ) (fun n ↦ by
      change φn rem * φn (eqv n).val = 0
      rw [← nu_map_mul φn, hrem_orth_S (eqv n), nu_map_zero φn])
    hsum_one hrem_sub hq0_afd

private lemma pullback_corner_trace
    {Kp0 Kq : Type*} [NormedAddCommGroup Kp0] [InnerProductSpace ℂ Kp0] [CompleteSpace Kp0]
    [NormedAddCommGroup Kq] [InnerProductSpace ℂ Kq] [CompleteSpace Kq]
    {MP0 : VonNeumannAlgebra Kp0} {Mwq0 : VonNeumannAlgebra Kq}
    (eP0 : Mwq0 ≃⋆ₐ[ℂ] MP0)
    (τwq0 : Mwq0 →ₚ[ℂ] ℂ) (hτwq0_tr : τwq0.IsTracialState) (hτwq0_fa : τwq0.IsFaithful)
    (hτwq0_ul : IsUltraweakNormLimit τwq0) (T : Kq → Kp0)
    (hT_inner : ∀ (y : MP0) (u v : Kq), ⟪T u, y.val (T v)⟫_ℂ = ⟪u, (eP0.symm y).val v⟫_ℂ)
    (hT_norm : ∀ y : MP0, ‖eP0.symm y‖ ≤ ‖y‖) :
    ∃ τP0 : MP0 →ₚ[ℂ] ℂ, τP0.IsTracialState ∧ τP0.IsFaithful ∧ IsUltraweakNormLimit τP0 := by
  let eP0n := eP0.symm.toStarAlgHom.toNonUnitalStarAlgHom
  let τP0 := scaledPullbackState τwq0 eP0n zero_le_one
  refine ⟨τP0, ⟨?_, fun x y ↦ ?_⟩, fun x hx ↦ ?_,
    isUltraweakNormLimit_scaledPullbackState_pos hτwq0_ul eP0n zero_lt_one T hT_inner hT_norm⟩
  · rw [scaledPullbackState_apply, Complex.ofReal_one, one_mul]
    change τwq0 (eP0.symm 1) = 1
    have h1 : eP0.symm 1 = 1 := by simp
    rw [h1, hτwq0_tr.map_one]
  · rw [scaledPullbackState_apply, scaledPullbackState_apply, Complex.ofReal_one,
      one_mul, one_mul]
    change τwq0 (eP0n (x * y)) = τwq0 (eP0n (y * x))
    rw [nu_map_mul eP0n, hτwq0_tr.map_mul_comm, ← nu_map_mul eP0n]
  · rw [scaledPullbackState_apply, Complex.ofReal_one, one_mul] at hx
    change τwq0 (eP0n (star x * x)) = 0 at hx
    rw [nu_map_mul eP0n, nu_map_star eP0n] at hx
    exact eP0.symm.injective ((hτwq0_fa _ hx).trans (map_zero eP0n).symm)

private lemma cornerSubEquiv_inner_norm (M : VonNeumannAlgebra H) {w wq0 : M}
    (hw_proj : IsStarProjection w) (hwq0_proj : IsStarProjection wq0)
    (hwq0_le_w : StarProjection.ProjLe wq0 w)
    (P0 : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_proj))
    (hP0_proj : IsStarProjection P0) (hP0_lift : liftCornerOp w.val P0.val = wq0.val) :
    let eP0 := cornerSubEquivAux M hw_proj hwq0_proj hwq0_le_w P0 hP0_proj hP0_lift
    let Pw : H →L[ℂ] cornerSubspace w.val := (cornerSubspace w.val).orthogonalProjectionOnto
    let PP0 : cornerSubspace w.val →L[ℂ] cornerSubspace P0.val :=
      (cornerSubspace P0.val).orthogonalProjectionOnto
    let T : cornerSubspace wq0.val → cornerSubspace P0.val := fun u ↦ PP0 (Pw (u : H))
    (∀ (y : cornerVonNeumannAlgebra
        (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_proj))
        P0.property (isStarProjection_coe hP0_proj)) (u v : cornerSubspace wq0.val),
      ⟪T u, y.val (T v)⟫_ℂ = ⟪u, (eP0.symm y).val v⟫_ℂ) ∧
    (∀ y : cornerVonNeumannAlgebra
        (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw_proj))
        P0.property (isStarProjection_coe hP0_proj),
      ‖eP0.symm y‖ ≤ ‖y‖) := by
  intro eP0 Pw PP0 T
  refine ⟨fun y u v ↦ ?_, fun y ↦ ?_⟩
  · have he : eP0.symm y = cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y := rfl
    rw [he]
    have hL1 : ⟪PP0 (Pw (u : H)), y.val (PP0 (Pw (v : H)))⟫_ℂ =
        ⟪Pw (u : H), (liftCornerOp P0.val y.val) (Pw (v : H))⟫_ℂ :=
      corner_proj_inner_eq_lift P0.val y.val (Pw (u : H)) (Pw (v : H))
    have hL2 : ⟪Pw (u : H), (liftCornerOp P0.val y.val) (Pw (v : H))⟫_ℂ =
        ⟪(u : H), (liftCornerOp w.val (liftCornerOp P0.val y.val)) (v : H)⟫_ℂ :=
      corner_proj_inner_eq_lift w.val (liftCornerOp P0.val y.val) (u : H) (v : H)
    have hR : ⟪u, (cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val v⟫_ℂ =
        ⟪(u : H), (liftCornerOp wq0.val
          (cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val) (v : H)⟫_ℂ :=
      corner_inner_eq_lift wq0.val _ u v
    have hlift := cornerSubBwd_lift M hw_proj hwq0_proj P0 hP0_proj hP0_lift y
    calc ⟪T u, y.val (T v)⟫_ℂ
        = ⟪(u : H), (liftCornerOp w.val (liftCornerOp P0.val y.val)) (v : H)⟫_ℂ := hL1.trans hL2
      _ = ⟪(u : H), (liftCornerOp wq0.val
            (cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val) (v : H)⟫_ℂ :=
          congrArg (fun op : H →L[ℂ] H ↦ ⟪(u : H), op (v : H)⟫_ℂ) hlift.symm
      _ = ⟪u, (cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val v⟫_ℂ := hR.symm
  · change ‖(cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val‖ ≤ ‖y.val‖
    have h1 : ‖(cornerSubBwd M hw_proj hwq0_proj P0 hP0_proj y).val‖ ≤
        ‖liftCornerOp w.val (liftCornerOp P0.val y.val)‖ := by
      change ‖compressOp wq0.val (liftCornerOp w.val (liftCornerOp P0.val y.val))‖ ≤ _
      exact norm_compressOp_le _ _
    have h2 : ‖liftCornerOp w.val (liftCornerOp P0.val y.val)‖ ≤ ‖y.val‖ :=
      (norm_liftCornerOp_le _ _).trans (norm_liftCornerOp_le _ _)
    exact h1.trans h2

private lemma central_corner_afd_finite {M : VonNeumannAlgebra H}
    {Kw : Type*} [NormedAddCommGroup Kw] [InnerProductSpace ℂ Kw] [CompleteSpace Kw]
    [SeparableSpace Kw] {Mw : VonNeumannAlgebra Kw}
    (φ : M →⋆ₐ[ℂ] Mw) {q₀ w : M}
    {S : Set M} [Finite S] (hq₀_mem : q₀ ∈ S)
    (hS_prop : ∀ e ∈ S,
      IsStarProjection
        e ∧ StarProjection.ProjLe e (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport
        M q₀) ∧
        StarProjection.MurrayVonNeumannEquiv e q₀)
    (hS_orth : S.Pairwise fun a b ↦ a * b = 0)
    (hφ_c0 : φ (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀) = 1)
      (hφ_w_mul : ∀ a : M, φ (w * a) = φ a)
    (hsub1_w : StarProjection.MurrayVonNeumannSubequiv
      (w * (PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀ - projSupFamily
        (fun x : S ↦ x.val))) (w * q₀))
    (hMw_inj : Mw.IsInjective) {P0 : Mw} (hP0_proj : IsStarProjection P0) (hP0_eq : φ q₀ = P0)
    (τP0 : cornerVonNeumannAlgebra Mw P0.property (isStarProjection_coe hP0_proj) →ₚ[ℂ] ℂ)
    (hτP0_tr : τP0.IsTracialState) (hτP0_fa : τP0.IsFaithful)
    (hτP0_ul : IsUltraweakNormLimit τP0) :
    Mw.IsAFD := by
  classical
  let hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_prop x.val x.property).1
  let PS : M := projSupFamily (fun x : S ↦ x.val)
  have hPS_proj : IsStarProjection PS := isStarProjection_projSupFamily _
  let rem : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀ - PS
  let φn := φ.toNonUnitalStarAlgHom
  let _ : Fintype S := Fintype.ofFinite S
  let k : ℕ := Fintype.card S
  have hk_pos : 0 < k := Fintype.card_pos_iff.mpr ⟨⟨q₀, hq₀_mem⟩⟩
  let eqv : Fin k ≃ S := (Fintype.equivFin S).symm
  have hPS_sum : PS = ∑ i : Fin k, (eqv i).val := by
    have hsum_proj : IsStarProjection (∑ i : Fin k, (eqv i).val) :=
      isStarProjection_finset_sum Finset.univ (fun i ↦ (eqv i).val)
        (fun i _ ↦ hS_proj (eqv i)) fun i _ j _ hij ↦
        hS_orth (eqv i).property (eqv j).property (fun h ↦ hij (eqv.injective (Subtype.ext h)))
    refine (projSupFamily_projLe hS_proj hsum_proj fun x ↦ ?_).antisymm
      hPS_proj hsum_proj ?_
    · rw [StarProjection.projLe_iff, Finset.mul_sum, Finset.sum_eq_single (eqv.symm x)]
      · simp [(hS_proj x).isIdempotentElem.eq]
      · intro j _ hjx
        exact hS_orth x.property (eqv j).property
          fun h ↦ hjx (eqv.symm_apply_eq.mpr (Subtype.ext h)).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hle_i : ∀ i : Fin k, StarProjection.ProjLe (eqv i).val PS := fun i ↦
        projLe_projSupFamily (fun x : S ↦ x.val) hS_proj (eqv i)
      rw [StarProjection.projLe_iff, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hle_i i).mul_eq
  have
    hc0_eq
    : rem
    + ∑ i : Fin k, (eqv i).val = PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
    := by
    rw [← hPS_sum]; exact sub_add_cancel _ PS
  choose r hr_proj hr_le hv_rem using hsub1_w
  choose vr hvr1 hvr2 using hv_rem
  have he_eq : ∀ i : Fin k, ∃ v : M, star v * v = (eqv i).val ∧ v * star v = q₀ := fun i ↦
    (hS_prop (eqv i).val (eqv i).property).2.2
  choose vi hvi1 hvi2 using he_eq
  let J := Option (Fin k)
  let j₀ : J := some ⟨0, hk_pos⟩
  let u : J → Mw := fun j ↦ match j with
    | none => φ vr
    | some i => φ (vi i)
  have hsum_u : ∑ j : J, star (u j) * u j = 1 := by
    rw [Fintype.sum_option]
    have hnone : star (u none) * u none = φn rem := by
      change star (φn vr) * φn vr = φn rem
      rw [← nu_map_star φn, ← nu_map_mul φn, hvr1]
      exact hφ_w_mul rem
    have hsome : ∀ i : Fin k, star (u (some i)) * u (some i) = φn (eqv i).val := fun i ↦ by
      change star (φn (vi i)) * φn (vi i) = φn (eqv i).val
      rw [← nu_map_star φn, ← nu_map_mul φn, hvi1 i]
    have hsum_eq : φn (∑ i : Fin k, (eqv i).val) = ∑ i : Fin k, φn (eqv i).val :=
      nu_map_sum φn Finset.univ (fun i ↦ (eqv i).val)
    have hadd_eq : φn (rem + ∑ i : Fin k, (eqv i).val) = φn rem + φn (∑ i : Fin k, (eqv i).val) :=
      φn.map_add' _ _
    rw [hnone]
    simp_rw [hsome]
    rw [← hsum_eq, ← hadd_eq, hc0_eq]
    exact hφ_c0
  have hur_proj : ∀ j : J, IsStarProjection (u j * star (u j)) := by
    rintro (_ | i)
    · change IsStarProjection (φn vr * star (φn vr))
      rw [← nu_map_star φn, ← nu_map_mul φn, hvr2]; exact hr_proj.map φ
    · change IsStarProjection (φn (vi i) * star (φn (vi i)))
      rw [← nu_map_star φn, ← nu_map_mul φn, hvi2 i]
      change IsStarProjection (φ q₀); rw [hP0_eq]; exact hP0_proj
  have hur_le : ∀ j : J, StarProjection.ProjLe (u j * star (u j)) P0 := by
    rintro (_ | i)
    · change StarProjection.ProjLe (φn vr * star (φn vr)) P0
      rw [← nu_map_star φn, ← nu_map_mul φn, hvr2, StarProjection.projLe_iff]
      change φ r * P0 = φ r
      rw [← hP0_eq, ← hφ_w_mul q₀]
      change φn r * φn (w * q₀) = φn r
      rw [← nu_map_mul φn, hr_le.mul_eq]
    · change StarProjection.ProjLe (φn (vi i) * star (φn (vi i))) P0
      rw [← nu_map_star φn, ← nu_map_mul φn, hvi2 i]
      change StarProjection.ProjLe (φ q₀) P0; rw [hP0_eq]
      exact StarProjection.projLe_refl hP0_proj
  have hu0 : u j₀ * star (u j₀) = P0 := by
    change φn (vi ⟨0, hk_pos⟩) * star (φn (vi ⟨0, hk_pos⟩)) = P0
    rw [← nu_map_star φn, ← nu_map_mul φn, hvi2 ⟨0, hk_pos⟩]
    change φ q₀ = P0; rw [hP0_eq]
  exact isAFD_of_finite_subequiv_tracial_corner hMw_inj hP0_proj hτP0_tr hτP0_fa hτP0_ul
    j₀ u hsum_u hur_proj hur_le hu0

/-- If a nonzero central projection `z` in a separable injective von Neumann algebra `M`
dominates a nonzero finite faithful normal tracial corner, then `z` dominates a nonzero central
projection `w ≤ z` whose corner `w M w` is AFD. -/
theorem exists_central_isAFD_of_tracial_corner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsInjective) {z q₀ : M}
    (hz : StarProjection.IsCentralStarProjection z)
    (hq₀_proj : IsStarProjection q₀) (hq₀0 : q₀ ≠ 0) (hq₀_le_z : StarProjection.ProjLe q₀ z)
    (τ₀ : cornerVonNeumannAlgebra M q₀.property (isStarProjection_coe hq₀_proj) →ₚ[ℂ] ℂ)
    (hτ₀_tr : τ₀.IsTracialState) (hτ₀_fa : τ₀.IsFaithful)
    (hτ₀_ul : IsUltraweakNormLimit τ₀) :
    ∃ (w : M) (hw : StarProjection.IsCentralStarProjection w),
      w ≠ 0 ∧ StarProjection.ProjLe w z ∧
        (cornerVonNeumannAlgebra M w.property
          (isStarProjection_coe hw.isStarProjection)).IsAFD := by
  classical
  let c₀ : M := PaperLib.Analysis.OperatorAlgebraClassification.centralSupport M q₀
  have hc₀ : StarProjection.IsCentralStarProjection c₀ :=
    isCentralStarProjection_centralSupport M q₀
  have hc₀_le_z : StarProjection.ProjLe c₀ z :=
    projLe_central_of_mul_eq_self M hz (hq₀_le_z.mul_eq_right hq₀_proj hz.isStarProjection)
  obtain ⟨S, hq₀_mem, hS_prop, hS_orth, hS_cnt, hS_max⟩ :=
    zorn_max_equiv_family M hq₀_proj hq₀0
  have _ : Countable S := hS_cnt.to_subtype
  obtain ⟨z₁, hz₁, hw_cent, hw_le_c0, hw_ne, hsub1_w⟩ :=
    central_corner_w_data M hq₀_proj hq₀0 hS_prop hS_max
  let w : M := z₁ * c₀
  have hw_le_z : StarProjection.ProjLe w z := hw_le_c0.trans hc₀_le_z
  have _ : SeparableSpace (cornerSubspace w.val) := separableSpace_cornerSubspace w.val
  have hw_proj : IsStarProjection w := hw_cent.isStarProjection
  let hw' := isStarProjection_coe hw_proj
  let Mw := cornerVonNeumannAlgebra M w.property hw'
  have hMw_inj : Mw.IsInjective := hM.cornerVonNeumannAlgebra w.property hw'
  let φ := centralProjStarAlgHom M hw_cent
  have hφ_c0 : φ c₀ = 1 := Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    rw [OneMemClass.coe_one, liftCornerOp_one hw']
    change liftCornerOp w.val (compressOp w.val c₀.val) = w.val
    rw [liftCornerOp_compressOp hw']
    have h1 := congrArg Subtype.val (hw_le_c0.mul_eq_right hw_proj hc₀.isStarProjection)
    change c₀.val * w.val = w.val at h1
    rw [mul_assoc, h1]
    exact congrArg Subtype.val hw_proj.isIdempotentElem.eq
  have hφ_w_mul : ∀ a : M, φ (w * a) = φ a := fun a ↦ Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp w.val)
    change liftCornerOp w.val (compressOp w.val (w.val * a.val)) =
      liftCornerOp w.val (compressOp w.val a.val)
    rw [liftCornerOp_compressOp hw', liftCornerOp_compressOp hw']
    have hww : w.val * w.val = w.val := congrArg Subtype.val hw_proj.isIdempotentElem.eq
    rw [← mul_assoc w.val w.val, hww]
  have hwq0_props := corner_mul_subequiv_self hq₀_proj hw_cent
  let wq₀ : M := w * q₀
  have hwq0_proj : IsStarProjection wq₀ := hwq0_props.1
  have hwq0_le_w : StarProjection.ProjLe wq₀ w := hwq0_props.2.1
  have hwq0_le_q0 : StarProjection.ProjLe wq₀ q₀ := hwq0_props.2.2
  have hwq0_ne : wq₀ ≠ 0 := fun h0 ↦ hw_ne <| by
    have h1w : StarProjection.IsCentralStarProjection (1 - w) :=
      ⟨hw_proj.one_sub, fun a ↦ by
        rw [sub_mul, mul_sub, one_mul, mul_one, hw_cent.mul_comm a]⟩
    have h1w_q0 : (1 - w) * q₀ = q₀ := by
      rw [sub_mul, one_mul]; change q₀ - wq₀ = q₀; rw [h0, sub_zero]
    have hc0_le_1w : StarProjection.ProjLe c₀ (1 - w) :=
      projLe_central_of_mul_eq_self M h1w h1w_q0
    have hcw0 : w * (1 - w) = w := by
      calc w * (1 - w) = (w * c₀) * (1 - w) := by rw [hw_le_c0.mul_eq]
        _ = w * (c₀ * (1 - w)) := mul_assoc _ _ _
        _ = w * c₀ := by rw [hc0_le_1w.mul_eq]
        _ = w := hw_le_c0.mul_eq
    rw [mul_sub, mul_one, hw_proj.isIdempotentElem.eq, sub_self] at hcw0
    exact hcw0.symm
  let P0 : Mw :=
    ⟨compressOp w.val wq₀.val, compressOp_mem_cornerVonNeumannAlgebra w.property hw' wq₀.property⟩
  have hP0_eq : φ q₀ = P0 := (hφ_w_mul q₀).symm
  have hP0_proj : IsStarProjection P0 := hP0_eq ▸ hq₀_proj.map φ
  have _ : SeparableSpace (cornerSubspace wq₀.val) := separableSpace_cornerSubspace wq₀.val
  let hwq0' := isStarProjection_coe hwq0_proj
  let Mwq0 := cornerVonNeumannAlgebra M wq₀.property hwq0'
  have hMwq0_inj : Mwq0.IsInjective := hM.cornerVonNeumannAlgebra wq₀.property hwq0'
  obtain ⟨τwq₀, hτwq0_tr, hτwq0_fa, hτwq0_ul⟩ :=
    cornerSubTrace M hwq0_proj hq₀_proj hwq0_le_q0 hwq0_ne τ₀ hτ₀_tr hτ₀_fa hτ₀_ul
  have hP0_lift : liftCornerOp w.val P0.val = wq₀.val := by
    change liftCornerOp w.val (compressOp w.val wq₀.val) = wq₀.val
    have h1 : w.val * wq₀.val = wq₀.val :=
      (show (w * wq₀).val = w.val * wq₀.val from rfl).symm.trans
        (congrArg Subtype.val (hwq0_le_w.mul_eq_right hwq0_proj hw_proj))
    have h2 : wq₀.val * w.val = wq₀.val :=
      (show (wq₀ * w).val = wq₀.val * w.val from rfl).symm.trans
        (congrArg Subtype.val hwq0_le_w.mul_eq)
    rw [liftCornerOp_compressOp hw', h1, h2]
  let MP0 := cornerVonNeumannAlgebra Mw P0.property (isStarProjection_coe hP0_proj)
  let eP0 : Mwq0 ≃⋆ₐ[ℂ] MP0 :=
    cornerSubEquivAux M hw_proj hwq0_proj hwq0_le_w P0 hP0_proj hP0_lift
  by_cases hInf : Infinite S
  · have hMwq0_afd : Mwq0.IsAFD :=
      IsAFD.of_finite_tracial hMwq0_inj hτwq0_tr hτwq0_fa hτwq0_ul
    have hP0_afd : MP0.IsAFD := hMwq0_afd.of_starAlgEquiv eP0
    exact ⟨w, hw_cent, hw_ne, hw_le_z, central_corner_afd_infinite hq₀_proj hw_cent hq₀_mem
      hS_prop hS_orth hφ_c0 hφ_w_mul hsub1_w hP0_proj hP0_eq hP0_afd⟩
  · have _ : Finite S := not_infinite_iff_finite.mp hInf
    obtain ⟨hT_inner, hT_norm⟩ :=
      cornerSubEquiv_inner_norm M hw_proj hwq0_proj hwq0_le_w P0 hP0_proj hP0_lift
    obtain ⟨τP0, hτP0_tr, hτP0_fa, hτP0_ul⟩ :=
      pullback_corner_trace eP0 τwq₀ hτwq0_tr hτwq0_fa hτwq0_ul _ hT_inner hT_norm
    exact ⟨w, hw_cent, hw_ne, hw_le_z, central_corner_afd_finite φ hq₀_mem hS_prop hS_orth
      hφ_c0 hφ_w_mul hsub1_w hMw_inj hP0_proj hP0_eq τP0 hτP0_tr hτP0_fa hτP0_ul⟩

/-- Every separable injective von Neumann algebra in which every nonzero central projection
dominates a nonzero finite faithful normal tracial corner is AFD. -/
theorem IsAFD.of_forall_nonzero_central_exists_tracial_corner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsInjective)
    (h : ∀ z : M, z ≠ 0 → StarProjection.IsCentralStarProjection z →
      ∃ (q : M) (hq : IsStarProjection q), q ≠ 0 ∧ StarProjection.ProjLe q z ∧
        ∃ τ : cornerVonNeumannAlgebra M q.property (isStarProjection_coe hq) →ₚ[ℂ] ℂ,
          τ.IsTracialState ∧ τ.IsFaithful ∧ IsUltraweakNormLimit τ) :
    M.IsAFD :=
  isAFD_of_forall_corner_exists_central_isAFD fun z hz0 hz ↦
    let ⟨_, hq₀, hq₀0, hq₀z, τ₀, htr, hfa, hul⟩ := h z hz0 hz
    exists_central_isAFD_of_tracial_corner hM hz hq₀ hq₀0 hq₀z τ₀ htr hfa hul

end SemifiniteExhaustion

end VonNeumannAlgebra
