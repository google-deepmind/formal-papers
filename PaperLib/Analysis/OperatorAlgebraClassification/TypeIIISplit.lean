/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.AFDInjective
public import PaperLib.Analysis.OperatorAlgebraClassification.SemifiniteCorner

/-!
# Type III Central Splitting for Injective von Neumann Algebras

This module splits any separable injective von Neumann algebra `M` along a central projection `z`
into an AFD central corner `M_z` and a purely Type III central corner `M_{1 - z}` satisfying
`NoTracialCorner` (no nonzero projection in the corner admits a faithful normal tracial state).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter Metric TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section TypeIIISplit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A concrete von Neumann algebra has no tracial corners (purely Type III) if no nonzero
projection admits a faithful ultraweak-norm-limit tracial state on its corner. -/
def NoTracialCorner (M : VonNeumannAlgebra H) : Prop :=
  ∀ (q : M) (hq : IsStarProjection q), q ≠ 0 →
    ∀ τ : cornerVonNeumannAlgebra M q.property (isStarProjection_coe hq) →ₚ[ℂ] ℂ,
      ¬ (τ.IsTracialState ∧ τ.IsFaithful ∧ IsUltraweakNormLimit τ)

private lemma central_proj_isCentral_of_projSupFamily {M : VonNeumannAlgebra H} {ι : Type*}
    (z : ι → M) (hz : ∀ i, StarProjection.IsCentralStarProjection (z i)) :
    StarProjection.IsCentralStarProjection (projSupFamily z) := by
  refine ⟨isStarProjection_projSupFamily z, fun a ↦ Subtype.ext ?_⟩
  have hP_proj := isStarProjection_projSupFamily z
  have ha_comm : ∀ i, (z i : H →L[ℂ] H) * a.val = a.val * (z i : H →L[ℂ] H) :=
    fun i ↦ (congrArg Subtype.val ((hz i).mul_comm a)).symm
  let U : Submodule ℂ H :=
    (⨆ i, (z i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hinv : U ≤ U.comap a.val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage a.val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_ (hU_closed.preimage a.val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change a.val ((z i : H →L[ℂ] H) y) ∈ U
    rw [← mul_apply_eq_comp, ← ha_comm i, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨a.val y, rfl⟩
  have hinv_star : U ≤ U.comap (star a).val.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (hU_closed.preimage (star a).val.continuous)
    refine Submodule.topologicalClosure_minimal _ ?_
      (hU_closed.preimage (star a).val.continuous)
    rintro _ ⟨y, rfl⟩
    rw [Submodule.mem_comap]
    change (star a).val ((z i : H →L[ℂ] H) y) ∈ U
    have hsa_comm : (z i).val * (star a).val = (star a).val * (z i).val :=
      (congrArg Subtype.val ((hz i).mul_comm (star a))).symm
    rw [← mul_apply_eq_comp, ← hsa_comm, mul_apply_eq_comp]
    refine Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ?_)
    exact Submodule.le_topologicalClosure _ ⟨(star a).val y, rfl⟩
  have hP_eq : (projSupFamily z : H →L[ℂ] H) = U.starProjection := rfl
  have hPa : (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) =
      a.val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : a.val (U.starProjection x) ∈ U := hinv hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have hPsa : (projSupFamily z : H →L[ℂ] H) * (star a).val * (projSupFamily z : H →L[ℂ] H) =
      (star a).val * (projSupFamily z : H →L[ℂ] H) := by
    ext x
    have hx : U.starProjection x ∈ U := Submodule.starProjection_apply_mem U x
    have hax : (star a).val (U.starProjection x) ∈ U := hinv_star hx
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hP_eq]
    exact Submodule.starProjection_eq_self_iff.mpr hax
  have haP : (projSupFamily z : H →L[ℂ] H) * a.val =
      (projSupFamily z : H →L[ℂ] H) * a.val * (projSupFamily z : H →L[ℂ] H) := by
    have hst := congrArg star hPsa
    have hPsa_eq : star (projSupFamily z : H →L[ℂ] H) = (projSupFamily z : H →L[ℂ] H) :=
      (isStarProjection_coe hP_proj).isSelfAdjoint.star_eq
    simpa [star_mul, hPsa_eq, mul_assoc] using hst.symm
  exact (haP.trans hPa).symm

private lemma compressOp_mul_of_comm' {z a b : H →L[ℂ] H}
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

private lemma compressOp_star' {z a : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z (star a) = star (compressOp z a) := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_star, liftCornerOp_compressOp hz, liftCornerOp_compressOp hz,
    star_mul, star_mul, hz.isSelfAdjoint.star_eq, mul_assoc]

private lemma compressOp_one' {z : H →L[ℂ] H} (hz : IsStarProjection z) :
    compressOp z 1 = 1 := by
  apply Function.LeftInverse.injective (compressOp_liftCornerOp z)
  rw [liftCornerOp_one hz, liftCornerOp_compressOp hz, mul_one, hz.isIdempotentElem.eq]

private noncomputable def centralHom (M : VonNeumannAlgebra H) {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    M →⋆ₐ[ℂ] cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection) where
  toFun a := ⟨compressOp z.val a.val,
    compressOp_mem_cornerVonNeumannAlgebra z.property
        (isStarProjection_coe hz.isStarProjection) a.property⟩
  map_one' := Subtype.ext (compressOp_one' (isStarProjection_coe hz.isStarProjection))
  map_mul' a b := Subtype.ext
    (compressOp_mul_of_comm' (isStarProjection_coe hz.isStarProjection)
      (congrArg Subtype.val (hz.mul_comm a).symm) (congrArg Subtype.val (hz.mul_comm b).symm))
  map_zero' := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by simp [compressOp_apply]
  map_add' a b := Subtype.ext <| ContinuousLinearMap.ext fun _ ↦ by
    simp [compressOp_apply, map_add]
  commutes' c := Subtype.ext <| by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext x
    simp [compressOp_apply, ← compressOp_one' (isStarProjection_coe hz.isStarProjection)]
  map_star' a := Subtype.ext (compressOp_star' (isStarProjection_coe hz.isStarProjection))

private noncomputable def cornerSubFwd' (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →
      cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) := fun x ↦
  ⟨compressOp q.val (compressOp w.val (liftCornerOp p.val x.val)),
    compressOp_mem_cornerVonNeumannAlgebra q.property (isStarProjection_coe hq)
      (compressOp_mem_cornerVonNeumannAlgebra w.property (isStarProjection_coe hw) x.property)⟩

private noncomputable def cornerSubBwd' (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q) :
    cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) →
      cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) := fun y ↦
  ⟨compressOp p.val (liftCornerOp w.val (liftCornerOp q.val y.val)),
    compressOp_mem_cornerVonNeumannAlgebra p.property (isStarProjection_coe hp) y.property⟩

private lemma cornerSubFwd_lift' (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p) (hpw : StarProjection.ProjLe p w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val)
    (x : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp)) :
    liftCornerOp w.val (liftCornerOp q.val (cornerSubFwd' M hw hp q hq x).val) =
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

private lemma cornerSubBwd_lift' (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val)
    (y : cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property
      (isStarProjection_coe hw)) q.property (isStarProjection_coe hq)) :
    liftCornerOp p.val (cornerSubBwd' M hw hp q hq y).val =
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

private lemma cornerSub_inj_q' {M : VonNeumannAlgebra H} {w : M}
    (hw : IsStarProjection w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    {a b : cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property
      (isStarProjection_coe hw)) q.property (isStarProjection_coe hq)}
    (hab : liftCornerOp w.val (liftCornerOp q.val a.val) =
      liftCornerOp w.val (liftCornerOp q.val b.val)) : a = b :=
  Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp q.val) <|
    Function.LeftInverse.injective (compressOp_liftCornerOp w.val) hab

private noncomputable def cornerSubEquiv' (M : VonNeumannAlgebra H) {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p) (hpw : StarProjection.ProjLe p w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val) :
    cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
        q.property (isStarProjection_coe hq) where
  toFun := cornerSubFwd' M hw hp q hq
  invFun := cornerSubBwd' M hw hp q hq
  left_inv x := Subtype.ext <| Function.LeftInverse.injective (compressOp_liftCornerOp p.val) <|
    (cornerSubBwd_lift' M hw hp q hq hq_lift (cornerSubFwd' M hw hp q hq x)).trans
      (cornerSubFwd_lift' M hw hp hpw q hq hq_lift x)
  right_inv y := cornerSub_inj_q' hw q hq <|
    (cornerSubFwd_lift' M hw hp hpw q hq hq_lift (cornerSubBwd' M hw hp q hq y)).trans
      (cornerSubBwd_lift' M hw hp q hq hq_lift y)
  map_mul' x₁ x₂ := cornerSub_inj_q' hw q hq <| by
    have hL := (cornerSubFwd_lift' M hw hp hpw q hq hq_lift (x₁ * x₂)).trans
      (liftCornerOp_mul p.val x₁.val x₂.val)
    have hcoe : (cornerSubFwd' M hw hp q hq x₁ * cornerSubFwd' M hw hp q hq x₂).val =
        (cornerSubFwd' M hw hp q hq x₁).val * (cornerSubFwd' M hw hp q hq x₂).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val
        (cornerSubFwd' M hw hp q hq x₁ * cornerSubFwd' M hw hp q hq x₂).val) =
        liftCornerOp p.val x₁.val * liftCornerOp p.val x₂.val := by
      rw [hcoe, liftCornerOp_mul q.val, liftCornerOp_mul w.val,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x₁,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x₂]
    exact hL.trans hR.symm
  map_add' x₁ x₂ := cornerSub_inj_q' hw q hq <| by
    have hL := (cornerSubFwd_lift' M hw hp hpw q hq hq_lift (x₁ + x₂)).trans
      (liftCornerOp_add p.val x₁.val x₂.val)
    have hcoe : (cornerSubFwd' M hw hp q hq x₁ + cornerSubFwd' M hw hp q hq x₂).val =
        (cornerSubFwd' M hw hp q hq x₁).val + (cornerSubFwd' M hw hp q hq x₂).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val
        (cornerSubFwd' M hw hp q hq x₁ + cornerSubFwd' M hw hp q hq x₂).val) =
        liftCornerOp p.val x₁.val + liftCornerOp p.val x₂.val := by
      rw [hcoe, liftCornerOp_add q.val, liftCornerOp_add w.val,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x₁,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x₂]
    exact hL.trans hR.symm
  map_smul' c x := cornerSub_inj_q' hw q hq <| by
    have hL := (cornerSubFwd_lift' M hw hp hpw q hq hq_lift (c • x)).trans
      (liftCornerOp_smul p.val c x.val)
    have hcoe : (c • cornerSubFwd' M hw hp q hq x).val =
        c • (cornerSubFwd' M hw hp q hq x).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val (c • cornerSubFwd' M hw hp q hq x).val) =
        c • liftCornerOp p.val x.val := by
      rw [hcoe, liftCornerOp_smul q.val, liftCornerOp_smul w.val,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x]
    exact hL.trans hR.symm
  map_star' x := cornerSub_inj_q' hw q hq <| by
    have hL := (cornerSubFwd_lift' M hw hp hpw q hq hq_lift (star x)).trans
      (liftCornerOp_star p.val x.val)
    have hcoe : (star (cornerSubFwd' M hw hp q hq x)).val =
        star (cornerSubFwd' M hw hp q hq x).val := rfl
    have hR : liftCornerOp w.val (liftCornerOp q.val (star (cornerSubFwd' M hw hp q hq x)).val) =
        star (liftCornerOp p.val x.val) := by
      rw [hcoe, liftCornerOp_star q.val, liftCornerOp_star w.val,
        cornerSubFwd_lift' M hw hp hpw q hq hq_lift x]
    exact hL.trans hR.symm

private lemma corner_inner_eq_lift' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p : K →L[ℂ] K) (A : cornerSubspace p →L[ℂ] cornerSubspace p)
    (u v : cornerSubspace p) :
    ⟪u, A v⟫_ℂ = ⟪(u : K), (liftCornerOp p A) (v : K)⟫_ℂ := by
  have h1 : (liftCornerOp p A) (v : K) = ((A v : cornerSubspace p) : K) := by
    rw [liftCornerOp_apply, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v]
  rw [h1]; rfl

private lemma corner_proj_inner_eq_lift' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (p : K →L[ℂ] K)
    (A : cornerSubspace p →L[ℂ] cornerSubspace p) (u v : K) :
    ⟪(cornerSubspace p).orthogonalProjectionOnto u,
        A ((cornerSubspace p).orthogonalProjectionOnto v)⟫_ℂ =
      ⟪u, (liftCornerOp p A) v⟫_ℂ := by
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, liftCornerOp_apply]

private lemma norm_orthogonalProjectionOnto_le' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] (S : Submodule ℂ K) [S.HasOrthogonalProjection] (x : K) :
    ‖S.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
  let y : S := S.orthogonalProjectionOnto x
  have h1 : ⟪(y : K), (y : K)⟫_ℂ = ⟪x, (y : K)⟫_ℂ :=
    S.inner_orthogonalProjectionOnto_eq_of_mem_right y x
  have hsq : ‖y‖ ^ 2 = (⟪x, (y : K)⟫_ℂ).re := by
    have h2 : (‖(y : K)‖ : ℂ) ^ 2 = ⟪x, (y : K)⟫_ℂ :=
      (inner_self_eq_norm_sq_to_K (y : K)).symm.trans h1
    simpa [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re h2
  have hle : ‖y‖ ^ 2 ≤ ‖y‖ * ‖x‖ := by
    rw [hsq]
    exact (Complex.re_le_norm _).trans
      ((norm_inner_le_norm x (y : K)).trans_eq (mul_comm _ _))
  nlinarith [norm_nonneg y, norm_nonneg x]

private lemma norm_compressOp_le' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p T : K →L[ℂ] K) : ‖compressOp p T‖ ≤ ‖T‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦
    (norm_orthogonalProjectionOnto_le' (cornerSubspace p) (T v.val)).trans
      (ContinuousLinearMap.le_opNorm T v.val)

private lemma norm_liftCornerOp_le' {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (p : K →L[ℂ] K) (S : cornerSubspace p →L[ℂ] cornerSubspace p) :
    ‖liftCornerOp p S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun v ↦ ?_
  rw [liftCornerOp_apply]
  change ‖S ((cornerSubspace p).orthogonalProjectionOnto v)‖ ≤ ‖S‖ * ‖v‖
  exact (ContinuousLinearMap.le_opNorm S _).trans
    (mul_le_mul_of_nonneg_left
      (norm_orthogonalProjectionOnto_le' (cornerSubspace p) v) (norm_nonneg S))

private noncomputable def pullback_posMap_starAlgEquiv {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ) : A →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (τ.toLinearMap.comp (e.toStarAlgHom : A →⋆ₐ[ℂ] B).toLinearMap)
    fun x hx ↦ by
      obtain ⟨y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
      have he : e x = star (e y) * e y := by rw [hy, map_mul, map_star]
      change 0 ≤ τ (e x)
      rw [he]
      exact τ.map_nonneg (star_mul_self_nonneg (e y))

private lemma pullback_posMap_isTracialState {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) :
    (pullback_posMap_starAlgEquiv e τ).IsTracialState := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · change τ (e 1) = 1
    rw [map_one e, hτ.map_one]
  · change τ (e (x * y)) = τ (e (y * x))
    rw [map_mul e, map_mul e, hτ.map_mul_comm]

private lemma pullback_posMap_isFaithful {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) {τ : B →ₚ[ℂ] ℂ} (hτ : τ.IsFaithful) :
    (pullback_posMap_starAlgEquiv e τ).IsFaithful := fun x hx ↦ by
  change τ (e (star x * x)) = 0 at hx
  rw [map_mul e, map_star e] at hx
  exact e.injective ((hτ _ hx).trans (map_zero e).symm)

private lemma pullback_posMap_apply {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (e : A ≃⋆ₐ[ℂ] B) (τ : B →ₚ[ℂ] ℂ) (x : A) :
    pullback_posMap_starAlgEquiv e τ x = τ (e x) := rfl

private lemma pullback_posMap_isUltraweakNormLimit {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
    (e : M₁ ≃⋆ₐ[ℂ] M₂) {τ : M₂ →ₚ[ℂ] ℂ} (hτ : IsUltraweakNormLimit τ)
    (T : H₂ → H₁) (hinner : ∀ (y : M₁) (u v : H₂), ⟪T u, y.val (T v)⟫_ℂ = ⟪u, (e y).val v⟫_ℂ)
    (hnorm : ∀ y : M₁, ‖e y‖ ≤ ‖y‖) :
    IsUltraweakNormLimit (pullback_posMap_starAlgEquiv e τ) := fun ε hε ↦ by
  obtain ⟨n, η, ξ, happrox⟩ := hτ ε hε
  refine ⟨n, fun i ↦ T (η i), fun i ↦ T (ξ i), fun y ↦ ?_⟩
  have hsum : ∑ i : Fin n, ⟪T (η i), y.val (T (ξ i))⟫_ℂ =
      ∑ i : Fin n, ⟪η i, (e y).val (ξ i)⟫_ℂ :=
    Finset.sum_congr rfl fun i _ ↦ hinner y (η i) (ξ i)
  rw [pullback_posMap_apply, hsum]
  exact (happrox (e y)).trans (mul_le_mul_of_nonneg_left (hnorm y) hε.le)

private lemma pullback_corner_trace_fwd {M : VonNeumannAlgebra H} {w p : M}
    (hw : IsStarProjection w) (hp : IsStarProjection p) (hpw : StarProjection.ProjLe p w)
    (q : cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw)) (hq : IsStarProjection q)
    (hq_lift : liftCornerOp w.val q.val = p.val)
    (τq : cornerVonNeumannAlgebra (cornerVonNeumannAlgebra M w.property (isStarProjection_coe hw))
      q.property (isStarProjection_coe hq) →ₚ[ℂ] ℂ)
    (hτq_tr : τq.IsTracialState) (hτq_fa : τq.IsFaithful)
    (hτq_ul : IsUltraweakNormLimit τq) :
    ∃ τp : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →ₚ[ℂ] ℂ,
      τp.IsTracialState ∧ τp.IsFaithful ∧ IsUltraweakNormLimit τp := by
  let e := cornerSubEquiv' M hw hp hpw q hq hq_lift
  let τp : cornerVonNeumannAlgebra M p.property (isStarProjection_coe hp) →ₚ[ℂ] ℂ :=
    pullback_posMap_starAlgEquiv e τq
  let Pp : H →L[ℂ] cornerSubspace p.val := (cornerSubspace p.val).orthogonalProjectionOnto
  let T : cornerSubspace q.val → cornerSubspace p.val := fun u ↦ Pp ((u : cornerSubspace w.val) : H)
  refine ⟨τp, pullback_posMap_isTracialState e hτq_tr, pullback_posMap_isFaithful e hτq_fa,
    pullback_posMap_isUltraweakNormLimit e hτq_ul T (fun y u v ↦ ?_) (fun y ↦ ?_)⟩
  · have hL : ⟪T u, y.val (T v)⟫_ℂ =
        ⟪((u : cornerSubspace w.val) : H),
          (liftCornerOp p.val y.val) ((v : cornerSubspace w.val) : H)⟫_ℂ :=
      corner_proj_inner_eq_lift' p.val y.val ((u : cornerSubspace w.val) : H)
        ((v : cornerSubspace w.val) : H)
    have hR1 : ⟪u, (e y).val v⟫_ℂ =
        ⟪(u : cornerSubspace w.val), (liftCornerOp q.val (e y).val) (v : cornerSubspace w.val)⟫_ℂ :=
      corner_inner_eq_lift' q.val (e y).val u v
    have hR2 : ⟪(u : cornerSubspace w.val),
          (liftCornerOp q.val (e y).val) (v : cornerSubspace w.val)⟫_ℂ =
        ⟪((u : cornerSubspace w.val) : H),
          (liftCornerOp w.val (liftCornerOp q.val (e y).val))
            ((v : cornerSubspace w.val) : H)⟫_ℂ :=
      corner_inner_eq_lift' w.val (liftCornerOp q.val (e y).val)
        (u : cornerSubspace w.val) (v : cornerSubspace w.val)
    have hlift : liftCornerOp w.val (liftCornerOp q.val (e y).val) = liftCornerOp p.val y.val :=
      cornerSubFwd_lift' M hw hp hpw q hq hq_lift y
    exact hL.trans (congrArg (fun op : H →L[ℂ] H ↦
      ⟪((u : cornerSubspace w.val) : H), op ((v : cornerSubspace w.val) : H)⟫_ℂ) hlift.symm
      |>.trans (hR1.trans hR2).symm)
  · change ‖compressOp q.val (compressOp w.val (liftCornerOp p.val y.val))‖ ≤ ‖y.val‖
    exact (norm_compressOp_le' _ _).trans
      ((norm_compressOp_le' _ _).trans (norm_liftCornerOp_le' _ _))

private lemma central_mul_sub_lift {M : VonNeumannAlgebra H} {z : M}
    (hz_cent : StarProjection.IsCentralStarProjection z)
    (u : cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz_cent.isStarProjection))
    (hu_cent : StarProjection.IsCentralStarProjection u) :
    StarProjection.IsCentralStarProjection (⟨liftCornerOp z.val u.val, u.property⟩ : M) := by
  let u' : M := ⟨liftCornerOp z.val u.val, u.property⟩
  have hu'_proj : IsStarProjection u' :=
    ⟨Subtype.ext (by
      change liftCornerOp z.val u.val * liftCornerOp z.val u.val = liftCornerOp z.val u.val
      rw [← liftCornerOp_mul, ← MulMemClass.coe_mul,
        hu_cent.isStarProjection.isIdempotentElem.eq]),
     Subtype.ext (by
      change star (liftCornerOp z.val u.val) = liftCornerOp z.val u.val
      rw [← liftCornerOp_star, ← StarMemClass.coe_star,
        hu_cent.isStarProjection.isSelfAdjoint.star_eq])⟩
  refine ⟨hu'_proj, fun a ↦ ?_⟩
  let φz := centralHom M hz_cent
  have ha_comm := congrArg
    (fun t : cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz_cent.isStarProjection) ↦
      liftCornerOp z.val t.val)
    (hu_cent.mul_comm (φz a))
  rw [MulMemClass.coe_mul, MulMemClass.coe_mul, liftCornerOp_mul, liftCornerOp_mul] at ha_comm
  have hφ_lift : liftCornerOp z.val (φz a).val = z.val * a.val * z.val :=
    liftCornerOp_compressOp (isStarProjection_coe hz_cent.isStarProjection) a.val
  have hza_coe : z.val * a.val = a.val * z.val := (congrArg Subtype.val (hz_cent.mul_comm a)).symm
  have hzz_coe : z.val * z.val = z.val :=
    congrArg Subtype.val hz_cent.isStarProjection.isIdempotentElem.eq
  have hza_eq : z.val * a.val * z.val = a.val * z.val := by
    rw [hza_coe, mul_assoc, hzz_coe]
  have hza_eq' : z.val * a.val * z.val = z.val * a.val := by
    rw [hza_eq, hza_coe]
  have hm := mul_liftCornerOp_eq (isStarProjection_coe hz_cent.isStarProjection) u.val
  have hl1 : liftCornerOp z.val u.val * (z.val * a.val * z.val) =
      liftCornerOp z.val u.val * a.val := by
    rw [hza_eq', ← mul_assoc, hm.2]
  have hl2 : (z.val * a.val * z.val) * liftCornerOp z.val u.val =
      a.val * liftCornerOp z.val u.val := by
    rw [hza_eq, mul_assoc, hm.1]
  rw [hφ_lift, hl1, hl2] at ha_comm
  exact Subtype.ext ha_comm

private lemma central_proj_in_corner {M : VonNeumannAlgebra H} {x w' : M}
    (hx_cent : StarProjection.IsCentralStarProjection x)
    (hw'_cent : StarProjection.IsCentralStarProjection w') :
    StarProjection.IsCentralStarProjection (centralHom M hx_cent w') := by
  let φx := centralHom M hx_cent
  refine ⟨hw'_cent.isStarProjection.map φx, fun a ↦ ?_⟩
  let la : M := ⟨liftCornerOp x.val a.val, a.property⟩
  have ha_eq : a = φx la := Subtype.ext <| by
    change a.val = compressOp x.val (liftCornerOp x.val a.val)
    rw [compressOp_liftCornerOp]
  have hmul : ∀ u v : M, φx (u * v) = φx u * φx v := φx.map_mul'
  rw [ha_eq, ← hmul, ← hmul, hw'_cent.mul_comm la]

private lemma corner_isAFD_of_central_sup [SeparableSpace H] {M : VonNeumannAlgebra H}
    {S : Set M} (hS_cent : ∀ x : S, StarProjection.IsCentralStarProjection x.val)
    (hS_afd : ∀ x : S,
      (cornerVonNeumannAlgebra M x.val.property
        (isStarProjection_coe (hS_cent x).isStarProjection)).IsAFD) :
    let z : M := projSupFamily (fun x : S ↦ x.val)
    let hz_cent := central_proj_isCentral_of_projSupFamily (fun x : S ↦ x.val) hS_cent
    (cornerVonNeumannAlgebra M z.property
        (isStarProjection_coe hz_cent.isStarProjection)).IsAFD := by
  intro z hz_cent
  let hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_cent x).isStarProjection
  let Mz := cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz_cent.isStarProjection)
  have _ : SeparableSpace (cornerSubspace z.val) := separableSpace_cornerSubspace z.val
  refine isAFD_of_forall_corner_exists_central_isAFD fun u hu0 hu_cent ↦ ?_
  let u' : M := ⟨liftCornerOp z.val u.val, u.property⟩
  have hu'_cent : StarProjection.IsCentralStarProjection u' :=
    central_mul_sub_lift hz_cent u hu_cent
  have hu'_proj : IsStarProjection u' := hu'_cent.isStarProjection
  have hu'_le_z : StarProjection.ProjLe u' z := by
    rw [StarProjection.projLe_iff]
    exact Subtype.ext <| (mul_liftCornerOp_eq
        (isStarProjection_coe hz_cent.isStarProjection) u.val).2
  have hu'_ne : u' ≠ 0 := fun h0 ↦ hu0 <| Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    have h0' : liftCornerOp z.val u.val = 0 := congrArg Subtype.val h0
    rw [h0', ZeroMemClass.coe_zero, liftCornerOp_zero]
  have hex : ∃ x : S, u' * x.val ≠ 0 := by
    by_contra hno
    push Not at hno
    have hmul0 : u' * z = 0 := by
      have h1 : z * u' = 0 :=
        projSupFamily_mul_eq_zero hS_proj hu'_proj fun i ↦
          ((hS_cent i).mul_comm u').symm.trans (hno i)
      exact (hu'_cent.mul_comm z).symm.trans h1
    rw [hu'_le_z.mul_eq] at hmul0
    exact hu'_ne hmul0
  obtain ⟨x, hx_ne⟩ := hex
  let w' : M := u' * x.val
  have hw'_cent : StarProjection.IsCentralStarProjection w' := by
    refine ⟨⟨by dsimp only [w']
                rw [IsIdempotentElem, mul_assoc u' x.val, ← mul_assoc x.val u' x.val,
                  hu'_cent.mul_comm x.val, mul_assoc u' x.val x.val,
                  (hS_proj x).isIdempotentElem.eq, ← mul_assoc,
                  hu'_proj.isIdempotentElem.eq],
             by dsimp only [w']
                rw [IsSelfAdjoint, star_mul, hu'_proj.isSelfAdjoint.star_eq,
                  (hS_proj x).isSelfAdjoint.star_eq, hu'_cent.mul_comm x.val]⟩,
           fun a ↦ by
             dsimp only [w']
             rw [← mul_assoc, hu'_cent.mul_comm a, mul_assoc, (hS_cent x).mul_comm a,
               ← mul_assoc]⟩
  have hw'_le_u' : StarProjection.ProjLe w' u' := by
    rw [StarProjection.projLe_iff]; dsimp only [w']
    rw [mul_assoc, ← (hS_cent x).mul_comm u', ← mul_assoc, hu'_proj.isIdempotentElem.eq]
  have hw'_le_x : StarProjection.ProjLe w' x.val := by
    rw [StarProjection.projLe_iff]; dsimp only [w']
    rw [mul_assoc, (hS_proj x).isIdempotentElem.eq]
  let φz := centralHom M hz_cent
  let φx := centralHom M (hS_cent x)
  let wz : Mz := φz w'
  have hwz_cent : StarProjection.IsCentralStarProjection wz :=
    central_proj_in_corner hz_cent hw'_cent
  have hwz_lift : liftCornerOp z.val wz.val = w'.val := by
    change liftCornerOp z.val (compressOp z.val w'.val) = w'.val
    rw [liftCornerOp_compressOp (isStarProjection_coe hz_cent.isStarProjection)]
    have hw'_le_z : StarProjection.ProjLe w' z := hw'_le_u'.trans hu'_le_z
    have h1 := congrArg Subtype.val (hw'_le_z.mul_eq_right hw'_cent.isStarProjection
      hz_cent.isStarProjection)
    have h2 := congrArg Subtype.val hw'_le_z.mul_eq
    change z.val * w'.val = w'.val at h1
    change w'.val * z.val = w'.val at h2
    rw [h1, h2]
  have hwz_ne : wz ≠ 0 := fun h0 ↦ hx_ne <| Subtype.ext <| by
    rw [← hwz_lift, h0, ZeroMemClass.coe_zero, liftCornerOp_zero]; rfl
  have hwz_le_u : StarProjection.ProjLe wz u := by
    rw [StarProjection.projLe_iff]
    apply Subtype.ext
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z.val)
    rw [MulMemClass.coe_mul, liftCornerOp_mul, hwz_lift]
    exact congrArg Subtype.val hw'_le_u'.mul_eq
  let Mx := cornerVonNeumannAlgebra M x.val.property (isStarProjection_coe (hS_proj x))
  let wx : Mx := φx w'
  have hwx_cent : StarProjection.IsCentralStarProjection wx :=
    central_proj_in_corner (hS_cent x) hw'_cent
  have hwx_lift : liftCornerOp x.val.val wx.val = w'.val := by
    change liftCornerOp x.val.val (compressOp x.val.val w'.val) = w'.val
    rw [liftCornerOp_compressOp (isStarProjection_coe (hS_proj x))]
    have h1 := congrArg Subtype.val (hw'_le_x.mul_eq_right hw'_cent.isStarProjection (hS_proj x))
    have h2 := congrArg Subtype.val hw'_le_x.mul_eq
    change x.val.val * w'.val = w'.val at h1
    change w'.val * x.val.val = w'.val at h2
    rw [h1, h2]
  have _ : SeparableSpace (cornerSubspace x.val.val) := separableSpace_cornerSubspace x.val.val
  have _ : SeparableSpace (cornerSubspace w'.val) := separableSpace_cornerSubspace w'.val
  have _ : SeparableSpace (cornerSubspace wx.val) := separableSpace_cornerSubspace wx.val
  have _ : SeparableSpace (cornerSubspace wz.val) := separableSpace_cornerSubspace wz.val
  have hMwx_afd :
      (cornerVonNeumannAlgebra Mx wx.property
        (isStarProjection_coe hwx_cent.isStarProjection)).IsAFD :=
    (hS_afd x).corner_of_central hwx_cent
  have he_x : cornerVonNeumannAlgebra M w'.property
      (isStarProjection_coe hw'_cent.isStarProjection) ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra Mx wx.property (isStarProjection_coe hwx_cent.isStarProjection) :=
    cornerSubEquiv' M (hS_proj x) hw'_cent.isStarProjection hw'_le_x wx hwx_cent.isStarProjection
      hwx_lift
  have he_z : cornerVonNeumannAlgebra M w'.property
      (isStarProjection_coe hw'_cent.isStarProjection) ≃⋆ₐ[ℂ]
      cornerVonNeumannAlgebra Mz wz.property (isStarProjection_coe hwz_cent.isStarProjection) :=
    cornerSubEquiv' M hz_cent.isStarProjection hw'_cent.isStarProjection
      (hw'_le_u'.trans hu'_le_z) wz hwz_cent.isStarProjection hwz_lift
  have hMw'_afd :
      (cornerVonNeumannAlgebra M w'.property
        (isStarProjection_coe hw'_cent.isStarProjection)).IsAFD :=
    hMwx_afd.of_starAlgEquiv he_x.symm
  exact ⟨wz, hwz_cent, hwz_ne, hwz_le_u, hMw'_afd.of_starAlgEquiv he_z⟩

/-- **Central AFD / Purely Type III decomposition:** for every separable injective von Neumann
algebra `M`, there exists a central projection `z : M` such that the corner `M_z` is AFD and the
complementary corner `M_{1 - z}` has no nonzero tracial corner (`NoTracialCorner`). -/
theorem exists_central_split_afd_noTracialCorner [SeparableSpace H]
    {M : VonNeumannAlgebra H} (hM : M.IsInjective) :
    ∃ (z : M) (hz : StarProjection.IsCentralStarProjection z),
      (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)).IsAFD ∧
      NoTracialCorner
        (cornerVonNeumannAlgebra M (1 - z).property
          (isStarProjection_coe hz.isStarProjection.one_sub)) := by
  classical
  let P : Set (Set M) := {S |
    (∀ z ∈ S, ∃ hz : StarProjection.IsCentralStarProjection z, z ≠ 0 ∧
      (cornerVonNeumannAlgebra M z.property (isStarProjection_coe hz.isStarProjection)).IsAFD) ∧
    S.Pairwise fun a b ↦ a * b = 0}
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun a ⟨T₁, hT₁, ha⟩ b ⟨T₂, hT₂, hb⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h ha) hb hne) (fun h ↦ (hc hT₁).2 ha (h hb) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let z : M := projSupFamily (fun x : S ↦ x.val)
  have hS_cent : ∀ x : S, StarProjection.IsCentralStarProjection x.val :=
    fun x ↦ (hSP.1 x.val x.property).choose
  have hS_proj : ∀ x : S, IsStarProjection x.val := fun x ↦ (hS_cent x).isStarProjection
  have hz_cent : StarProjection.IsCentralStarProjection z :=
    central_proj_isCentral_of_projSupFamily (fun x : S ↦ x.val) hS_cent
  have hMz_afd := corner_isAFD_of_central_sup hS_cent fun x ↦ (hSP.1 x.val x.property).choose_spec.2
  refine ⟨z, hz_cent, hMz_afd, fun q hq hq0 τ hτ ↦ ?_⟩
  let z3 : M := 1 - z
  have hz3_cent : StarProjection.IsCentralStarProjection z3 :=
    ⟨hz_cent.isStarProjection.one_sub, fun a ↦ by
      rw [sub_mul, mul_sub, one_mul, mul_one, hz_cent.mul_comm a]⟩
  let q₀ : M := ⟨liftCornerOp z3.val q.val, q.property⟩
  have hq₀_proj : IsStarProjection q₀ :=
    ⟨Subtype.ext (by
      change liftCornerOp z3.val q.val * liftCornerOp z3.val q.val = liftCornerOp z3.val q.val
      rw [← liftCornerOp_mul, ← MulMemClass.coe_mul, hq.isIdempotentElem.eq]),
     Subtype.ext (by
      change star (liftCornerOp z3.val q.val) = liftCornerOp z3.val q.val
      rw [← liftCornerOp_star, ← StarMemClass.coe_star, hq.isSelfAdjoint.star_eq])⟩
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ hq0 <| Subtype.ext <| by
    apply Function.LeftInverse.injective (compressOp_liftCornerOp z3.val)
    have h0' : liftCornerOp z3.val q.val = 0 := congrArg Subtype.val h0
    rw [h0', ZeroMemClass.coe_zero, liftCornerOp_zero]
  have hq₀_le : StarProjection.ProjLe q₀ z3 := by
    rw [StarProjection.projLe_iff]
    exact Subtype.ext <| by
      change liftCornerOp z3.val q.val * z3.val = liftCornerOp z3.val q.val
      exact (mul_liftCornerOp_eq (isStarProjection_coe hz3_cent.isStarProjection) q.val).2
  have _ : SeparableSpace (cornerSubspace q₀.val) := separableSpace_cornerSubspace q₀.val
  obtain ⟨τ₀, hτ₀_tr, hτ₀_fa, hτ₀_ul⟩ :=
    pullback_corner_trace_fwd hz3_cent.isStarProjection hq₀_proj hq₀_le q hq rfl
      τ hτ.1 hτ.2.1 hτ.2.2
  obtain ⟨w, hw_cent, hw_ne, hw_le, hw_afd⟩ :=
    exists_central_isAFD_of_tracial_corner hM hz3_cent hq₀_proj hq₀_ne hq₀_le
      τ₀ hτ₀_tr hτ₀_fa hτ₀_ul
  have hw_orth : ∀ s ∈ S, w * s = 0 ∧ s * w = 0 := fun s hs ↦ by
    have hs_le : StarProjection.ProjLe s z :=
      projLe_projSupFamily (fun x : S ↦ x.val) hS_proj ⟨s, hs⟩
    have hws : w * s = 0 := calc
      w * s = (w * z3) * s := by rw [hw_le.mul_eq]
      _ = w * ((1 - z) * s) := mul_assoc w z3 s
      _ = w * ((1 - z) * (z * s)) := by
          rw [hs_le.mul_eq_right (hS_proj ⟨s, hs⟩) hz_cent.isStarProjection]
      _ = 0 := by
          rw [← mul_assoc (1 - z), sub_mul, one_mul,
            hz_cent.isStarProjection.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
    exact ⟨hws, (hw_cent.mul_comm s).trans hws⟩
  have hw_not_mem : w ∉ S := fun hwS ↦ hw_ne <| by
    have h1 := (hw_orth w hwS).1
    rwa [hw_cent.isStarProjection.isIdempotentElem.eq] at h1
  have hS'_mem : insert w S ∈ P := by
    refine ⟨?_, ?_⟩
    · rintro y (rfl | hy)
      · exact ⟨hw_cent, hw_ne, hw_afd⟩
      · exact hSP.1 y hy
    · intro a ha b hb hab
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (hw_orth b hb).1
      · exact (hw_orth a ha).2
      · exact hSP.2 ha hb hab
  exact hw_not_mem (hSmax hS'_mem (Set.subset_insert w S) (Set.mem_insert w S))

end TypeIIISplit

/-- If every separable injective von Neumann algebra on a universe-`0` Hilbert space with
`NoTracialCorner` is AFD, then every separable injective von Neumann algebra in any universe `u`
is AFD (hence `M.IsInjective ↔ M.IsAFD`). -/
theorem isInjective_iff_isAFD_of_noTracialCorner_universeZero
    (hIII : ∀ {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [SeparableSpace K] (N : VonNeumannAlgebra K), N.IsInjective → NoTracialCorner N → N.IsAFD)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (M : VonNeumannAlgebra H) :
    M.IsInjective ↔ M.IsAFD := by
  refine isInjective_iff_isAFD_of_universeZero (fun {H₀} _ _ _ _ M₀ hM₀ ↦ ?_) M
  obtain ⟨z, hz_cent, hMz_afd, hM3_noTr⟩ := exists_central_split_afd_noTracialCorner hM₀
  let z3 : M₀ := 1 - z
  have hz3_cent : StarProjection.IsCentralStarProjection z3 :=
    ⟨hz_cent.isStarProjection.one_sub, fun a ↦ by
      rw [sub_mul, mul_sub, one_mul, mul_one, hz_cent.mul_comm a]⟩
  have _ : SeparableSpace (cornerSubspace z.val) := separableSpace_cornerSubspace z.val
  have _ : SeparableSpace (cornerSubspace z3.val) := separableSpace_cornerSubspace z3.val
  have hM3_inj :
      (cornerVonNeumannAlgebra M₀ z3.property
        (isStarProjection_coe hz3_cent.isStarProjection)).IsInjective :=
    hM₀.cornerVonNeumannAlgebra z3.property (isStarProjection_coe hz3_cent.isStarProjection)
  have hM3_afd :
      (cornerVonNeumannAlgebra M₀ z3.property
        (isStarProjection_coe hz3_cent.isStarProjection)).IsAFD :=
    hIII _ hM3_inj hM3_noTr
  let p : ℕ → M₀
    | 0 => z
    | 1 => z3
    | _ + 2 => 0
  have hp_cent : ∀ n, StarProjection.IsCentralStarProjection (p n) := fun n ↦ by
    rcases n with _ | _ | n
    · exact hz_cent
    · exact hz3_cent
    · exact ⟨IsStarProjection.zero M₀, fun a ↦ (mul_zero a).trans (zero_mul a).symm⟩
  have hp_proj : ∀ n, IsStarProjection (p n) := fun n ↦ (hp_cent n).isStarProjection
  have hp_orth : Pairwise fun i j ↦ p i * p j = 0 := fun i j hij ↦ by
    have hzz3 : z * z3 = 0 := by
      dsimp only [z3]
      rw [mul_sub, mul_one, hz_cent.isStarProjection.isIdempotentElem.eq, sub_self]
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · exact absurd rfl hij
    · exact hzz3
    · simp [p]
    · exact (hz_cent.mul_comm z3).trans hzz3
    · exact absurd rfl hij
    · simp [p]
    · simp [p]
    · simp [p]
    · simp [p]
  have hp_sup : projSupFamily p = 1 := by
    refine (projSupFamily_projLe hp_proj (.one M₀)
      (fun _ ↦ StarProjection.projLe_one_right _)).antisymm
      (isStarProjection_projSupFamily p) (.one M₀) ?_
    have hz_le : StarProjection.ProjLe z (projSupFamily p) :=
      projLe_projSupFamily p hp_proj 0
    have hz3_le : StarProjection.ProjLe z3 (projSupFamily p) :=
      projLe_projSupFamily p hp_proj 1
    rw [StarProjection.projLe_iff, one_mul]
    calc projSupFamily p = (z + z3) * projSupFamily p := by rw [add_sub_cancel, one_mul]
      _ = z * projSupFamily p + z3 * projSupFamily p := add_mul _ _ _
      _ = z + z3 := by rw [hz_le.mul_eq, hz3_le.mul_eq]
      _ = (1 : M₀) := add_sub_cancel z 1
  have hp_afd : ∀ n,
      (cornerVonNeumannAlgebra M₀ (p n).property (isStarProjection_coe (hp_proj n))).IsAFD :=
          fun n ↦ by
    rcases n with _ | _ | n
    · exact hMz_afd
    · exact hM3_afd
    · have _ : Subsingleton (cornerSubspace (0 : H₀ →L[ℂ] H₀)) :=
        ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext <| by
          rw [mem_cornerSubspace_iff, zero_apply] at hx hy; exact hx.symm.trans hy⟩
      exact IsAFD.of_subsingleton _
  exact isAFD_of_central_proj_partition p hp_proj
    (fun n ↦ mem_commutant_iff.mpr fun a ha ↦ congrArg Subtype.val ((hp_cent n).mul_comm ⟨a, ha⟩))
    hp_orth hp_sup hp_afd

end VonNeumannAlgebra
