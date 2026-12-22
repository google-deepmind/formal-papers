/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.CenterTrace
public import PaperLib.Analysis.OperatorAlgebraClassification.FiniteHypertrace
public import PaperLib.Analysis.OperatorAlgebraClassification.FinitePaving
public import PaperLib.Analysis.OperatorAlgebraClassification.PopaBlock
public import PaperLib.Analysis.OperatorAlgebraClassification.PopaQuantization

/-!
# Contractive Følner Families and Slice Quantization Helpers

This module provides the auxiliary corner, upper central spectral cut, multi-element
central bisection, contractive Følner approximation, and `C_lam`/`C_H`-parameterized
slice defect and energy bounds used by `TracialQuantization`.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section CornerAndSliceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma isStarProjection_cornerEmbed {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    {hpM : p ∈ M} {hp : IsStarProjection p}
    {q : cornerVonNeumannAlgebra M hpM hp} (hq : IsStarProjection q) :
    IsStarProjection (cornerEmbed M hpM hp q) :=
  ⟨by change cornerEmbed M hpM hp q * cornerEmbed M hpM hp q = cornerEmbed M hpM hp q
      rw [← nu_map_mul, hq.isIdempotentElem.eq],
   by change star (cornerEmbed M hpM hp q) = cornerEmbed M hpM hp q
      rw [← nu_map_star, hq.isSelfAdjoint.star_eq]⟩

lemma cornerEmbed_one_eq {M : VonNeumannAlgebra H} {p : H →L[ℂ] H}
    (hpM : p ∈ M) (hp : IsStarProjection p) :
    cornerEmbed M hpM hp 1 = ⟨p, hpM⟩ :=
  Subtype.ext (liftCornerOp_one hp)

lemma isCentral_cornerEmbed_of_isCentral {M : VonNeumannAlgebra H} {w₀ : M}
    (hw₀ : StarProjection.IsCentralStarProjection w₀)
    {c : cornerVonNeumannAlgebra M w₀.property (isStarProjection_coe hw₀.isStarProjection)}
    (hc : StarProjection.IsCentralStarProjection c) :
    StarProjection.IsCentralStarProjection
      (cornerEmbed M w₀.property (isStarProjection_coe hw₀.isStarProjection) c) := by
  let hw₀' := isStarProjection_coe hw₀.isStarProjection
  refine isCentralStarProjection_iff.mpr ⟨isStarProjection_cornerEmbed hc.isStarProjection, ?_⟩
  intro a
  apply Subtype.ext
  change liftCornerOp w₀.val c.val * a.val = a.val * liftCornerOp w₀.val c.val
  let ca : cornerVonNeumannAlgebra M w₀.property hw₀' :=
    ⟨compressOp w₀.val a.val, compressOp_mem_cornerVonNeumannAlgebra w₀.property hw₀' a.property⟩
  have h1c : w₀.val * liftCornerOp w₀.val c.val = liftCornerOp w₀.val c.val :=
    (mul_liftCornerOp_eq hw₀' c.val).1
  have hc1 : liftCornerOp w₀.val c.val * w₀.val = liftCornerOp w₀.val c.val :=
    (mul_liftCornerOp_eq hw₀' c.val).2
  have hwa : w₀.val * a.val = a.val * w₀.val := congrArg Subtype.val (hw₀.mul_comm a).symm
  have hcomm_op : liftCornerOp w₀.val c.val * (w₀.val * a.val * w₀.val) =
      (w₀.val * a.val * w₀.val) * liftCornerOp w₀.val c.val := by
    rw [← liftCornerOp_compressOp hw₀' a.val]
    change liftCornerOp w₀.val c.val * liftCornerOp w₀.val ca.val =
      liftCornerOp w₀.val ca.val * liftCornerOp w₀.val c.val
    rw [← liftCornerOp_mul, ← liftCornerOp_mul]
    exact congrArg (liftCornerOp w₀.val) (congrArg Subtype.val (hc.mul_comm ca).symm)
  have hL : liftCornerOp w₀.val c.val * a.val =
      liftCornerOp w₀.val c.val * (w₀.val * a.val * w₀.val) := by
    calc liftCornerOp w₀.val c.val * a.val
        = (liftCornerOp w₀.val c.val * w₀.val) * a.val := by rw [hc1]
      _ = liftCornerOp w₀.val c.val * (w₀.val * a.val) := mul_assoc _ _ _
      _ = liftCornerOp w₀.val c.val * (w₀.val * w₀.val * a.val) := by rw [hw₀'.isIdempotentElem.eq]
      _ = liftCornerOp w₀.val c.val * (w₀.val * (w₀.val * a.val)) := by
          rw [mul_assoc w₀.val w₀.val a.val]
      _ = liftCornerOp w₀.val c.val * (w₀.val * (a.val * w₀.val)) := by rw [hwa]
      _ = liftCornerOp w₀.val c.val * (w₀.val * a.val * w₀.val) := by
          rw [← mul_assoc w₀.val a.val w₀.val]
  have hR : (w₀.val * a.val * w₀.val) * liftCornerOp w₀.val c.val =
      a.val * liftCornerOp w₀.val c.val := by
    calc (w₀.val * a.val * w₀.val) * liftCornerOp w₀.val c.val
        = (a.val * w₀.val * w₀.val) * liftCornerOp w₀.val c.val := by rw [hwa]
      _ = (a.val * (w₀.val * w₀.val)) * liftCornerOp w₀.val c.val := by
          rw [mul_assoc a.val w₀.val w₀.val]
      _ = (a.val * w₀.val) * liftCornerOp w₀.val c.val := by rw [hw₀'.isIdempotentElem.eq]
      _ = a.val * (w₀.val * liftCornerOp w₀.val c.val) := mul_assoc _ _ _
      _ = a.val * liftCornerOp w₀.val c.val := by rw [h1c]
  exact hL.trans (hcomm_op.trans hR)

lemma isTracialState_scaledPullback_corner {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ : τ.IsTracialState) {p : M} (hp : IsStarProjection p) (hp_pos : 0 < (τ p).re) :
    (scaledPullbackState τ (cornerEmbed M p.property (isStarProjection_coe hp))
      (inv_nonneg.mpr hp_pos.le)).IsTracialState := by
  let hp' := isStarProjection_coe hp
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hp_real : τ p = ((τ p).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hp).2
    rw [scaledPullbackState_apply, cornerEmbed_one_eq p.property hp']
    change (((τ p).re⁻¹ : ℝ) : ℂ) * τ p = 1
    conv_lhs => rhs; rw [hp_real]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hp_pos.ne', Complex.ofReal_one]
  · rw [scaledPullbackState_apply, scaledPullbackState_apply, nu_map_mul, nu_map_mul,
      hτ.map_mul_comm]

lemma isFaithful_scaledPullback_corner {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hfaith : τ.IsFaithful) {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p)
    {c : ℝ} (hc : 0 < c) :
    (scaledPullbackState τ (cornerEmbed M hpM hp) hc.le).IsFaithful := by
  intro x hx
  rw [scaledPullbackState_apply, nu_map_mul, nu_map_star] at hx
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hτ0 : τ (star (cornerEmbed M hpM hp x) * cornerEmbed M hpM hp x) = 0 :=
    (mul_eq_zero.mp hx).resolve_left hc0
  exact cornerEmbed_injective M hpM hp ((hfaith _ hτ0).trans (map_zero _).symm)

lemma isUltraweakNormLimit_scaledPullback_corner {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_ul : IsUltraweakNormLimit τ) {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p)
    {c : ℝ} (hc : 0 ≤ c) :
    IsUltraweakNormLimit (scaledPullbackState τ (cornerEmbed M hpM hp) hc) := by
  intro ε hε
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · refine ⟨0, Fin.elim0, Fin.elim0, fun x ↦ ?_⟩
    rw [scaledPullbackState_apply]
    simp only [Complex.ofReal_zero, zero_mul, Finset.univ_eq_empty, Submodule.coe_inner,
      Finset.sum_empty, sub_self, norm_zero, AddSubgroupClass.coe_norm]
    exact mul_nonneg hε.le (norm_nonneg x)
  · obtain ⟨n, η, ξ, happrox⟩ := hτ_ul (ε / c) (div_pos hε hc_pos)
    let P : H →L[ℂ] cornerSubspace p := (cornerSubspace p).orthogonalProjectionOnto
    let η' : Fin n → cornerSubspace p := fun i ↦ (c : ℂ) • P (η i)
    let ξ' : Fin n → cornerSubspace p := fun i ↦ P (ξ i)
    refine ⟨n, η', ξ', fun x ↦ ?_⟩
    have hinner : ∀ i : Fin n,
        ⟪η' i, x.val (ξ' i)⟫_ℂ = (c : ℂ) * ⟪η i, (cornerEmbed M hpM hp x).val (ξ i)⟫_ℂ := by
      intro i
      dsimp only [η', ξ']
      rw [inner_smul_left, Complex.conj_ofReal]
      congr 1
      change ⟪(cornerSubspace p).orthogonalProjectionOnto (η i), x.val (P (ξ i))⟫_ℂ =
        ⟪η i, (liftCornerOp p x.val) (ξ i)⟫_ℂ
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, liftCornerOp_apply]
    have hsum : ∑ i : Fin n, ⟪η' i, x.val (ξ' i)⟫_ℂ =
        (c : ℂ) * ∑ i : Fin n, ⟪η i, (cornerEmbed M hpM hp x).val (ξ i)⟫_ℂ := by
      simp_rw [hinner, ← Finset.mul_sum]
    have hp_norm : ‖p‖ ≤ 1 := by
      have h := CStarRing.norm_star_mul_self (x := p)
      rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h
      nlinarith [norm_nonneg p]
    have hP_le : ∀ v : H, ‖P v‖ ≤ ‖v‖ := fun v ↦ by
      change ‖(cornerSubspace p).starProjection v‖ ≤ ‖v‖
      rw [starProjection_cornerSubspace_eq hp]
      exact (p.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg v) hp_norm)
    have hnorm_ι : ‖cornerEmbed M hpM hp x‖ ≤ ‖x‖ := by
      change ‖liftCornerOp p x.val‖ ≤ ‖x.val‖
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x.val) fun v ↦ ?_
      rw [liftCornerOp_apply]
      calc ‖((x.val (P v) : cornerSubspace p) : H)‖
          = ‖x.val (P v)‖ := rfl
        _ ≤ ‖x.val‖ * ‖P v‖ := x.val.le_opNorm _
        _ ≤ ‖x.val‖ * ‖v‖ := mul_le_mul_of_nonneg_left (hP_le v) (norm_nonneg x.val)
    rw [scaledPullbackState_apply, hsum, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le]
    calc c * ‖τ (cornerEmbed M hpM hp x) -
          ∑ i : Fin n, ⟪η i, (cornerEmbed M hpM hp x).val (ξ i)⟫_ℂ‖
        ≤ c * ((ε / c) * ‖cornerEmbed M hpM hp x‖) :=
          mul_le_mul_of_nonneg_left (happrox (cornerEmbed M hpM hp x)) hc_pos.le
      _ = ε * ‖cornerEmbed M hpM hp x‖ := by field_simp [hc_pos.ne']
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_left hnorm_ι hε.le

lemma no_abelian_corner {M : VonNeumannAlgebra H}
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {p : H →L[ℂ] H} (hpM : p ∈ M) (hp : IsStarProjection p) :
    ∀ q : cornerVonNeumannAlgebra M hpM hp, StarProjection.IsAbelianProjection q → q = 0 := by
  intro q hq
  let ι := cornerEmbed M hpM hp
  have hqM : StarProjection.IsAbelianProjection (ι q) := by
    refine ⟨isStarProjection_cornerEmbed hq.1, fun x y ↦ ?_⟩
    let cx : cornerVonNeumannAlgebra M hpM hp :=
      ⟨compressOp p x.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp x.property⟩
    let cy : cornerVonNeumannAlgebra M hpM hp :=
      ⟨compressOp p y.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp y.property⟩
    have hmul : ∀ z : M, ι q * z * ι q =
        ι (q * ⟨compressOp p z.val,
          compressOp_mem_cornerVonNeumannAlgebra hpM hp z.property⟩ * q) := by
      intro z
      have hqp1 : ι q * ⟨p, hpM⟩ = ι q := by
        rw [← cornerEmbed_one_eq hpM hp, ← nu_map_mul, mul_one]
      have h1pq : ⟨p, hpM⟩ * ι q = ι q := by
        rw [← cornerEmbed_one_eq hpM hp, ← nu_map_mul, one_mul]
      have hcomp : ⟨p, hpM⟩ * z * ⟨p, hpM⟩ =
          ι ⟨compressOp p z.val, compressOp_mem_cornerVonNeumannAlgebra hpM hp z.property⟩ := by
        apply Subtype.ext
        exact (liftCornerOp_compressOp hp z.val).symm
      rw [nu_map_mul, nu_map_mul, ← hcomp]
      calc ι q * z * ι q = (ι q * ⟨p, hpM⟩) * z * (⟨p, hpM⟩ * ι q) := by rw [hqp1, h1pq]
        _ = ι q * (⟨p, hpM⟩ * z * ⟨p, hpM⟩) * ι q := by simp only [mul_assoc]
    rw [hmul x, hmul y, ← nu_map_mul, hq.2 cx cy, nu_map_mul]
  exact cornerEmbed_injective M hpM hp ((hno_ab (ι q) hqM).trans (map_zero ι).symm)

lemma centralSliceMap_isTracialState {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) {c : M}
    (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) :
    (centralSliceMap hc hc_pos).IsTracialState := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hc_real : τ c = ((τ c).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hc.isStarProjection).2
    change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * 1) = 1
    rw [mul_one]
    conv_lhs => rhs; rw [hc_real]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
  · change (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (x * y)) =
      (((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (y * x))
    congr 1
    calc τ (c * (x * y)) = τ ((c * x) * y) := by rw [mul_assoc]
      _ = τ (y * (c * x)) := hτ_tr.map_mul_comm _ _
      _ = τ (c * (y * x)) := by rw [← mul_assoc, hc.mul_comm y, mul_assoc]

lemma norm_toGNS_centralSliceMap_mul_left {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re) (x : M) :
    ‖τ.toGNS (c * x)‖ ^ 2 = (τ c).re * ‖(centralSliceMap hc hc_pos).toGNS x‖ ^ 2 := by
  rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu]
  change (τ (star (c * x) * (c * x))).re =
    (τ c).re * ((((τ c).re⁻¹ : ℝ) : ℂ) * τ (c * (star x * x))).re
  have hcx : star (c * x) * (c * x) = c * (star x * x) := by
    calc star (c * x) * (c * x)
        = (star x * c) * (c * x) := by rw [star_mul, hc.isStarProjection.isSelfAdjoint.star_eq]
      _ = star x * (c * c) * x := by simp only [mul_assoc]
      _ = star x * c * x := by rw [hc.isStarProjection.isIdempotentElem.eq]
      _ = (c * star x) * x := by rw [hc.mul_comm (star x)]
      _ = c * (star x * x) := mul_assoc _ _ _
  rw [hcx, Complex.re_ofReal_mul, ← mul_assoc ((τ c).re),
    mul_inv_cancel₀ hc_pos.ne', one_mul]

lemma norm_toGNS_sub_of_central_mul {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    {x : M} (hcx : c * x = x) :
    ‖τ.toGNS x‖ ^ 2 = (τ c).re * ‖(centralSliceMap hc hc_pos).toGNS x‖ ^ 2 := by
  conv_lhs => rw [← hcx]
  exact norm_toGNS_centralSliceMap_mul_left hc hc_pos x

end CornerAndSliceHelpers

section UpperCutAndGeneralBisection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Given `h ≥ 0` and `δ_cut > 0`, `w₀ := spectralProjLe (centerTrace h) ((τ h).re + δ_cut)`
is a nonzero central projection with `τ (w' * h) ≤ ((τ h).re + δ_cut) * τ w'` for every
central projection `w' ≤ w₀`. -/
lemma exists_nonzero_upper_spectral_cut {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful) (hτ_ul : IsUltraweakNormLimit τ)
    {h : M} (hh : 0 ≤ h) {δ_cut : ℝ} (hδ : 0 < δ_cut) :
    ∃ w₀ : M, StarProjection.IsCentralStarProjection w₀ ∧ w₀ ≠ 0 ∧
      0 < (τ w₀).re ∧
      ∀ w' : M, StarProjection.IsCentralStarProjection w' → StarProjection.ProjLe w' w₀ →
        (τ (w' * h)).re ≤ ((τ h).re + δ_cut) * (τ w').re := by
  let E := centerTrace hτ_tr hfaith hτ_ul
  let a : M := E h
  have ha_nn : 0 ≤ a := map_nonneg E hh
  have ha_cent : IsCentral a := centerTrace_central hτ_tr hfaith hτ_ul h
  let μ : ℝ := (τ h).re + δ_cut
  let w₀ : M := spectralProjLe a ha_nn μ
  have hw₀ : StarProjection.IsCentralStarProjection w₀ :=
    isCentralStarProjection_spectralProjLe ha_nn ha_cent μ
  have hw₀_ne0 : w₀ ≠ 0 := by
    intro h0
    let e : M := spectralProjGt a ha_nn μ
    have he1 : e = 1 := by simp [e, spectralProjGt_def, w₀, h0]
    have hlo : (μ : ℂ) • e ≤ e * a * e := le_spectralProjGt_mul a ha_nn μ
    rw [he1, one_mul, mul_one] at hlo
    have hτ_le := (Complex.le_def.mp (OrderHomClass.mono τ hlo)).1
    rw [map_smul, hτ_tr.map_one, smul_eq_mul, mul_one, Complex.ofReal_re] at hτ_le
    have hτa_eq : τ a = τ h := trace_centerTrace hτ_tr hfaith hτ_ul h
    rw [hτa_eq] at hτ_le
    dsimp only [μ] at hτ_le
    linarith
  have hw₀_pos : 0 < (τ w₀).re := by
    by_contra hle
    push Not at hle
    have hnn := (positiveLinearMap_map_proj_nonneg_im_zero τ hw₀.isStarProjection).1
    have him := (positiveLinearMap_map_proj_nonneg_im_zero τ hw₀.isStarProjection).2
    have hre0 : (τ w₀).re = 0 := le_antisymm hle hnn
    have hτ0 : τ (star w₀ * w₀) = 0 := by
      rw [hw₀.isStarProjection.isSelfAdjoint.star_eq, hw₀.isStarProjection.isIdempotentElem.eq]
      exact Complex.ext hre0 him
    exact hw₀_ne0 (hfaith w₀ hτ0)
  refine ⟨w₀, hw₀, hw₀_ne0, hw₀_pos, fun w' hw' hw'_le ↦ ?_⟩
  have hup := spectralProjLe_mul_le a ha_nn μ
  have hconj : star w' * (w₀ * a * w₀) * w' ≤ star w' * ((μ : ℂ) • w₀) * w' := by
    have hdiff := star_left_conjugate_nonneg (sub_nonneg.mpr hup) w'
    simpa only [mul_sub, sub_mul, sub_nonneg] using hdiff
  have hw'w₀ : w' * w₀ = w' := hw'_le.mul_eq
  have hw₀w' : w₀ * w' = w' := by rw [← hw₀.mul_comm w', hw'w₀]
  have hL : star w' * (w₀ * a * w₀) * w' = w' * a := by
    calc star w' * (w₀ * a * w₀) * w'
        = (w' * w₀) * a * (w₀ * w') := by
          rw [hw'.isStarProjection.isSelfAdjoint.star_eq]; simp only [mul_assoc]
      _ = w' * a * w' := by rw [hw'w₀, hw₀w']
      _ = w' * w' * a := by rw [mul_assoc, hw'.mul_comm a, ← mul_assoc]
      _ = w' * a := by rw [hw'.isStarProjection.isIdempotentElem.eq]
  have hR : star w' * ((μ : ℂ) • w₀) * w' = (μ : ℂ) • w' := by
    rw [hw'.isStarProjection.isSelfAdjoint.star_eq, mul_smul_comm, smul_mul_assoc, hw'w₀,
      hw'.isStarProjection.isIdempotentElem.eq]
  rw [hL, hR] at hconj
  have hτ_le := (Complex.le_def.mp (OrderHomClass.mono τ hconj)).1
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hτ_le
  have hτ_wa : τ (w' * a) = τ (w' * h) :=
    trace_mul_centerTrace hτ_tr hfaith hτ_ul (isCentralStarProjection_iff.mp hw').2 h
  rw [hτ_wa] at hτ_le
  exact hτ_le

private lemma sa_rescaled_bounds {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {s : M} (hs : IsSelfAdjoint s) {B : ℝ} (hB_pos : 0 < B) (hsB : ‖s‖ ≤ B) :
    let r : M := ((1 / 2 : ℝ) : ℂ) • ((1 : M) + ((B⁻¹ : ℝ) : ℂ) • s)
    (∀ w : M, StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * r)).re ∧ (τ (w * r)).re ≤ (τ w).re) ∧
    (∀ w : M, (τ (w * s)).re = (2 * B) * (τ (w * r)).re - B * (τ w).re) := by
  intro r
  let y : M := ((B⁻¹ : ℝ) : ℂ) • s
  have hy_sa : IsSelfAdjoint y := by
    change star (((B⁻¹ : ℝ) : ℂ) • s) = ((B⁻¹ : ℝ) : ℂ) • s
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, hs.star_eq]
  have hy_norm : ‖y‖ ≤ 1 := by
    dsimp only [y]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le)]
    calc B⁻¹ * ‖s‖ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left hsB (inv_nonneg.mpr hB_pos.le)
      _ = 1 := inv_mul_cancel₀ hB_pos.ne'
  have hle_y1 : ((‖y‖ : ℝ) : ℂ) • (1 : M) ≤ (1 : M) := by
    have hdiff : (1 : M) - ((‖y‖ : ℝ) : ℂ) • (1 : M) = ((1 - ‖y‖ : ℝ) : ℂ) • (1 : M) := by
      rw [Complex.ofReal_sub, sub_smul, Complex.ofReal_one, one_smul]
    rw [← sub_nonneg, hdiff]
    exact smul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr hy_norm)) zero_le_one
  have hr_ge0 : 0 ≤ r := by
    have h1 := (neg_le_neg hle_y1).trans (neg_norm_smul_one_le_of_isSelfAdjoint hy_sa)
    rw [neg_le_iff_add_nonneg, add_comm] at h1
    exact smul_nonneg (Complex.zero_le_real.mpr (by positivity)) h1
  have hr_le1 : r ≤ 1 := by
    have h3 : (1 : M) + y ≤ (2 : ℂ) • (1 : M) := by
      have hy_le : y ≤ (1 : M) := (le_norm_smul_one_of_isSelfAdjoint hy_sa).trans hle_y1
      rw [two_smul]
      exact add_le_add_right hy_le 1
    have hr_le := smul_le_smul_of_nonneg_left h3
      (Complex.zero_le_real.mpr (by positivity : (0 : ℝ) ≤ 1 / 2))
    simpa only [smul_smul, show ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 by norm_num, one_smul] using hr_le
  refine ⟨fun w hw ↦ ?_, fun w ↦ ?_⟩
  · have hwr_nn : 0 ≤ w * r := by
      have h : w * r = star w * r * w := by
        rw [hw.isStarProjection.isSelfAdjoint.star_eq, mul_assoc, hw.mul_comm r, ← mul_assoc,
          hw.isStarProjection.isIdempotentElem.eq]
      rw [h]
      exact star_left_conjugate_nonneg hr_ge0 w
    have hwr_le : w * r ≤ w := by
      have h : w - w * r = star w * (1 - r) * w := by
        rw [hw.isStarProjection.isSelfAdjoint.star_eq, mul_sub, sub_mul, mul_one, mul_assoc,
          hw.mul_comm r, ← mul_assoc, hw.isStarProjection.isIdempotentElem.eq]
      rw [← sub_nonneg, h]
      exact star_left_conjugate_nonneg (sub_nonneg.mpr hr_le1) w
    have h1 := (Complex.le_def.mp (OrderHomClass.mono τ hwr_nn)).1
    have h2 := (Complex.le_def.mp (OrderHomClass.mono τ hwr_le)).1
    rw [map_zero, Complex.zero_re] at h1
    exact ⟨h1, h2⟩
  · have hw_eq : w * s = ((2 * B : ℝ) : ℂ) • (w * r) - (B : ℂ) • w := by
      dsimp only [r, y]
      rw [mul_smul_comm, smul_smul,
        show ((2 * B : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) = (B : ℂ) by push_cast; ring,
        mul_add, mul_one, mul_smul_comm, smul_add, smul_smul,
        show (B : ℂ) * ((B⁻¹ : ℝ) : ℂ) = 1 by norm_cast; exact mul_inv_cancel₀ hB_pos.ne',
        one_smul, add_sub_cancel_left]
    rw [hw_eq, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, Complex.sub_re,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul]

private lemma positiveLinearMap_map_sa_im_zero' {M : VonNeumannAlgebra H} (τ : M →ₚ[ℂ] ℂ)
    {a : M} (ha : IsSelfAdjoint a) : (τ a).im = 0 := by
  have h := sa_posDecomp_step ha
  let p₁ : M := (1 / 2 : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M) + a)
  let p₂ : M := (1 / 2 : ℂ) • (((‖a‖ : ℝ) : ℂ) • (1 : M) - a)
  have h1 : (τ p₁).im = 0 := (Complex.le_def.mp (τ.map_nonneg h.1)).2.symm
  have h2 : (τ p₂).im = 0 := (Complex.le_def.mp (τ.map_nonneg h.2.1)).2.symm
  rw [h.2.2.1, map_sub, Complex.sub_im, h1, h2, sub_zero]

/-- General bounded central bisection partition of unity: for any finite family `x : Fin K → M`,
`η > 0`, and `δ > 0`, produces pairwise orthogonal nonzero central projections `c : Fin R → M`
with `(τ (1 - ∑ i, c i)).re < η` on which the central slice values of every `x j` vary by at most
`δ` across all nonzero central subprojections `w' ≤ c i`. -/
lemma exists_central_partition_osc_le_general {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ) {K : ℕ} (x : Fin K → M)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (R : ℕ) (c : Fin R → M),
      (∀ i, StarProjection.IsCentralStarProjection (c i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → c i₁ * c i₂ = 0) ∧
      (∀ i, 0 < (τ (c i)).re) ∧
      (τ (1 - ∑ i : Fin R, c i)).re < η ∧
      ∀ (i : Fin R) (w' : M), StarProjection.IsCentralStarProjection w' →
        0 < (τ w').re → StarProjection.ProjLe w' (c i) →
        ∀ j : Fin K,
          ‖(((τ w').re⁻¹ : ℝ) : ℂ) * τ (w' * x j) -
            (((τ (c i)).re⁻¹ : ℝ) : ℂ) * τ (c i * x j)‖ ≤ δ := by
  let x_re : Fin K → M := fun j ↦ (1 / 2 : ℂ) • (x j + star (x j))
  let x_im : Fin K → M := fun j ↦ (-(Complex.I / 2)) • (x j - star (x j))
  have hx_re_sa : ∀ j, IsSelfAdjoint (x_re j) := fun j ↦ posDecomp_re_sa (x j)
  have hx_im_sa : ∀ j, IsSelfAdjoint (x_im j) := fun j ↦ posDecomp_im_sa (x j)
  have hx_decomp : ∀ j, x j = x_re j + Complex.I • x_im j := fun j ↦ posDecomp_re_add_I_mul_im (x j)
  let B : ℝ := ∑ j : Fin K, ‖x j‖ + 1
  have hB_pos : 0 < B := by positivity
  have hx_re_bnd : ∀ j, ‖x_re j‖ ≤ B := fun j ↦ by
    have h1 : ‖x_re j‖ ≤ ‖x j‖ := by
      dsimp only [x_re]
      rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hadd := norm_add_le (x j) (star (x j))
      rw [norm_star] at hadd
      linarith
    have hle : ‖x j‖ ≤ ∑ j' : Fin K, ‖x j'‖ :=
      Finset.single_le_sum (fun j' _ ↦ norm_nonneg (x j')) (Finset.mem_univ j)
    linarith
  have hx_im_bnd : ∀ j, ‖x_im j‖ ≤ B := fun j ↦ by
    have h1 : ‖x_im j‖ ≤ ‖x j‖ := by
      dsimp only [x_im]
      rw [norm_smul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat]
      have hsub := norm_sub_le (x j) (star (x j))
      rw [norm_star] at hsub
      linarith
    have hle : ‖x j‖ ≤ ∑ j' : Fin K, ‖x j'‖ :=
      Finset.single_le_sum (fun j' _ ↦ norm_nonneg (x j')) (Finset.mem_univ j)
    linarith
  let r_re : Fin K → M := fun j ↦ ((1 / 2 : ℝ) : ℂ) • ((1 : M) + ((B⁻¹ : ℝ) : ℂ) • x_re j)
  let r_im : Fin K → M := fun j ↦ ((1 / 2 : ℝ) : ℂ) • ((1 : M) + ((B⁻¹ : ℝ) : ℂ) • x_im j)
  let r : Fin K ⊕ Fin K → M := Sum.elim r_re r_im
  let eqF : Fin (Fintype.card (Fin K ⊕ Fin K)) ≃ (Fin K ⊕ Fin K) :=
    (Fintype.equivFin (Fin K ⊕ Fin K)).symm
  let rF : Fin (Fintype.card (Fin K ⊕ Fin K)) → M := fun k ↦ r (eqF k)
  have hrF_bnds : ∀ (k : Fin (Fintype.card (Fin K ⊕ Fin K))) (w : M),
      StarProjection.IsCentralStarProjection w →
      0 ≤ (τ (w * rF k)).re ∧ (τ (w * rF k)).re ≤ (τ w).re := by
    intro k w hw
    rcases hk : eqF k with j | j
    · simpa only [rF, hk, r, Sum.elim_inl] using
        (sa_rescaled_bounds τ (hx_re_sa j) hB_pos (hx_re_bnd j)).1 w hw
    · simpa only [rF, hk, r, Sum.elim_inr] using
        (sa_rescaled_bounds τ (hx_im_sa j) hB_pos (hx_im_bnd j)).1 w hw
  set δ₀ : ℝ := δ / (8 * B)
  have hδ₀ : 0 < δ₀ := by positivity
  have abs_le_of_mul_pos : ∀ {a b : ℝ}, 0 < b → (|a * b| ≤ b * δ₀ ↔ |a| ≤ δ₀) :=
    fun {a b} hb ↦ by rw [abs_mul, abs_of_pos hb, mul_comm, mul_le_mul_iff_right₀ hb]
  obtain ⟨R, c, val, hc, hc0, hc_orth, _, hc_osc, hrem⟩ :=
    exists_central_partition_osc_le hτ_tr hfaith hτ_ul rF hrF_bnds hη hδ₀
  have hc_pos : ∀ i : Fin R, 0 < (τ (c i)).re := fun i ↦
    re_pos_of_isStarProjection_ne_zero hfaith (hc i).isStarProjection (hc0 i)
  refine ⟨R, c, hc, hc0, hc_orth, hc_pos, hrem, fun i w' hw' hw'_pos hw'_le j ↦ ?_⟩
  have hosc_re : |(τ (w' * r_re j)).re / (τ w').re -
      (τ (c i * r_re j)).re / (τ (c i)).re| ≤ 2 * δ₀ := by
    let k : Fin (Fintype.card (Fin K ⊕ Fin K)) := eqF.symm (Sum.inl j)
    have hrF_eq : rF k = r_re j := by simp [rF, k, r]
    have h1 := hc_osc i k w' hw' hw'_le
    have h2 := hc_osc i k (c i) (hc i) (StarProjection.projLe_refl (hc i).isStarProjection)
    rw [hrF_eq] at h1 h2
    have h1' : |(τ (w' * r_re j)).re / (τ w').re - val i k| ≤ δ₀ := by
      rw [← abs_le_of_mul_pos hw'_pos, sub_mul, div_mul_cancel₀ _ hw'_pos.ne']
      simpa only [mul_comm] using h1
    have h2' : |(τ (c i * r_re j)).re / (τ (c i)).re - val i k| ≤ δ₀ := by
      rw [← abs_le_of_mul_pos (hc_pos i), sub_mul, div_mul_cancel₀ _ (hc_pos i).ne']
      simpa only [mul_comm] using h2
    calc |(τ (w' * r_re j)).re / (τ w').re - (τ (c i * r_re j)).re / (τ (c i)).re|
        = |((τ (w' * r_re j)).re / (τ w').re - val i k) -
            ((τ (c i * r_re j)).re / (τ (c i)).re - val i k)| := by ring_nf
      _ ≤ |(τ (w' * r_re j)).re / (τ w').re - val i k| +
            |(τ (c i * r_re j)).re / (τ (c i)).re - val i k| := abs_sub _ _
      _ ≤ δ₀ + δ₀ := add_le_add h1' h2'
      _ = 2 * δ₀ := by ring
  have hosc_im : |(τ (w' * r_im j)).re / (τ w').re -
      (τ (c i * r_im j)).re / (τ (c i)).re| ≤ 2 * δ₀ := by
    let k : Fin (Fintype.card (Fin K ⊕ Fin K)) := eqF.symm (Sum.inr j)
    have hrF_eq : rF k = r_im j := by simp [rF, k, r]
    have h1 := hc_osc i k w' hw' hw'_le
    have h2 := hc_osc i k (c i) (hc i) (StarProjection.projLe_refl (hc i).isStarProjection)
    rw [hrF_eq] at h1 h2
    have h1' : |(τ (w' * r_im j)).re / (τ w').re - val i k| ≤ δ₀ := by
      rw [← abs_le_of_mul_pos hw'_pos, sub_mul, div_mul_cancel₀ _ hw'_pos.ne']
      simpa only [mul_comm] using h1
    have h2' : |(τ (c i * r_im j)).re / (τ (c i)).re - val i k| ≤ δ₀ := by
      rw [← abs_le_of_mul_pos (hc_pos i), sub_mul, div_mul_cancel₀ _ (hc_pos i).ne']
      simpa only [mul_comm] using h2
    calc |(τ (w' * r_im j)).re / (τ w').re - (τ (c i * r_im j)).re / (τ (c i)).re|
        = |((τ (w' * r_im j)).re / (τ w').re - val i k) -
            ((τ (c i * r_im j)).re / (τ (c i)).re - val i k)| := by ring_nf
      _ ≤ |(τ (w' * r_im j)).re / (τ w').re - val i k| +
            |(τ (c i * r_im j)).re / (τ (c i)).re - val i k| := abs_sub _ _
      _ ≤ δ₀ + δ₀ := add_le_add h1' h2'
      _ = 2 * δ₀ := by ring
  have hsa_mul : ∀ {w s : M}, StarProjection.IsCentralStarProjection w → IsSelfAdjoint s →
      IsSelfAdjoint (w * s) := fun {w s} hw hs ↦ by
    change star (w * s) = w * s
    rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq, hs.star_eq, hw.mul_comm]
  have hslice_eq : ∀ {w : M} (hw : StarProjection.IsCentralStarProjection w)
      (hw_pos : 0 < (τ w).re),
      (((τ w).re⁻¹ : ℝ) : ℂ) * τ (w * x j) =
      (((2 * B) * ((τ (w * r_re j)).re / (τ w).re) - B : ℝ) : ℂ) +
      Complex.I * (((2 * B) * ((τ (w * r_im j)).re / (τ w).re) - B : ℝ) : ℂ) := by
    intro w hw hw_pos
    have hre_sa := hsa_mul hw (hx_re_sa j)
    have him_sa := hsa_mul hw (hx_im_sa j)
    have hτ_re_real : τ (w * x_re j) = ((τ (w * x_re j)).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_sa_im_zero' τ hre_sa)
    have hτ_im_real : τ (w * x_im j) = ((τ (w * x_im j)).re : ℂ) :=
      Complex.ext rfl (positiveLinearMap_map_sa_im_zero' τ him_sa)
    have hdecomp_w : w * x j = w * x_re j + Complex.I • (w * x_im j) := by
      rw [hx_decomp j, mul_add, mul_smul_comm Complex.I]
    have h1 : (((τ w).re⁻¹ : ℝ) : ℂ) * τ (w * x j) =
        (((τ w).re⁻¹ * (τ (w * x_re j)).re : ℝ) : ℂ) +
        Complex.I * (((τ w).re⁻¹ * (τ (w * x_im j)).re : ℝ) : ℂ) := by
      conv_lhs => rw [hdecomp_w, map_add, map_smul, smul_eq_mul, hτ_re_real, hτ_im_real]
      rw [Complex.ofReal_mul, Complex.ofReal_mul]
      ring
    have hre_val : (τ w).re⁻¹ * (τ (w * x_re j)).re =
        (2 * B) * ((τ (w * r_re j)).re / (τ w).re) - B := by
      rw [(sa_rescaled_bounds τ (hx_re_sa j) hB_pos (hx_re_bnd j)).2 w]
      dsimp only [r_re]; field_simp [hw_pos.ne']
    have him_val : (τ w).re⁻¹ * (τ (w * x_im j)).re =
        (2 * B) * ((τ (w * r_im j)).re / (τ w).re) - B := by
      rw [(sa_rescaled_bounds τ (hx_im_sa j) hB_pos (hx_im_bnd j)).2 w]
      dsimp only [r_im]; field_simp [hw_pos.ne']
    rw [h1, hre_val, him_val]
  rw [hslice_eq hw' hw'_pos, hslice_eq (hc i) (hc_pos i)]
  have hdiff : ((((2 * B) * ((τ (w' * r_re j)).re / (τ w').re) - B : ℝ) : ℂ) +
      Complex.I * (((2 * B) * ((τ (w' * r_im j)).re / (τ w').re) - B : ℝ) : ℂ)) -
      ((((2 * B) * ((τ (c i * r_re j)).re / (τ (c i)).re) - B : ℝ) : ℂ) +
      Complex.I * (((2 * B) * ((τ (c i * r_im j)).re / (τ (c i)).re) - B : ℝ) : ℂ)) =
      ((((2 * B) * ((τ (w' * r_re j)).re / (τ w').re -
        (τ (c i * r_re j)).re / (τ (c i)).re) : ℝ) : ℂ) +
      Complex.I * (((2 * B) * ((τ (w' * r_im j)).re / (τ w').re -
        (τ (c i * r_im j)).re / (τ (c i)).re) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hdiff]
  calc ‖(((2 * B) * ((τ (w' * r_re j)).re / (τ w').re -
          (τ (c i * r_re j)).re / (τ (c i)).re) : ℝ) : ℂ) +
        Complex.I * (((2 * B) * ((τ (w' * r_im j)).re / (τ w').re -
          (τ (c i * r_im j)).re / (τ (c i)).re) : ℝ) : ℂ)‖
      ≤ ‖(((2 * B) * ((τ (w' * r_re j)).re / (τ w').re -
          (τ (c i * r_re j)).re / (τ (c i)).re) : ℝ) : ℂ)‖ +
        ‖Complex.I * (((2 * B) * ((τ (w' * r_im j)).re / (τ w').re -
          (τ (c i * r_im j)).re / (τ (c i)).re) : ℝ) : ℂ)‖ := norm_add_le _ _
    _ = (2 * B) * |(τ (w' * r_re j)).re / (τ w').re - (τ (c i * r_re j)).re / (τ (c i)).re| +
        (2 * B) * |(τ (w' * r_im j)).re / (τ w').re - (τ (c i * r_im j)).re / (τ (c i)).re| := by
        simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg hB_pos.le, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 * B) * (2 * δ₀) + (2 * B) * (2 * δ₀) := by gcongr
    _ = δ := by dsimp only [δ₀]; field_simp [hB_pos.ne']; ring

end UpperCutAndGeneralBisection

section ContractiveFolner

variable {B : Type*} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma bessel_contraction_matrix {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {k' : ℕ} {ξ : Fin k' → E} (hξ_on : ∀ r s, ⟪ξ r, ξ s⟫_ℂ = if r = s then 1 else 0)
    {U : E →L[ℂ] E} (hU : ‖U‖ ≤ 1) (v : Fin k' → ℂ) :
    ∑ r : Fin k', ‖∑ s : Fin k', ⟪ξ r, U (ξ s)⟫_ℂ * v s‖ ^ 2 ≤ ∑ r : Fin k', ‖v r‖ ^ 2 := by
  let x : E := ∑ s : Fin k', v s • ξ s
  let y : E := U x
  have hrow : ∀ r : Fin k', ∑ s : Fin k', ⟪ξ r, U (ξ s)⟫_ℂ * v s = ⟪ξ r, y⟫_ℂ := fun r ↦ by
    dsimp only [y, x]
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  simp_rw [hrow]
  let z : E := ∑ r : Fin k', ⟪ξ r, y⟫_ℂ • ξ r
  have hz_inner_y : ⟪z, y⟫_ℂ = ∑ r : Fin k', (starRingEnd ℂ ⟪ξ r, y⟫_ℂ) * ⟪ξ r, y⟫_ℂ := by
    dsimp only [z]; rw [sum_inner]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [inner_smul_left]
  have hy_inner_z : ⟪y, z⟫_ℂ = ∑ r : Fin k', (starRingEnd ℂ ⟪ξ r, y⟫_ℂ) * ⟪ξ r, y⟫_ℂ := by
    dsimp only [z]; rw [inner_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_smul_right, mul_comm]
    congr 1
    exact (inner_conj_symm (𝕜 := ℂ) y (ξ r)).symm
  have hz_norm_sq : ⟪z, z⟫_ℂ = ∑ r : Fin k', (starRingEnd ℂ ⟪ξ r, y⟫_ℂ) * ⟪ξ r, y⟫_ℂ := by
    dsimp only [z]; rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_smul_left, inner_smul_right, hξ_on r r]; simp
    · intro s _ hsr
      rw [inner_smul_left, inner_smul_right, hξ_on r s]
      simp [hsr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hpyth : (⟪y - z, y - z⟫_ℂ).re = ‖y‖ ^ 2 - ∑ r : Fin k', ‖⟪ξ r, y⟫_ℂ‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hz_inner_y, hy_inner_z, hz_norm_sq]
    have hsum_sq : (∑ r : Fin k', (starRingEnd ℂ ⟪ξ r, y⟫_ℂ) * ⟪ξ r, y⟫_ℂ).re =
        ∑ r : Fin k', ‖⟪ξ r, y⟫_ℂ‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.sub_re, Complex.sub_re, Complex.sub_re, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq, RCLike.re_eq_complex_re, hsum_sq]
    ring
  have hnn : 0 ≤ (⟪y - z, y - z⟫_ℂ).re := by
    change 0 ≤ RCLike.re ⟪y - z, y - z⟫_ℂ
    exact inner_self_nonneg
  have hbessel : ∑ r : Fin k', ‖⟪ξ r, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by linarith
  have hx_norm_sq : ‖x‖ ^ 2 = ∑ r : Fin k', ‖v r‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, RCLike.re_eq_complex_re]
    dsimp only [x]
    rw [sum_inner, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single r]
    · rw [inner_smul_left, inner_smul_right, hξ_on r r]
      simp only [↓reduceIte, mul_one, mul_comm (starRingEnd ℂ (v r)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    · intro s _ hsr
      rw [inner_smul_left, inner_smul_right, hξ_on r s]
      simp [hsr.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hy_le : ‖y‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h1 : ‖y‖ ≤ ‖x‖ := (U.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hU)
    exact pow_le_pow_left₀ (norm_nonneg y) h1 2
  exact hbessel.trans (hy_le.trans_eq hx_norm_sq)

lemma quantized_folner_contractive_from_hypertrace (τ : B →ₚ[ℂ] ℂ)
    {Φ : (τ.GNS →L[ℂ] τ.GNS) →ₚ[ℂ] ℂ} (hΦ1 : Φ 1 = 1)
    (hΦ_tr : ∀ x : B, Φ (τ.gnsStarAlgHom x) = τ x)
    (hΦ_comm : ∀ (x : B) (S : τ.GNS →L[ℂ] τ.GNS),
      Φ (τ.gnsStarAlgHom x * S) = Φ (S * τ.gnsStarAlgHom x))
    {m : ℕ} {u : Fin m → B} (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    (h1B : ‖(1 : B)‖ ≤ 1) {h : B} (hh : 0 ≤ h) {δ_F η_F ρ_want : ℝ}
    (hδ : 0 < δ_F) (hη : 0 < η_F) (hρw : 0 < ρ_want) :
    ∃ (k' : ℕ) (a : Fin k' → B) (lam : Fin m → Fin k' → Fin k' → ℂ) (ρ : ℝ),
      0 < k' ∧ (∀ j, ‖u j‖ ≤ 1) ∧ 0 < ρ ∧ 3 * ρ ≤ ρ_want ∧
      (∀ (j : Fin m) (v : Fin k' → ℂ),
        ∑ r : Fin k', ‖∑ s : Fin k', lam j r s * v s‖ ^ 2 ≤ ∑ r : Fin k', ‖v r‖ ^ 2) ∧
      (∀ r s, ‖τ (star (a r) * a s) - (if r = s then 1 else 0)‖ ≤ 3 * ρ) ∧
      (∑ s : Fin k', (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ_F / 3) * (k' : ℝ)) ∧
      (∑ j : Fin m, ∑ s : Fin k',
        (τ (star (u j * a s - ∑ r : Fin k', lam j r s • a r) *
          (u j * a s - ∑ r : Fin k', lam j r s • a r))).re ≤ η_F * (k' : ℝ)) := by
  let _ := h1B
  have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ by
    have hsq := CStarRing.norm_star_mul_self (x := u j)
    rw [(hu j).1] at hsq
    nlinarith [norm_nonneg (u j)]
  let U : Fin m → τ.GNS →L[ℂ] τ.GNS := fun j ↦ τ.gnsStarAlgHom (u j)
  have hU_unit : ∀ j, star (U j) * U j = 1 ∧ U j * star (U j) = 1 := fun j ↦
    ⟨by rw [← map_star, ← map_mul, (hu j).1, map_one],
     by rw [← map_star, ← map_mul, (hu j).2, map_one]⟩
  have hU_norm : ∀ j, ‖U j‖ ≤ 1 := fun j ↦
    (NonUnitalStarAlgHom.norm_apply_le _ (u j)).trans (hu_norm j)
  let H₀ : τ.GNS →L[ℂ] τ.GNS := τ.gnsStarAlgHom h
  have hH₀_nn : 0 ≤ H₀ := map_nonneg τ.gnsStarAlgHom hh
  obtain ⟨k', ξ, hk'_pos, hξ_on, hξ_H, hξ_def⟩ :=
    exists_folner_orthonormal_family U hU_unit H₀ hH₀_nn Φ hΦ1
      (fun j S ↦ hΦ_comm (u j) S) (div_pos hδ (by norm_num : (0 : ℝ) < 3))
      (div_pos hη (by norm_num : (0 : ℝ) < 4))
  rw [hΦ_tr h] at hξ_H
  let lam : Fin m → Fin k' → Fin k' → ℂ := fun j r s ↦ ⟪ξ r, U j (ξ s)⟫_ℂ
  have hξ_norm : ∀ r : Fin k', ‖ξ r‖ = 1 := fun r ↦ by
    have hsq : ‖ξ r‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re (hξ_on r r)
      simp only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, ↓reduceIte] at h1
      exact h1
    nlinarith [norm_nonneg (ξ r)]
  have hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1 := fun j r s ↦ by
    calc ‖⟪ξ r, U j (ξ s)⟫_ℂ‖ ≤ ‖ξ r‖ * ‖U j (ξ s)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖U j‖ * ‖ξ s‖) := by rw [hξ_norm r]; gcongr; exact (U j).le_opNorm _
      _ ≤ 1 * (1 * 1) := by rw [hξ_norm s]; gcongr; exact hU_norm j
      _ = 1 := by ring
  set M_h : ℝ := ‖h‖ + 1
  have hMh_pos : 0 < M_h := by positivity
  set ρ : ℝ := min 1 (min (ρ_want / 3) (min (δ_F / (9 * M_h))
    (Real.sqrt (η_F / (4 * ((m : ℝ) + 1))) / (1 + (k' : ℝ)))))
  have hρ_pos : 0 < ρ :=
    lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hρ_le1 : ρ ≤ 1 := min_le_left _ _
  have h3ρ_le : 3 * ρ ≤ ρ_want := by
    have h1 : ρ ≤ ρ_want / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hρ_approx : ∀ r : Fin k', ∃ a : B, ‖τ.toGNS a - ξ r‖ < ρ := fun r ↦ by
    obtain ⟨_, ⟨a, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp (τ.denseRange_toGNS (ξ r)) ρ hρ_pos
    exact ⟨a, by rwa [dist_comm, dist_eq_norm] at hdist⟩
  choose a ha_close using hρ_approx
  have ha_norm_le : ∀ r : Fin k', ‖τ.toGNS (a r)‖ ≤ 2 := fun r ↦ by
    calc ‖τ.toGNS (a r)‖ = ‖(τ.toGNS (a r) - ξ r) + ξ r‖ := by rw [sub_add_cancel]
      _ ≤ ‖τ.toGNS (a r) - ξ r‖ + ‖ξ r‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by rw [hξ_norm r]; linarith [ha_close r]
      _ ≤ 2 := by linarith
  have ha_inner : ∀ r s : Fin k', ‖τ (star (a r) * a s) - (if r = s then 1 else 0)‖ ≤ 3 * ρ :=
    fun r s ↦ by
      rw [← inner_toGNS, ← hξ_on r s]
      have hdiff : ⟪τ.toGNS (a r), τ.toGNS (a s)⟫_ℂ - ⟪ξ r, ξ s⟫_ℂ =
          ⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ + ⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hdiff]
      calc ‖⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ + ⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ‖
          ≤ ‖⟪τ.toGNS (a r) - ξ r, τ.toGNS (a s)⟫_ℂ‖ + ‖⟪ξ r, τ.toGNS (a s) - ξ s⟫_ℂ‖ :=
            norm_add_le _ _
        _ ≤ ‖τ.toGNS (a r) - ξ r‖ * ‖τ.toGNS (a s)‖ + ‖ξ r‖ * ‖τ.toGNS (a s) - ξ s‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ ≤ ρ * 2 + 1 * ρ := by
            rw [hξ_norm r]
            exact add_le_add (mul_le_mul (ha_close r).le (ha_norm_le s) (norm_nonneg _) hρ_pos.le)
              (by linarith [ha_close s])
        _ = 3 * ρ := by ring
  have ha_H :
      ∑ s : Fin k', (τ (star (a s) * h * a s)).re ≤ ((τ h).re + 2 * δ_F / 3) * (k' : ℝ) := by
    have hH₀_norm : ‖H₀‖ ≤ M_h :=
      (NonUnitalStarAlgHom.norm_apply_le _ h).trans (by dsimp only [M_h]; linarith)
    have hterm : ∀ s : Fin k',
        (τ (star (a s) * h * a s)).re ≤ (⟪ξ s, H₀ (ξ s)⟫_ℂ).re + δ_F / 3 := fun s ↦ by
      have heq : τ (star (a s) * h * a s) = ⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ := by
        rw [mul_assoc, ← inner_toGNS, gnsStarAlgHom_apply_toGNS]
      rw [heq]
      have hdiff : ⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ - ⟪ξ s, H₀ (ξ s)⟫_ℂ =
          ⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ + ⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ := by
        rw [map_sub, inner_sub_left, inner_sub_right]; ring
      have hle : ‖⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ - ⟪ξ s, H₀ (ξ s)⟫_ℂ‖ ≤ 3 * M_h * ρ := by
        rw [hdiff]
        calc ‖⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ + ⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ‖
            ≤ ‖⟪τ.toGNS (a s) - ξ s, H₀ (τ.toGNS (a s))⟫_ℂ‖ +
                ‖⟪ξ s, H₀ (τ.toGNS (a s) - ξ s)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖τ.toGNS (a s) - ξ s‖ * ‖H₀ (τ.toGNS (a s))‖ +
                ‖ξ s‖ * ‖H₀ (τ.toGNS (a s) - ξ s)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖τ.toGNS (a s) - ξ s‖ * (‖H₀‖ * ‖τ.toGNS (a s)‖) +
                ‖ξ s‖ * (‖H₀‖ * ‖τ.toGNS (a s) - ξ s‖) :=
              add_le_add (mul_le_mul_of_nonneg_left (H₀.le_opNorm _) (norm_nonneg _))
                (mul_le_mul_of_nonneg_left (H₀.le_opNorm _) (norm_nonneg _))
          _ ≤ ρ * (M_h * 2) + 1 * (M_h * ρ) := by
              rw [hξ_norm s]
              refine add_le_add
                (mul_le_mul (ha_close s).le
                  (mul_le_mul hH₀_norm (ha_norm_le s) (norm_nonneg _) hMh_pos.le)
                  (by positivity) hρ_pos.le) ?_
              rw [one_mul, one_mul]
              exact mul_le_mul hH₀_norm (ha_close s).le (norm_nonneg _) hMh_pos.le
          _ = 3 * M_h * ρ := by ring
      have hre : (⟪τ.toGNS (a s), H₀ (τ.toGNS (a s))⟫_ℂ).re - (⟪ξ s, H₀ (ξ s)⟫_ℂ).re ≤
          3 * M_h * ρ := by rw [← Complex.sub_re]; exact (Complex.re_le_norm _).trans hle
      have h3ρ : 3 * M_h * ρ ≤ δ_F / 3 := by
        have h1 : ρ ≤ δ_F / (9 * M_h) :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 3 * M_h by positivity)
        have heq3 : 3 * M_h * (δ_F / (9 * M_h)) = δ_F / 3 := by
          have hne : M_h ≠ 0 := hMh_pos.ne'
          field_simp; ring
        linarith
      linarith
    calc ∑ s : Fin k', (τ (star (a s) * h * a s)).re
        ≤ ∑ s : Fin k', ((⟪ξ s, H₀ (ξ s)⟫_ℂ).re + δ_F / 3) := Finset.sum_le_sum fun s _ ↦ hterm s
      _ = (∑ s : Fin k', (⟪ξ s, H₀ (ξ s)⟫_ℂ).re) + (k' : ℝ) * (δ_F / 3) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ ((τ h).re + δ_F / 3) * (k' : ℝ) + (k' : ℝ) * (δ_F / 3) := by linarith
      _ = ((τ h).re + 2 * δ_F / 3) * (k' : ℝ) := by ring
  have hy_sum : ∑ j : Fin m, ∑ s : Fin k',
      ‖τ.toGNS (u j * a s - ∑ r : Fin k', lam j r s • a r)‖ ^ 2 ≤ η_F * (k' : ℝ) := by
    let y : Fin m → Fin k' → B := fun j s ↦ u j * a s - ∑ r : Fin k', lam j r s • a r
    have hterm : ∀ j s, ‖τ.toGNS (y j s)‖ ^ 2 ≤
        2 * ‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ ^ 2 + 2 * ((1 + (k' : ℝ)) * ρ) ^ 2 :=
      fun j s ↦ by
        have hvec : τ.toGNS (y j s) =
            U j (τ.toGNS (a s)) - ∑ r : Fin k', lam j r s • τ.toGNS (a r) := by
          dsimp only [y, U]
          rw [map_sub, map_sum, gnsStarAlgHom_apply_toGNS]
          congr 1; exact Finset.sum_congr rfl fun r _ ↦ map_smul τ.toGNS _ _
        have hdiff : ‖τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r)‖ ≤
            (1 + (k' : ℝ)) * ρ := by
          rw [hvec]
          have hrearr : U j (τ.toGNS (a s)) - ∑ r : Fin k', lam j r s • τ.toGNS (a r) -
              (U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r) =
              U j (τ.toGNS (a s) - ξ s) +
                ∑ r : Fin k', (-lam j r s) • (τ.toGNS (a r) - ξ r) := by
            rw [map_sub]
            simp only [neg_smul, smul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]; abel
          rw [hrearr]
          calc ‖U j (τ.toGNS (a s) - ξ s) + ∑ r : Fin k', (-lam j r s) • (τ.toGNS (a r) - ξ r)‖
              ≤ ‖U j (τ.toGNS (a s) - ξ s)‖ +
                  ‖∑ r : Fin k', (-lam j r s) • (τ.toGNS (a r) - ξ r)‖ := norm_add_le _ _
            _ ≤ ‖U j‖ * ‖τ.toGNS (a s) - ξ s‖ +
                  ∑ r : Fin k', ‖(-lam j r s) • (τ.toGNS (a r) - ξ r)‖ :=
                add_le_add ((U j).le_opNorm _) (norm_sum_le _ _)
            _ ≤ 1 * ρ + ∑ _r : Fin k', ρ := by
                refine add_le_add
                  (mul_le_mul (hU_norm j) (ha_close s).le (norm_nonneg _) zero_le_one)
                  (Finset.sum_le_sum fun r _ ↦ ?_)
                rw [norm_smul, norm_neg]
                calc ‖lam j r s‖ * ‖τ.toGNS (a r) - ξ r‖ ≤ 1 * ρ :=
                      mul_le_mul (hlam_le1 j r s) (ha_close r).le (norm_nonneg _) zero_le_one
                  _ = ρ := one_mul ρ
            _ = (1 + (k' : ℝ)) * ρ := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        have htri : ‖τ.toGNS (y j s)‖ ≤
            ‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ + (1 + (k' : ℝ)) * ρ := by
          calc ‖τ.toGNS (y j s)‖
              = ‖(U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r) +
                  (τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r))‖ := by
                rw [add_sub_cancel]
            _ ≤ ‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ +
                  ‖τ.toGNS (y j s) - (U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r)‖ := norm_add_le _ _
            _ ≤ _ := by linarith
        nlinarith [norm_nonneg (τ.toGNS (y j s)),
          norm_nonneg (U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r),
          mul_nonneg (show 0 ≤ 1 + (k' : ℝ) by positivity) hρ_pos.le,
          sq_nonneg (‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ - (1 + (k' : ℝ)) * ρ)]
    have hρ_err : 2 * (m : ℝ) * ((1 + (k' : ℝ)) * ρ) ^ 2 ≤ η_F / 2 := by
      have h1 : ρ ≤ Real.sqrt (η_F / (4 * ((m : ℝ) + 1))) / (1 + (k' : ℝ)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have h2 : (1 + (k' : ℝ)) * ρ ≤ Real.sqrt (η_F / (4 * ((m : ℝ) + 1))) := by
        have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + (k' : ℝ) by positivity)
        rwa [mul_div_cancel₀ _ (show (1 + (k' : ℝ)) ≠ 0 by positivity)] at this
      have h3 : ((1 + (k' : ℝ)) * ρ) ^ 2 ≤ η_F / (4 * ((m : ℝ) + 1)) := by
        have hsq := pow_le_pow_left₀ (by positivity) h2 2
        rwa [Real.sq_sqrt (by positivity)] at hsq
      calc 2 * (m : ℝ) * ((1 + (k' : ℝ)) * ρ) ^ 2
          ≤ 2 * ((m : ℝ) + 1) * (η_F / (4 * ((m : ℝ) + 1))) :=
            mul_le_mul (by linarith) h3 (sq_nonneg _) (by positivity)
        _ = η_F / 2 := by
            have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
            field_simp; ring
    calc ∑ j : Fin m, ∑ s : Fin k', ‖τ.toGNS (y j s)‖ ^ 2
        ≤ ∑ j : Fin m, ∑ s : Fin k',
            (2 * ‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ ^ 2 +
              2 * ((1 + (k' : ℝ)) * ρ) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ hterm j s
      _ = 2 * (∑ j : Fin m, ∑ s : Fin k', ‖U j (ξ s) - ∑ r : Fin k', lam j r s • ξ r‖ ^ 2) +
            (k' : ℝ) * (2 * (m : ℝ) * ((1 + (k' : ℝ)) * ρ) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ 2 * ((η_F / 4) * (k' : ℝ)) + (k' : ℝ) * (η_F / 2) := by
          have hk'nn : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
          have h2 := mul_le_mul_of_nonneg_left hρ_err hk'nn
          linarith
      _ = η_F * (k' : ℝ) := by ring
  exact ⟨k', a, lam, ρ, hk'_pos, hu_norm, hρ_pos, h3ρ_le,
    fun j v ↦ bessel_contraction_matrix hξ_on (hU_norm j) v, ha_inner, ha_H,
    by simpa only [norm_toGNS_sq_eq_re] using hy_sum⟩

end ContractiveFolner

section SliceQuantizationBounds

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Unitary defect bound generalized to matrix coefficients bounded by `C_lam ≥ 0`. -/
lemma quantized_unitary_defect_le_clam {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖)
    (hmr : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖τ.toGNS x‖ * ‖y‖)
    {m k : ℕ} (hk_pos : 0 < k) {q Q p : A}
    (hqp : IsStarProjection q) (hQp : IsStarProjection Q)
    (hq_pos : 0 < (τ q).re) (hτq_real : τ q = ((τ q).re : ℂ))
    (hp_re : (τ p).re = (k : ℝ) * (τ q).re)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_right : ∀ r, v r * q = v r) (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    (hvr_Q : ∀ r, star (v r) * Q = star (v r))
    {u : Fin m → A} (hu_norm : ∀ j, ‖u j‖ ≤ 1)
    {C_lam : ℝ} (hC_lam : 0 ≤ C_lam)
    {lam : Fin m → Fin k → Fin k → ℂ} (hlam_le : ∀ j r s, ‖lam j r s‖ ≤ C_lam)
    {y : Fin m → Fin k → A}
    (hy_def : ∀ j s, y j s = u j * a s - ∑ r : Fin k, lam j r s • a r)
    {V X : A} (hV_star_V : star V * V = Q) (hVQ : V * Q = V)
    (hp_def : p = V * star V) (hX_def : X = ∑ r : Fin k, a r * star (v r))
    {e : Fin k → Fin k → A} (he_def : ∀ r s, e r s = V * v r * star (v s) * star V)
    {b : Fin m → A} (hb_def : ∀ j, b j = ∑ r : Fin k, ∑ s : Fin k, lam j r s • e r s)
    {θ η ε_p : ℝ} (hη : 0 < η) (hε_p_pos : 0 < ε_p)
    (hy_sum : ∑ j : Fin m, ∑ s : Fin k, (τ (star (y j s) * y j s)).re ≤ (3 * η / 16) * (k : ℝ))
    (hpave_y : ∑ j : Fin m, ∑ s : Fin k,
      ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ^ 2 ≤
      ε_p * (τ q).re)
    (hVX_bound : ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ p).re)
    (hθ_eta : ((m : ℝ) + 1) * ((1 + C_lam * (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16)
    (hε_y : Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p ≤ (η / 16) * (k : ℝ)) :
    ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_pos : 0 < (τ p).re := hp_re ▸ mul_pos hk_posR hq_pos
  let K_mat : ℝ := 1 + C_lam * (k : ℝ) ^ 2
  have hKmat_pos : 0 < K_mat := by positivity
  let Mj : Fin m → A := fun j ↦ ∑ r : Fin k, ∑ s : Fin k, lam j r s • (v r * star (v s))
  have hMj_Q : ∀ j, Mj j * Q = Mj j := fun j ↦ by
    dsimp only [Mj]; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [smul_mul_assoc, mul_assoc, hvr_Q s]
  have hvr_norm : ∀ r, ‖v r‖ ≤ 1 := fun r ↦ by
    have hpi : v r * star (v r) * v r = v r := by
      rw [mul_assoc, hv_star r, hv_right r]
    exact norm_le_one_of_pi_nu hpi
  have hMj_norm : ∀ j, ‖Mj j‖ ≤ C_lam * (k : ℝ) ^ 2 := fun j ↦ by
    dsimp only [Mj]
    calc ‖∑ r : Fin k, ∑ s : Fin k, lam j r s • (v r * star (v s))‖
        ≤ ∑ r : Fin k, ‖∑ s : Fin k, lam j r s • (v r * star (v s))‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin k, ∑ s : Fin k, ‖lam j r s • (v r * star (v s))‖ :=
          Finset.sum_le_sum fun r _ ↦ norm_sum_le _ _
      _ ≤ ∑ _r : Fin k, ∑ _s : Fin k, C_lam := by
          refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          rw [norm_smul]
          calc ‖lam j r s‖ * ‖v r * star (v s)‖
              ≤ C_lam * (‖v r‖ * ‖star (v s)‖) :=
                mul_le_mul (hlam_le j r s) (norm_mul_le _ _) (norm_nonneg _) hC_lam
            _ ≤ C_lam * (1 * 1) := by
                rw [norm_star]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul (hvr_norm r) (hvr_norm s) (norm_nonneg _) zero_le_one) hC_lam
            _ = C_lam := by ring
      _ = C_lam * (k : ℝ) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, sq]; ring
  have hb_eq : ∀ j, b j = V * Mj j * star V := fun j ↦ by
    rw [hb_def j]; dsimp only [Mj]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [he_def r s, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
  have hnorm_dropV : ∀ j,
      ‖τ.toGNS (u j * p - b j)‖ = ‖τ.toGNS (u j * V - V * Mj j)‖ := fun j ↦ by
    have hfactor : u j * p - b j = (u j * V - V * Mj j) * star V := by
      rw [hb_eq j, hp_def, sub_mul, mul_assoc (u j)]
    rw [hfactor]
    set Z : A := u j * V - V * Mj j
    have hZQ : Z * Q = Z := by
      dsimp only [Z]; rw [sub_mul, mul_assoc, hVQ, mul_assoc, hMj_Q j]
    have hsq : ‖τ.toGNS (Z * star V)‖ ^ 2 = ‖τ.toGNS Z‖ ^ 2 := by
      rw [norm_toGNS_sq_eq_re_nu, norm_toGNS_sq_eq_re_nu, star_mul, star_star]
      calc (τ (V * star Z * (Z * star V))).re
          = (τ ((star V * V) * star Z * Z)).re := by
            rw [← mul_assoc, hτ_comm _ (star V)]; simp only [mul_assoc]
        _ = (τ (star (Z * Q) * Z)).re := by
            rw [hV_star_V, star_mul, hQp.isSelfAdjoint.star_eq, mul_assoc]
        _ = (τ (star Z * Z)).re := by rw [hZQ]
    nlinarith [norm_nonneg (τ.toGNS (Z * star V)), norm_nonneg (τ.toGNS Z)]
  have hXM_eq : ∀ j, u j * X - X * Mj j = ∑ s : Fin k, y j s * star (v s) := fun j ↦ by
    have hXM : X * Mj j = ∑ s : Fin k, (∑ r : Fin k, lam j r s • a r) * star (v s) := by
      rw [hX_def]; dsimp only [Mj]; rw [Finset.sum_mul]
      calc ∑ r : Fin k, (a r * star (v r)) *
              ∑ r' : Fin k, ∑ s : Fin k, lam j r' s • (v r' * star (v s))
          = ∑ r : Fin k, ∑ s : Fin k, lam j r s • (a r * star (v s)) := by
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single r]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              have hq_sv : q * star (v s) = star (v s) := by
                simpa [star_mul, hqp.isSelfAdjoint.star_eq] using congrArg star (hv_right s)
              rw [mul_smul_comm]; congr 1
              calc a r * star (v r) * (v r * star (v s))
                  = a r * (star (v r) * v r) * star (v s) := by simp only [mul_assoc]
                _ = a r * (q * star (v s)) := by rw [hv_star r, mul_assoc]
                _ = a r * star (v s) := by rw [hq_sv]
            · intro r' _ hr'
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun s _ ↦ by
                rw [mul_smul_comm]
                have h0 : a r * star (v r) * (v r' * star (v s)) = 0 := by
                  calc a r * star (v r) * (v r' * star (v s))
                      = a r * (star (v r) * v r') * star (v s) := by simp only [mul_assoc]
                    _ = 0 := by rw [hv_orth r r' (Ne.symm hr'), mul_zero, zero_mul]
                rw [h0, smul_zero]
            · intro hr; exact absurd (Finset.mem_univ r) hr
        _ = ∑ s : Fin k, ∑ r : Fin k, lam j r s • (a r * star (v s)) := Finset.sum_comm
        _ = ∑ s : Fin k, (∑ r : Fin k, lam j r s • a r) * star (v s) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ (smul_mul_assoc _ _ _).symm
    rw [hXM, hX_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hy_def j s, sub_mul, mul_assoc]
  have hXM_sq : ∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 ≤ (η / 4) * (τ p).re := by
    have hterm_j : ∀ j, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 =
        ∑ s : Fin k, (τ (q * (star (y j s) * y j s) * q)).re := fun j ↦ by
      rw [hXM_eq j, map_sum, norm_sum_sq_of_orth Finset.univ]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [norm_toGNS_sq_eq_re_nu, star_mul, star_star]
        calc (τ (v s * star (y j s) * (y j s * star (v s)))).re
            = (τ ((star (v s) * v s) * (star (y j s) * y j s))).re := by
              rw [← mul_assoc, hτ_comm _ (star (v s))]; simp only [mul_assoc]
          _ = (τ (q * (star (y j s) * y j s))).re := by rw [hv_star s]
          _ = (τ ((q * q) * (star (y j s) * y j s))).re := by rw [hqp.isIdempotentElem.eq]
          _ = (τ (q * (star (y j s) * y j s) * q)).re := by
              rw [mul_assoc q q, hτ_comm q, ← mul_assoc]
      · intro s₁ _ s₂ _ hs
        rw [inner_toGNS_nu, star_mul, star_star, ← mul_assoc, hτ_comm _ (star (v s₂))]
        calc τ (star (v s₂) * (v s₁ * star (y j s₁) * y j s₂))
            = τ ((star (v s₂) * v s₁) * (star (y j s₁) * y j s₂)) := by simp only [mul_assoc]
          _ = 0 := by rw [hv_orth s₂ s₁ (Ne.symm hs), zero_mul, map_zero]
    simp_rw [hterm_j]
    have hdiff_js : ∀ j s, (τ (q * (star (y j s) * y j s) * q)).re ≤
        (τ (star (y j s) * y j s)).re * (τ q).re + Real.sqrt (τ q).re *
          ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ :=
      fun j s ↦ by
        have h1 : τ (q * (star (y j s) * y j s) * q) - τ (star (y j s) * y j s) * τ q =
            ⟪τ.toGNS q, τ.toGNS (q * (star (y j s) * y j s) * q -
              τ (star (y j s) * y j s) • q)⟫_ℂ := by
          rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, map_sub,
            map_smul, smul_eq_mul]
          congr 2 <;> simp only [← mul_assoc, hqp.isIdempotentElem.eq]
        have hre_eq : (τ (q * (star (y j s) * y j s) * q) -
            τ (star (y j s) * y j s) * τ q).re =
            (τ (q * (star (y j s) * y j s) * q)).re - (τ (star (y j s) * y j s)).re * (τ q).re := by
          rw [Complex.sub_re, hτq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, sub_zero]
        have hle : (τ (q * (star (y j s) * y j s) * q) - τ (star (y j s) * y j s) * τ q).re ≤
            Real.sqrt (τ q).re *
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ := by
          rw [h1]
          calc (⟪τ.toGNS q, _⟫_ℂ).re ≤ ‖⟪τ.toGNS q, _⟫_ℂ‖ := Complex.re_le_norm _
            _ ≤ ‖τ.toGNS q‖ * _ := norm_inner_le_norm _ _
            _ = Real.sqrt (τ q).re * _ := by
                rw [← Real.sqrt_sq (norm_nonneg (τ.toGNS q)), norm_toGNS_proj_sq_nu τ hqp]
        linarith
    have hcs_y : ∑ j : Fin m, ∑ s : Fin k,
        ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖ ≤
        Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt (ε_p * (τ q).re) := by
      have hprod : (∑ j : Fin m, ∑ s : Fin k,
          ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) =
          ∑ x : Fin m × Fin k,
            ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
              τ (star (y x.1 x.2) * y x.1 x.2) • q)‖ :=
        (Fintype.sum_prod_type (fun x : Fin m × Fin k ↦
          ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖)).symm
      rw [hprod]
      have hsq : (∑ x : Fin m × Fin k,
          ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖) ^ 2 ≤
          (((m : ℝ) + 1) * (k : ℝ)) * (ε_p * (τ q).re) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m × Fin k))
          (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
            τ (star (y x.1 x.2) * y x.1 x.2) • q)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul] at hcs0
        calc (∑ x : Fin m × Fin k,
              ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
                τ (star (y x.1 x.2) * y x.1 x.2) • q)‖) ^ 2
            ≤ ((m : ℝ) * (k : ℝ)) * ∑ x : Fin m × Fin k,
                ‖τ.toGNS (q * (star (y x.1 x.2) * y x.1 x.2) * q -
                  τ (star (y x.1 x.2) * y x.1 x.2) • q)‖ ^ 2 := hcs0
          _ = ((m : ℝ) * (k : ℝ)) * ∑ j : Fin m, ∑ s : Fin k,
                ‖τ.toGNS (q * (star (y j s) * y j s) * q -
                  τ (star (y j s) * y j s) • q)‖ ^ 2 := by rw [Fintype.sum_prod_type]
          _ ≤ (((m : ℝ) + 1) * (k : ℝ)) * (ε_p * (τ q).re) :=
              mul_le_mul (by nlinarith) hpave_y
                (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
                (by positivity)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul (by positivity)] at hsqrt
    calc ∑ j : Fin m, ∑ s : Fin k, (τ (q * (star (y j s) * y j s) * q)).re
        ≤ ∑ j : Fin m, ∑ s : Fin k, ((τ (star (y j s) * y j s)).re * (τ q).re +
            Real.sqrt (τ q).re *
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ hdiff_js j s
      _ = (∑ j : Fin m, ∑ s : Fin k, (τ (star (y j s) * y j s)).re) * (τ q).re +
            Real.sqrt (τ q).re * (∑ j : Fin m, ∑ s : Fin k,
              ‖τ.toGNS (q * (star (y j s) * y j s) * q - τ (star (y j s) * y j s) • q)‖) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((3 * η / 16) * (k : ℝ)) * (τ q).re + Real.sqrt (τ q).re *
            (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt (ε_p * (τ q).re)) :=
          add_le_add (mul_le_mul_of_nonneg_right hy_sum hq_pos.le)
            (mul_le_mul_of_nonneg_left hcs_y (Real.sqrt_nonneg _))
      _ = ((3 * η / 16) * (k : ℝ)) * (τ q).re +
            (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p) * (τ q).re := by
          rw [Real.sqrt_mul hε_p_pos.le]
          have hsq := Real.mul_self_sqrt hq_pos.le
          linear_combination (Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p) * hsq
      _ ≤ ((3 * η / 16) * (k : ℝ)) * (τ q).re + ((η / 16) * (k : ℝ)) * (τ q).re := by
          have := mul_le_mul_of_nonneg_right hε_y hq_pos.le; linarith
      _ = (η / 4) * (τ p).re := by rw [hp_re]; ring
  have hdiff_VX : ∀ j, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 ≤
      2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 + 2 * (K_mat * θ) ^ 2 * (τ p).re := fun j ↦ by
    have hdecomp : u j * V - V * Mj j =
        (u j * X - X * Mj j) + (u j * (V - X) - (V - X) * Mj j) := by
      rw [mul_sub, sub_mul]; abel
    have hpert : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ≤
        K_mat * θ * Real.sqrt (τ p).re := by
      rw [map_sub]
      calc ‖τ.toGNS (u j * (V - X)) - τ.toGNS ((V - X) * Mj j)‖
          ≤ ‖τ.toGNS (u j * (V - X))‖ + ‖τ.toGNS ((V - X) * Mj j)‖ := norm_sub_le _ _
        _ ≤ ‖u j‖ * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * ‖Mj j‖ :=
            add_le_add (hml _ _) (hmr _ _)
        _ ≤ 1 * ‖τ.toGNS (V - X)‖ + ‖τ.toGNS (V - X)‖ * (C_lam * (k : ℝ) ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_right (hu_norm j) (norm_nonneg _))
              (mul_le_mul_of_nonneg_left (hMj_norm j) (norm_nonneg _))
        _ = K_mat * ‖τ.toGNS (V - X)‖ := by dsimp only [K_mat]; ring
        _ ≤ K_mat * (θ * Real.sqrt (τ p).re) := mul_le_mul_of_nonneg_left hVX_bound hKmat_pos.le
        _ = K_mat * θ * Real.sqrt (τ p).re := by ring
    rw [hdecomp, map_add]
    have htr := norm_add_le (τ.toGNS (u j * X - X * Mj j))
      (τ.toGNS (u j * (V - X) - (V - X) * Mj j))
    have hpsq : ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖ ^ 2 ≤
        (K_mat * θ) ^ 2 * (τ p).re := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hpert 2
      rwa [mul_pow, Real.sq_sqrt hp_pos.le] at h1
    nlinarith [norm_nonneg (τ.toGNS (u j * X - X * Mj j) +
        τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      norm_nonneg (τ.toGNS (u j * X - X * Mj j)),
      norm_nonneg (τ.toGNS (u j * (V - X) - (V - X) * Mj j)),
      sq_nonneg (‖τ.toGNS (u j * X - X * Mj j)‖ -
        ‖τ.toGNS (u j * (V - X) - (V - X) * Mj j)‖)]
  calc ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2
      = ∑ j : Fin m, ‖τ.toGNS (u j * V - V * Mj j)‖ ^ 2 := by simp_rw [hnorm_dropV]
    _ ≤ ∑ j : Fin m, (2 * ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2 +
          2 * (K_mat * θ) ^ 2 * (τ p).re) := Finset.sum_le_sum fun j _ ↦ hdiff_VX j
    _ = 2 * (∑ j : Fin m, ‖τ.toGNS (u j * X - X * Mj j)‖ ^ 2) +
          2 * (m : ℝ) * (K_mat * θ) ^ 2 * (τ p).re := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ 2 * ((η / 4) * (τ p).re) + 2 * (η / 16) * (τ p).re := by
        have h1 : (m : ℝ) * (K_mat * θ) ^ 2 ≤ η / 16 := by
          have := hθ_eta; nlinarith [sq_nonneg (K_mat * θ)]
        have h2 := mul_le_mul_of_nonneg_right h1 hp_pos.le; linarith
    _ ≤ η * (τ p).re := by nlinarith [hp_pos, hη]

/-- Energy bound parameterized by an arbitrary target scalar `C_H : ℝ`. -/
lemma quantized_energy_bound_const {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ x y : A, τ (x * y) = τ (y * x))
    (hml : ∀ x y : A, ‖τ.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ.toGNS y‖)
    {k : ℕ} (hk_pos : 0 < k) {q Q p h : A}
    (hqp : IsStarProjection q) (hQp : IsStarProjection Q)
    (hq_pos : 0 < (τ q).re) (hτq_real : τ q = ((τ q).re : ℂ))
    (hp_Q : (τ p).re = (τ Q).re) (hp_re : (τ p).re = (k : ℝ) * (τ q).re)
    {v a : Fin k → A} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    {V X : A} (hV_star_V : star V * V = Q) (hVQ : V * Q = V)
    (hp_def : p = V * star V) (hX_def : X = ∑ r : Fin k, a r * star (v r))
    {C_H M_h θ δ ε_p : ℝ} (hMh_pos : 0 < M_h) (hh_le : ‖h‖ ≤ M_h)
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1) (hε_p_pos : 0 < ε_p)
    (hθ_delta : 3 * M_h * θ ≤ δ / 6)
    (hε_H : Real.sqrt (k : ℝ) * Real.sqrt ε_p ≤ (δ / 6) * (k : ℝ))
    (ha_H : ∑ s : Fin k, (τ (star (a s) * h * a s)).re ≤ (C_H + 2 * δ / 3) * (k : ℝ))
    (hpave_H : ∑ s : Fin k,
      ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ ^ 2 ≤
      ε_p * (τ q).re)
    (hVX_bound : ‖τ.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ p).re) :
    (τ (p * h * p)).re ≤ (C_H + δ) * (τ p).re := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hp_pos : 0 < (τ p).re := hp_re ▸ mul_pos hk_posR hq_pos
  have hphp_V : τ (p * h * p) = τ (star V * h * V) := by
    rw [hp_def]
    calc τ (V * star V * h * (V * star V))
        = τ (star V * (V * star V) * h * V) := by
          rw [← mul_assoc, hτ_comm _ (star V)]; simp only [mul_assoc]
      _ = τ (star V * h * V) := by
          have hV_star_p : star V * (V * star V) = star V := by
            rw [← mul_assoc, hV_star_V,
              show Q * star V = star V by
                simpa [star_mul, hQp.isSelfAdjoint.star_eq] using congrArg star hVQ]
          rw [hV_star_p]
  have hX_h_X : τ (star X * h * X) = ∑ s : Fin k, τ (q * (star (a s) * h * a s) * q) := by
    have hX_star : star X = ∑ r : Fin k, v r * star (a r) := by
      rw [hX_def, star_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [star_mul, star_star]
    rw [hX_star, hX_def, Finset.sum_mul, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single r]
    · calc τ (v r * star (a r) * h * (a r * star (v r)))
          = τ ((star (v r) * v r) * (star (a r) * h * a r)) := by
            rw [← mul_assoc, hτ_comm _ (star (v r))]; simp only [mul_assoc]
        _ = τ (q * (star (a r) * h * a r)) := by rw [hv_star r]
        _ = τ ((q * q) * (star (a r) * h * a r)) := by rw [hqp.isIdempotentElem.eq]
        _ = τ (q * (star (a r) * h * a r) * q) := by
            rw [mul_assoc q q, hτ_comm q, ← mul_assoc]
    · intro s _ hsr
      rw [← mul_assoc, hτ_comm _ (star (v s))]
      calc τ (star (v s) * (v r * star (a r) * h * a s))
          = τ ((star (v s) * v r) * (star (a r) * h * a s)) := by simp only [mul_assoc]
        _ = 0 := by rw [hv_orth s r hsr, zero_mul, map_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  have hV_sub_X : (τ (star V * h * V)).re - (τ (star X * h * X)).re ≤ (δ / 6) * (τ p).re := by
    have hdiff : star V * h * V - star X * h * X =
        star (V - X) * h * V + star X * h * (V - X) := by
      rw [star_sub, sub_mul, sub_mul, mul_sub]; abel
    have hV_norm : ‖τ.toGNS V‖ = Real.sqrt (τ p).re := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_toGNS_sq_eq_re_nu, hV_star_V, hp_Q]
    have hX_norm : ‖τ.toGNS X‖ ≤ 2 * Real.sqrt (τ p).re := by
      calc ‖τ.toGNS X‖ = ‖τ.toGNS V - τ.toGNS (V - X)‖ := by rw [← map_sub, sub_sub_cancel]
        _ ≤ ‖τ.toGNS V‖ + ‖τ.toGNS (V - X)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt (τ p).re + θ * Real.sqrt (τ p).re := by rw [hV_norm]; linarith
        _ ≤ 2 * Real.sqrt (τ p).re := by nlinarith [Real.sqrt_nonneg (τ p).re]
    have h1 : ‖τ (star (V - X) * h * V)‖ ≤ M_h * θ * (τ p).re := by
      rw [mul_assoc, ← inner_toGNS_nu]
      calc ‖⟪τ.toGNS (V - X), τ.toGNS (h * V)⟫_ℂ‖
          ≤ ‖τ.toGNS (V - X)‖ * ‖τ.toGNS (h * V)‖ := norm_inner_le_norm _ _
        _ ≤ (θ * Real.sqrt (τ p).re) * (‖h‖ * ‖τ.toGNS V‖) :=
            mul_le_mul hVX_bound (hml h V) (norm_nonneg _) (by positivity)
        _ ≤ (θ * Real.sqrt (τ p).re) * (M_h * Real.sqrt (τ p).re) := by rw [hV_norm]; gcongr
        _ = M_h * θ * (τ p).re := by
            have hsq := Real.mul_self_sqrt hp_pos.le; linear_combination M_h * θ * hsq
    have h2 : ‖τ (star X * h * (V - X))‖ ≤ 2 * M_h * θ * (τ p).re := by
      rw [mul_assoc, ← inner_toGNS_nu]
      calc ‖⟪τ.toGNS X, τ.toGNS (h * (V - X))⟫_ℂ‖
          ≤ ‖τ.toGNS X‖ * ‖τ.toGNS (h * (V - X))‖ := norm_inner_le_norm _ _
        _ ≤ (2 * Real.sqrt (τ p).re) * (‖h‖ * ‖τ.toGNS (V - X)‖) :=
            mul_le_mul hX_norm (hml h (V - X)) (norm_nonneg _) (by positivity)
        _ ≤ (2 * Real.sqrt (τ p).re) * (M_h * (θ * Real.sqrt (τ p).re)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hh_le hVX_bound (norm_nonneg _) hMh_pos.le) (by positivity)
        _ = 2 * M_h * θ * (τ p).re := by
            have hsq := Real.mul_self_sqrt hp_pos.le; linear_combination 2 * M_h * θ * hsq
    rw [← Complex.sub_re, ← map_sub, hdiff, map_add]
    calc (τ (star (V - X) * h * V) + τ (star X * h * (V - X))).re
        ≤ ‖τ (star (V - X) * h * V) + τ (star X * h * (V - X))‖ := Complex.re_le_norm _
      _ ≤ ‖τ (star (V - X) * h * V)‖ + ‖τ (star X * h * (V - X))‖ := norm_add_le _ _
      _ ≤ M_h * θ * (τ p).re + 2 * M_h * θ * (τ p).re := add_le_add h1 h2
      _ = (3 * M_h * θ) * (τ p).re := by ring
      _ ≤ (δ / 6) * (τ p).re := mul_le_mul_of_nonneg_right hθ_delta hp_pos.le
  have hX_H_bound : (τ (star X * h * X)).re ≤ (C_H + 2 * δ / 3) * (τ p).re +
      (δ / 6) * (τ p).re := by
    rw [hX_h_X, Complex.re_sum]
    have hdiff_s : ∀ s : Fin k, (τ (q * (star (a s) * h * a s) * q)).re ≤
        (τ (star (a s) * h * a s)).re * (τ q).re + Real.sqrt (τ q).re *
          ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := fun s ↦ by
      have h1 : τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q =
          ⟪τ.toGNS q, τ.toGNS (q * (star (a s) * h * a s) * q -
            τ (star (a s) * h * a s) • q)⟫_ℂ := by
        rw [inner_toGNS_nu, hqp.isSelfAdjoint.star_eq, mul_sub, mul_smul_comm, map_sub,
          map_smul, smul_eq_mul]
        congr 2 <;> simp only [← mul_assoc, hqp.isIdempotentElem.eq]
      have hre_eq : (τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q).re =
          (τ (q * (star (a s) * h * a s) * q)).re - (τ (star (a s) * h * a s)).re * (τ q).re := by
        rw [Complex.sub_re, hτq_real, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      have hle : (τ (q * (star (a s) * h * a s) * q) - τ (star (a s) * h * a s) * τ q).re ≤
          Real.sqrt (τ q).re *
            ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := by
        rw [h1]
        calc (⟪τ.toGNS q, _⟫_ℂ).re ≤ ‖⟪τ.toGNS q, _⟫_ℂ‖ := Complex.re_le_norm _
          _ ≤ ‖τ.toGNS q‖ * _ := norm_inner_le_norm _ _
          _ = Real.sqrt (τ q).re * _ := by
              rw [← Real.sqrt_sq (norm_nonneg (τ.toGNS q)), norm_toGNS_proj_sq_nu τ hqp]
      linarith
    have hcs_H : ∑ s : Fin k,
        ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ ≤
        Real.sqrt (k : ℝ) * Real.sqrt (ε_p * (τ q).re) := by
      have hsq : (∑ s : Fin k,
          ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖) ^ 2 ≤
          (k : ℝ) * (ε_p * (τ q).re) := by
        have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k))
          (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖τ.toGNS (q * (star (a s) * h * a s) * q -
            τ (star (a s) * h * a s) • q)‖)
        simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at hcs0
        exact hcs0.trans (mul_le_mul_of_nonneg_left hpave_H hk_posR.le)
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
        Real.sqrt_mul hk_posR.le] at hsqrt
    calc ∑ s : Fin k, (τ (q * (star (a s) * h * a s) * q)).re
        ≤ ∑ s : Fin k, ((τ (star (a s) * h * a s)).re * (τ q).re + Real.sqrt (τ q).re *
            ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖) :=
          Finset.sum_le_sum fun s _ ↦ hdiff_s s
      _ = (∑ s : Fin k, (τ (star (a s) * h * a s)).re) * (τ q).re + Real.sqrt (τ q).re *
            ∑ s : Fin k,
              ‖τ.toGNS (q * (star (a s) * h * a s) * q - τ (star (a s) * h * a s) • q)‖ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ((C_H + 2 * δ / 3) * (k : ℝ)) * (τ q).re +
            Real.sqrt (τ q).re * (Real.sqrt (k : ℝ) * Real.sqrt (ε_p * (τ q).re)) :=
          add_le_add (mul_le_mul_of_nonneg_right ha_H hq_pos.le)
            (mul_le_mul_of_nonneg_left hcs_H (Real.sqrt_nonneg _))
      _ = (C_H + 2 * δ / 3) * ((k : ℝ) * (τ q).re) +
            (Real.sqrt (k : ℝ) * Real.sqrt ε_p) * (τ q).re := by
          rw [Real.sqrt_mul hε_p_pos.le]
          have hsq := Real.mul_self_sqrt hq_pos.le
          linear_combination (Real.sqrt (k : ℝ) * Real.sqrt ε_p) * hsq
      _ ≤ (C_H + 2 * δ / 3) * (τ p).re + (δ / 6) * (τ p).re := by
          rw [hp_re]
          have h1 := mul_le_mul_of_nonneg_right hε_H hq_pos.le; linarith
  rw [hphp_V]; linarith

end SliceQuantizationBounds

end VonNeumannAlgebra
