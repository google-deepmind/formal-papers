/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.TracialBand
public import PaperLib.Analysis.OperatorAlgebraClassification.TracialFolner

import PaperLib.Analysis.OperatorAlgebraClassification.PopaBlock

/-!
# Slice Quantization Setup and Pigeonhole Selection

This module provides the corner compression `*`-homomorphism `centralCompressStarAlgHom`,
parameter budget `tracial_quantization_constants`, central-partition pigeonhole
`tracial_pigeonhole_central`, and the slice quantization engine
`exists_quantized_on_slice_complete`.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section QuantizeSlice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Unital `*`-homomorphism compressing elements of `M` to a central projection corner `w₀ M w₀`. -/
noncomputable def centralCompressStarAlgHom {w₀ : M}
    (hw₀ : StarProjection.IsCentralStarProjection w₀) :
    M →⋆ₐ[ℂ] cornerVonNeumannAlgebra M w₀.property (isStarProjection_coe hw₀.isStarProjection) where
  toFun x := ⟨compressOp w₀.val x.val, compressOp_mem_cornerVonNeumannAlgebra w₀.property
    (isStarProjection_coe hw₀.isStarProjection) x.property⟩
  map_one' := by
    apply Subtype.ext
    ext v
    simp [compressOp_apply]
  map_mul' x y := by
    let hw₀' := isStarProjection_coe hw₀.isStarProjection
    apply Subtype.ext
    change compressOp w₀.val (x.val * y.val) = compressOp w₀.val x.val * compressOp w₀.val y.val
    rw [← compressOp_liftCornerOp w₀.val (compressOp w₀.val x.val * compressOp w₀.val y.val),
      liftCornerOp_mul, liftCornerOp_compressOp hw₀', liftCornerOp_compressOp hw₀']
    have hwa : w₀.val * x.val = x.val * w₀.val := congrArg Subtype.val (hw₀.mul_comm x).symm
    have heq : (w₀.val * x.val * w₀.val) * (w₀.val * y.val * w₀.val) =
        w₀.val * (x.val * y.val) * w₀.val := by
      calc (w₀.val * x.val * w₀.val) * (w₀.val * y.val * w₀.val)
          = w₀.val * x.val * (w₀.val * w₀.val) * y.val * w₀.val := by simp only [mul_assoc]
        _ = w₀.val * x.val * w₀.val * y.val * w₀.val := by rw [hw₀'.isIdempotentElem.eq]
        _ = w₀.val * (x.val * w₀.val) * y.val * w₀.val := by simp only [mul_assoc]
        _ = w₀.val * (w₀.val * x.val) * y.val * w₀.val := by rw [hwa]
        _ = (w₀.val * w₀.val) * x.val * y.val * w₀.val := by simp only [mul_assoc]
        _ = w₀.val * (x.val * y.val) * w₀.val := by
            rw [hw₀'.isIdempotentElem.eq]; simp only [mul_assoc]
    rw [heq, ← liftCornerOp_compressOp hw₀', compressOp_liftCornerOp]
  map_zero' := by ext v; simp
  map_add' x y := by ext v; simp
  commutes' c := by
    apply Subtype.ext
    change compressOp w₀.val (c • 1) = c • (1 : cornerSubspace w₀.val →L[ℂ] cornerSubspace w₀.val)
    ext v; simp
  map_star' x := by
    let hw₀' := isStarProjection_coe hw₀.isStarProjection
    apply Subtype.ext
    change compressOp w₀.val (star x.val) = star (compressOp w₀.val x.val)
    rw [← compressOp_liftCornerOp w₀.val (star (compressOp w₀.val x.val)),
      liftCornerOp_star, liftCornerOp_compressOp hw₀', star_mul, star_mul,
      hw₀'.isSelfAdjoint.star_eq, ← mul_assoc, ← liftCornerOp_compressOp hw₀',
      compressOp_liftCornerOp]

lemma cornerEmbed_centralCompress {w₀ : M}
    (hw₀ : StarProjection.IsCentralStarProjection w₀) (x : M) :
    cornerEmbed M w₀.property (isStarProjection_coe hw₀.isStarProjection)
      (centralCompressStarAlgHom hw₀ x) = w₀ * x := by
  let hw₀' := isStarProjection_coe hw₀.isStarProjection
  apply Subtype.ext
  change liftCornerOp w₀.val (compressOp w₀.val x.val) = w₀.val * x.val
  have hxw : x.val * w₀.val = w₀.val * x.val := congrArg Subtype.val (hw₀.mul_comm x)
  rw [liftCornerOp_compressOp hw₀', mul_assoc, hxw, ← mul_assoc, hw₀'.isIdempotentElem.eq]

private lemma sq_le_self_of_nonneg_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 2 ≤ x := by
  nlinarith

private lemma gap_div_sub_lt_one {gap α : ℝ} (hgap : 0 < gap) (hα0 : 0 ≤ α) (h1α : 0 < 1 - α)
    (hα_le : α ≤ gap / 4) : (1 - gap / 2) / (1 - α) + (gap / 2) / 3 < 1 := by
  have hprod : 0 ≤ gap * α := mul_nonneg hgap.le hα0
  have hnum : 1 - gap / 2 < (1 - (gap / 2) / 3) * (1 - α) := by
    have hexp : (1 - (gap / 2) / 3) * (1 - α) = 1 - gap / 6 - α + gap * α / 6 := by ring
    rw [hexp]
    linarith
  have hdiv : (1 - gap / 2) / (1 - α) < 1 - (gap / 2) / 3 := (div_lt_iff₀ h1α).mpr hnum
  linarith

lemma tracial_quantization_constants {hτ_re δ η : ℝ} (hh_re : 0 ≤ hτ_re)
    (hδ : 0 < δ) (hη : 0 < η) (m : ℕ) :
    ∃ (M_bands : ℕ) (M_H_w M_H M_H' η_band_Y η_band_L ε_spec η_tail η_Y ε_L η_Y_F
        α_rem gap_1 ρ_want : ℝ),
      0 < M_bands ∧ 0 < M_H_w ∧ 0 < M_H ∧ 0 < M_H' ∧
      0 < η_band_Y ∧ 0 < η_band_L ∧ 0 < ε_spec ∧ 0 < η_tail ∧ η_tail < 1 ∧
      0 < η_Y ∧ 0 < ε_L ∧ 0 < η_Y_F ∧ 0 < α_rem ∧ α_rem < 1 ∧ 0 < gap_1 ∧ 0 < ρ_want ∧
      M_H' + δ / 12 ≤ hτ_re + 2 * δ / 3 ∧
      hτ_re + δ / 6 ≤ M_H_w * (1 - ρ_want) ∧
      ρ_want ≤ 1 / 8 ∧
      2 * (η_band_Y + η_band_L) ≤ 3 * η / 16 - η / 32 ∧
      2 * Real.sqrt η_Y + η_Y ≤ ε_L ∧
      M_H_w / M_H + η_Y_F / η_Y ≤ 1 - gap_1 ∧
      ((1 - gap_1) / (1 - α_rem) + gap_1 / 3 < 1) ∧
      ((1 - α_rem) * (1 - ρ_want) ≥ 3 / 4) ∧
      ((1 + ε_spec) / (1 - η_tail)) *
        (M_H / M_H' + η_Y / η_band_Y +
          ((m : ℝ) / η_band_L) *
            ((1 + ε_spec) / (M_bands : ℝ) +
              2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
                Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) < 1 := by
  set M_H_w : ℝ := hτ_re + δ / 4
  set M_H : ℝ := hτ_re + δ / 3
  set M_H' : ℝ := hτ_re + δ / 2
  have hMHw_pos : 0 < M_H_w := by positivity
  have hMH_pos : 0 < M_H := by positivity
  have hMH'_pos : 0 < M_H' := by positivity
  set η_band_Y : ℝ := min (η / 32) 1
  set η_band_L : ℝ := min (η / 32) 1
  have hηbY_pos : 0 < η_band_Y := lt_min (by positivity) one_pos
  have hηbL_pos : 0 < η_band_L := lt_min (by positivity) one_pos
  have hηb_sum : 2 * (η_band_Y + η_band_L) ≤ 3 * η / 16 - η / 32 := by
    have h1 : η_band_Y ≤ η / 32 := min_le_left _ _
    have h2 : η_band_L ≤ η / 32 := min_le_left _ _
    linarith
  set g : ℝ := (δ / 6) / M_H'
  have hg_pos : 0 < g := by positivity
  have hg_lt1 : g < 1 := by
    rw [div_lt_one hMH'_pos]
    dsimp only [M_H']
    linarith
  have hMH_ratio : M_H / M_H' = 1 - g := by
    dsimp only [M_H, M_H', g]
    field_simp [hMH'_pos.ne']; ring
  set ε_spec : ℝ := g / 4
  set η_tail : ℝ := g / 8
  have hε_spec : 0 < ε_spec := by positivity
  have hη_tail : 0 < η_tail := by positivity
  have hη_tail_lt : η_tail < 1 := by dsimp only [η_tail]; linarith
  obtain ⟨M_bands, hMb_gt⟩ := exists_nat_gt (16 * ((m : ℝ) + 1) / (η_band_L * g) + 1)
  have hMb_pos : 0 < M_bands := by
    have : (1 : ℝ) < (M_bands : ℝ) := by
      have hnn : 0 ≤ 16 * ((m : ℝ) + 1) / (η_band_L * g) := by positivity
      linarith
    exact_mod_cast (by linarith : (0 : ℝ) < (M_bands : ℝ))
  have hMb_term : ((m : ℝ) / η_band_L) * ((1 + ε_spec) / (M_bands : ℝ)) ≤ g / 8 := by
    have h1 : 16 * ((m : ℝ) + 1) / (η_band_L * g) < (M_bands : ℝ) := by linarith
    have h2 : 16 * ((m : ℝ) + 1) < (M_bands : ℝ) * (η_band_L * g) :=
      (div_lt_iff₀ (by positivity)).mp h1
    have hε1 : 1 + ε_spec ≤ 2 := by dsimp only [ε_spec]; linarith
    have hm1 : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    calc (m : ℝ) * (1 + ε_spec) ≤ ((m : ℝ) + 1) * 2 := by gcongr
      _ = (16 * ((m : ℝ) + 1)) / 8 := by ring
      _ ≤ ((M_bands : ℝ) * (η_band_L * g)) / 8 := by gcongr
      _ = (g / 8) * (η_band_L * (M_bands : ℝ)) := by ring
  set rpow_val : ℝ := (1 + ε_spec) ^ ((M_bands : ℝ)⁻¹)
  have hrpow_gt1 : 1 < rpow_val :=
    Real.one_lt_rpow (by linarith) (inv_pos.mpr (Nat.cast_pos.mpr hMb_pos))
  have hrpow_inv_lt1 : rpow_val⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrpow_gt1
  have hdenom_pos : 0 < 1 - rpow_val⁻¹ := sub_pos.mpr hrpow_inv_lt1
  set C_L : ℝ := ((m : ℝ) / η_band_L) * (2 * (1 - rpow_val⁻¹)⁻¹)
  have hCL_nn : 0 ≤ C_L := by positivity
  set t_ε : ℝ := min 1 ((g / 8) / (C_L + 1))
  have htε_pos : 0 < t_ε := lt_min one_pos (by positivity)
  have htε_le1 : t_ε ≤ 1 := min_le_left _ _
  set ε_L : ℝ := (t_ε ^ 2 / 4) ^ 2
  have hεL_pos : 0 < ε_L := by positivity
  have hεL_bound_sq : Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L) ≤ t_ε := by
    have hsq_ε : Real.sqrt ε_L = t_ε ^ 2 / 4 := by
      dsimp only [ε_L]
      exact Real.sqrt_sq (by positivity)
    have hq_nn : 0 ≤ t_ε ^ 2 / 4 := by positivity
    have hq_le1 : t_ε ^ 2 / 4 ≤ 1 := by nlinarith [htε_pos, htε_le1]
    have hε_le : ε_L ≤ t_ε ^ 2 / 4 := sq_le_self_of_nonneg_le_one hq_nn hq_le1
    have hsum : 2 * ε_L + 2 * Real.sqrt ε_L ≤ t_ε ^ 2 := by rw [hsq_ε]; linarith
    exact (Real.sqrt_le_sqrt hsum).trans_eq (Real.sqrt_sq htε_pos.le)
  have hL_term : C_L * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L) ≤ g / 8 := by
    calc C_L * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)
        ≤ C_L * t_ε := mul_le_mul_of_nonneg_left hεL_bound_sq hCL_nn
      _ ≤ (C_L + 1) * ((g / 8) / (C_L + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) htε_pos.le (by positivity)
      _ = g / 8 := by field_simp [(by positivity : C_L + 1 ≠ 0)]
  set t_Y : ℝ := min 1 (min (ε_L / 3) ((g / 4) * η_band_Y))
  have htY_pos : 0 < t_Y := lt_min one_pos (lt_min (by positivity) (by positivity))
  have htY_le1 : t_Y ≤ 1 := min_le_left _ _
  set u_Y : ℝ := min (ε_L / 4) (t_Y ^ 2 / 4)
  have huY_pos : 0 < u_Y := lt_min (by positivity) (by positivity)
  set η_Y : ℝ := u_Y ^ 2
  have hηY_pos : 0 < η_Y := by positivity
  have hηY_epsL : 2 * Real.sqrt η_Y + η_Y ≤ ε_L := by
    have hu_sq : Real.sqrt η_Y = u_Y := Real.sqrt_sq huY_pos.le
    have hu_le_ε : u_Y ≤ ε_L / 4 := min_le_left _ _
    have hu_le_t : u_Y ≤ t_Y ^ 2 / 4 := min_le_right _ _
    have hu_le1 : u_Y ≤ 1 := by nlinarith [htY_pos, htY_le1]
    have hη_le : η_Y ≤ u_Y := sq_le_self_of_nonneg_le_one huY_pos.le hu_le1
    rw [hu_sq]
    linarith
  have hηY_ratio : η_Y / η_band_Y ≤ g / 4 := by
    have hu_le_t : u_Y ≤ t_Y ^ 2 / 4 := min_le_right _ _
    have ht_g : t_Y ≤ (g / 4) * η_band_Y := (min_le_right _ _).trans (min_le_right _ _)
    have ht_sq_le : t_Y ^ 2 ≤ t_Y := sq_le_self_of_nonneg_le_one htY_pos.le htY_le1
    have hu_le_t1 : u_Y ≤ t_Y := hu_le_t.trans (by linarith)
    have hu1 : u_Y ≤ 1 := hu_le_t1.trans htY_le1
    have hη_le_t : η_Y ≤ t_Y := (sq_le_self_of_nonneg_le_one huY_pos.le hu1).trans hu_le_t1
    exact (div_le_iff₀ hηbY_pos).mpr (hη_le_t.trans ht_g)
  have hbudget : ((1 + ε_spec) / (1 - η_tail)) *
      (M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M_bands : ℝ) +
            2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
              Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L))) < 1 := by
    have hL_full : ((m : ℝ) / η_band_L) *
        ((1 + ε_spec) / (M_bands : ℝ) +
          2 * (1 - rpow_val⁻¹)⁻¹ * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) ≤ g / 4 := by
      rw [mul_add, ← mul_assoc]
      have h1 : C_L * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L) ≤ g / 8 := hL_term
      dsimp only [C_L] at h1
      linarith
    have hinner : M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M_bands : ℝ) +
            2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
              Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) ≤ 1 - g / 2 := by
      change M_H / M_H' + η_Y / η_band_Y +
        ((m : ℝ) / η_band_L) *
          ((1 + ε_spec) / (M_bands : ℝ) +
            2 * (1 - rpow_val⁻¹)⁻¹ * Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)) ≤ 1 - g / 2
      rw [hMH_ratio]
      linarith
    have h1η : 0 < 1 - η_tail := by linarith
    rw [div_mul_eq_mul_div, div_lt_one h1η]
    have hmult : (1 + ε_spec) * (1 - g / 2) < 1 - η_tail := by
      dsimp only [ε_spec, η_tail]
      nlinarith [sq_pos_of_pos hg_pos]
    calc (1 + ε_spec) * (M_H / M_H' + η_Y / η_band_Y +
          ((m : ℝ) / η_band_L) *
            ((1 + ε_spec) / (M_bands : ℝ) +
              2 * (1 - ((1 + ε_spec) ^ ((M_bands : ℝ)⁻¹))⁻¹)⁻¹ *
                Real.sqrt (2 * ε_L + 2 * Real.sqrt ε_L)))
        ≤ (1 + ε_spec) * (1 - g / 2) :=
          mul_le_mul_of_nonneg_left hinner (by positivity)
      _ < 1 - η_tail := hmult
  set gap_1 : ℝ := (δ / 12) / M_H
  have hgap1_pos : 0 < gap_1 := by positivity
  have hgap1_lt1 : gap_1 < 1 := by
    rw [div_lt_one hMH_pos]
    dsimp only [M_H]
    linarith
  have hMH_gap : M_H_w / M_H = 1 - gap_1 := by
    dsimp only [M_H_w, M_H, gap_1]
    field_simp [hMH_pos.ne']; ring
  set t_F : ℝ := min 1 (min (ε_L / 3) ((gap_1 / 2) * η_Y))
  have htF_pos : 0 < t_F := lt_min one_pos (lt_min (by positivity) (by positivity))
  have htF_le1 : t_F ≤ 1 := min_le_left _ _
  set u_F : ℝ := min (ε_L / 4) (t_F ^ 2 / 4)
  have hu_pos : 0 < u_F := lt_min (by positivity) (by positivity)
  set η_Y_F : ℝ := u_F ^ 2
  have hηYF_pos : 0 < η_Y_F := by positivity
  have hηYF_ratio : η_Y_F / η_Y ≤ gap_1 / 2 := by
    have hu_le_t : u_F ≤ t_F ^ 2 / 4 := min_le_right _ _
    have ht_eta : t_F ≤ (gap_1 / 2) * η_Y := (min_le_right _ _).trans (min_le_right _ _)
    have ht_sq_le : t_F ^ 2 ≤ t_F := sq_le_self_of_nonneg_le_one htF_pos.le htF_le1
    have hu_le_t1 : u_F ≤ t_F := hu_le_t.trans (by linarith)
    have hu1 : u_F ≤ 1 := hu_le_t1.trans htF_le1
    have hη_le_t : η_Y_F ≤ t_F := (sq_le_self_of_nonneg_le_one hu_pos.le hu1).trans hu_le_t1
    exact (div_le_iff₀ hηY_pos).mpr (hη_le_t.trans ht_eta)
  have hgap1_sum : M_H_w / M_H + η_Y_F / η_Y ≤ 1 - gap_1 / 2 := by
    rw [hMH_gap]; linarith
  set α_rem : ℝ := min (1 / 8) (gap_1 / 4)
  have hαrem_pos : 0 < α_rem := lt_min (by norm_num) (by positivity)
  have hαrem_lt1 : α_rem < 1 := (min_le_left _ _).trans_lt (by norm_num)
  set ρ_want : ℝ := min (1 / 8) ((δ / 12) / M_H_w)
  have hρ_want : 0 < ρ_want := lt_min (by norm_num) (by positivity)
  have hρ_want_le : ρ_want ≤ 1 / 8 := min_le_left _ _
  have hρ_want_E : hτ_re + δ / 6 ≤ M_H_w * (1 - ρ_want) := by
    have h1 : ρ_want ≤ (δ / 12) / M_H_w := min_le_right _ _
    have h2 : M_H_w * ρ_want ≤ δ / 12 := by
      calc M_H_w * ρ_want ≤ M_H_w * ((δ / 12) / M_H_w) :=
            mul_le_mul_of_nonneg_left h1 hMHw_pos.le
        _ = δ / 12 := mul_div_cancel₀ _ hMHw_pos.ne'
    dsimp only [M_H_w] at h2 ⊢
    linarith
  have hpig_lt1 : (1 - gap_1 / 2) / (1 - α_rem) + (gap_1 / 2) / 3 < 1 :=
    gap_div_sub_lt_one hgap1_pos hαrem_pos.le (by linarith) (min_le_right _ _)
  have hT_rem : (1 - α_rem) * (1 - ρ_want) ≥ 3 / 4 := by
    have h1 : α_rem ≤ 1 / 8 := min_le_left _ _
    calc (3 / 4 : ℝ) ≤ (7 / 8 : ℝ) * (7 / 8 : ℝ) := by norm_num
      _ ≤ (1 - α_rem) * (1 - ρ_want) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨M_bands, M_H_w, M_H, M_H', η_band_Y, η_band_L, ε_spec, η_tail, η_Y, ε_L, η_Y_F,
    α_rem, gap_1 / 2, ρ_want, hMb_pos, hMHw_pos, hMH_pos, hMH'_pos, hηbY_pos, hηbL_pos,
    hε_spec, hη_tail, hη_tail_lt, hηY_pos, hεL_pos, hηYF_pos, hαrem_pos, hαrem_lt1,
    half_pos hgap1_pos, hρ_want, by dsimp only [M_H']; linarith, hρ_want_E, hρ_want_le,
    hηb_sum, hηY_epsL, hgap1_sum, hpig_lt1, hT_rem, hbudget⟩

lemma tracial_pigeonhole_central {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    (hτ_tr : τ.IsTracialState)
    {R k' m : ℕ} (hk'_pos : 0 < k')
    {c : Fin R → M} (hc : ∀ i, StarProjection.IsCentralStarProjection (c i))
    (hc_orth : ∀ i₁ i₂, i₁ ≠ i₂ → c i₁ * c i₂ = 0)
    (hc_pos : ∀ i, 0 < (τ (c i)).re)
    {a : Fin k' → M} {h : M} (hh : 0 ≤ h) {y : Fin m → Fin k' → M}
    {M_H_w M_H η_Y_F η_Y α_rem gap_1 : ℝ}
    (hMH_w : 0 < M_H_w) (hMH : 0 < M_H) (hηYF : 0 ≤ η_Y_F) (hηY : 0 < η_Y)
    (hα_pos : 0 < α_rem) (hα_lt1 : α_rem < 1) (hgap : 0 < gap_1)
    (hpig_sum : (1 - gap_1) / (1 - α_rem) + gap_1 / 3 < 1)
    (hgap_le : M_H_w / M_H + η_Y_F / η_Y ≤ 1 - gap_1)
    (hT_ge : (3 / 4 : ℝ) * (k' : ℝ) ≤
      (∑ i : Fin R, ∑ r : Fin k', (τ (c i * (star (a r) * a r))).re))
    (hT_w_bound : ∀ i : Fin R, (τ (c i)).re ≤ 1)
    (hsum_c_le : ∑ i : Fin R, (τ (c i)).re ≤ 1)
    (hH_tot : ∑ r : Fin k', (τ (star (a r) * h * a r)).re ≤
      M_H_w * (∑ r : Fin k', (τ (star (a r) * a r)).re))
    (hY_tot : ∑ j : Fin m, ∑ s : Fin k', (τ (star (y j s) * y j s)).re ≤
      η_Y_F * (∑ r : Fin k', (τ (star (a r) * a r)).re))
    (hT_rem_le : (1 - α_rem) * (∑ r : Fin k', (τ (star (a r) * a r)).re) ≤
      ∑ i : Fin R, ∑ r : Fin k', (τ (c i * (star (a r) * a r))).re) :
    ∃ i₀ : Fin R,
      0 < ∑ r : Fin k', (τ (c i₀ * (star (a r) * a r))).re ∧
      ∑ r : Fin k', (τ (c i₀ * (star (a r) * h * a r))).re ≤
        M_H * ∑ r : Fin k', (τ (c i₀ * (star (a r) * a r))).re ∧
      ∑ j : Fin m, ∑ s : Fin k', (τ (c i₀ * (star (y j s) * y j s))).re ≤
        η_Y * ∑ r : Fin k', (τ (c i₀ * (star (a r) * a r))).re ∧
      (gap_1 / 4) * (k' : ℝ) * (τ (c i₀)).re ≤
        ∑ r : Fin k', (τ (c i₀ * (star (a r) * a r))).re := by
  let _ := hτ_tr; let _ := hc_orth; let _ := hc_pos; let _ := hT_w_bound
  let _ := hMH_w; let _ := hηYF; let _ := hα_pos
  have hk'_posR : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
  let c_sum : M := ∑ i : Fin R, c i
  have hcsum_p : IsStarProjection c_sum :=
    isStarProjection_finset_sum Finset.univ c (fun i _ ↦ (hc i).isStarProjection)
      (fun i₁ _ i₂ _ hne ↦ hc_orth i₁ i₂ hne)
  have hc_conj_nn : ∀ {z : M}, 0 ≤ z → ∀ i : Fin R, 0 ≤ (τ (c i * z)).re := fun {z} hz i ↦ by
    have heq : c i * z = star (c i) * z * c i := by
      rw [(hc i).isStarProjection.isSelfAdjoint.star_eq, mul_assoc, (hc i).mul_comm z,
        ← mul_assoc, (hc i).isStarProjection.isIdempotentElem.eq]
    rw [heq]
    exact (Complex.le_def.mp (map_nonneg τ (star_left_conjugate_nonneg hz (c i)))).1
  have hrem_conj_nn : ∀ {z : M}, 0 ≤ z → 0 ≤ (τ ((1 - c_sum) * z)).re := fun {z} hz ↦ by
    have hcsum_c : IsCentral c_sum := isCentral_finset_sum Finset.univ c
      fun i _ ↦ (isCentralStarProjection_iff.mp (hc i)).2
    have hrem_c : IsCentral (1 - c_sum) := isCentral_sub (isCentral_one M) hcsum_c
    have hrem_p : IsStarProjection (1 - c_sum) := hcsum_p.one_sub
    have heq : (1 - c_sum) * z = star (1 - c_sum) * z * (1 - c_sum) := by
      calc (1 - c_sum) * z = ((1 - c_sum) * (1 - c_sum)) * z := by rw [hrem_p.isIdempotentElem.eq]
        _ = (1 - c_sum) * (z * (1 - c_sum)) := by rw [mul_assoc, hrem_c z]
        _ = star (1 - c_sum) * z * (1 - c_sum) := by rw [hrem_p.isSelfAdjoint.star_eq, mul_assoc]
    rw [heq]
    exact (Complex.le_def.mp (map_nonneg τ (star_left_conjugate_nonneg hz (1 - c_sum)))).1
  have hsplit_sum : ∀ z : M, (∑ i : Fin R, (τ (c i * z)).re) + (τ ((1 - c_sum) * z)).re =
      (τ z).re := fun z ↦ by
    rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul]
    change (τ (c_sum * z)).re + (τ ((1 - c_sum) * z)).re = (τ z).re
    rw [← Complex.add_re, ← map_add, ← add_mul, add_sub_cancel, one_mul]
  let T_c : Fin R → ℝ := fun i ↦ ∑ r : Fin k', (τ (c i * (star (a r) * a r))).re
  let H_c : Fin R → ℝ := fun i ↦ ∑ r : Fin k', (τ (c i * (star (a r) * h * a r))).re
  let Y_c : Fin R → ℝ := fun i ↦ ∑ j : Fin m, ∑ s : Fin k', (τ (c i * (star (y j s) * y j s))).re
  have hT_nn : ∀ i, 0 ≤ T_c i := fun i ↦
    Finset.sum_nonneg fun r _ ↦ hc_conj_nn (star_mul_self_nonneg (a r)) i
  have hH_nn : ∀ i, 0 ≤ H_c i := fun i ↦
    Finset.sum_nonneg fun r _ ↦ by
      have hnn : 0 ≤ star (a r) * h * a r := by
        simpa only [mul_assoc] using star_left_conjugate_nonneg hh (a r)
      exact hc_conj_nn hnn i
  have hY_nn : ∀ i, 0 ≤ Y_c i := fun i ↦
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦
      hc_conj_nn (star_mul_self_nonneg (y j s)) i
  have hH_sum_le : ∑ i : Fin R, H_c i ≤ ∑ r : Fin k', (τ (star (a r) * h * a r)).re := by
    calc ∑ i : Fin R, H_c i = ∑ r : Fin k', ∑ i : Fin R, (τ (c i * (star (a r) * h * a r))).re :=
          Finset.sum_comm
      _ ≤ ∑ r : Fin k', (τ (star (a r) * h * a r)).re := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hnn : 0 ≤ star (a r) * h * a r := by
            simpa only [mul_assoc] using star_left_conjugate_nonneg hh (a r)
          have hrem := hrem_conj_nn hnn
          linarith [hsplit_sum (star (a r) * h * a r)]
  have hY_sum_le : ∑ i : Fin R, Y_c i ≤
      ∑ j : Fin m, ∑ s : Fin k', (τ (star (y j s) * y j s)).re := by
    calc ∑ i : Fin R, Y_c i
        = ∑ j : Fin m, ∑ s : Fin k', ∑ i : Fin R, (τ (c i * (star (y j s) * y j s))).re := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ ≤ ∑ j : Fin m, ∑ s : Fin k', (τ (star (y j s) * y j s)).re := by
          refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
          have hrem := hrem_conj_nn (star_mul_self_nonneg (y j s))
          linarith [hsplit_sum (star (y j s) * y j s)]
  have hT_tot_swap : ∑ i : Fin R, T_c i =
      ∑ i : Fin R, ∑ r : Fin k', (τ (c i * (star (a r) * a r))).re := rfl
  have hT_pos : 0 < ∑ i : Fin R, T_c i := by linarith
  have h1α : 0 < 1 - α_rem := sub_pos.mpr hα_lt1
  have htot_le : ∑ i : Fin R, (H_c i / M_H + Y_c i / η_Y + (gap_1 / 4) * (k' : ℝ) * (τ (c i)).re) <
      ∑ i : Fin R, T_c i := by
    have hsplit : ∑ i : Fin R, (H_c i / M_H + Y_c i / η_Y + (gap_1 / 4) * (k' : ℝ) * (τ (c i)).re) =
        (∑ i : Fin R, H_c i) / M_H + (∑ i : Fin R, Y_c i) / η_Y +
        (gap_1 / 4) * (k' : ℝ) * ∑ i : Fin R, (τ (c i)).re := by
      simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    rw [hsplit]
    have h1 : (∑ i : Fin R, H_c i) / M_H ≤
        (M_H_w / M_H) * ∑ r : Fin k', (τ (star (a r) * a r)).re := by
      calc (∑ i : Fin R, H_c i) / M_H
          ≤ (M_H_w * ∑ r : Fin k', (τ (star (a r) * a r)).re) / M_H :=
            div_le_div_of_nonneg_right (hH_sum_le.trans hH_tot) hMH.le
        _ = (M_H_w / M_H) * ∑ r : Fin k', (τ (star (a r) * a r)).re := by ring
    have h2 : (∑ i : Fin R, Y_c i) / η_Y ≤
        (η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re := by
      calc (∑ i : Fin R, Y_c i) / η_Y
          ≤ (η_Y_F * ∑ r : Fin k', (τ (star (a r) * a r)).re) / η_Y :=
            div_le_div_of_nonneg_right (hY_sum_le.trans hY_tot) hηY.le
        _ = (η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re := by ring
    have h3 : (M_H_w / M_H + η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re ≤
        ((1 - gap_1) / (1 - α_rem)) * ∑ i : Fin R, T_c i := by
      have hT_tot_nn : 0 ≤ ∑ r : Fin k', (τ (star (a r) * a r)).re :=
        Finset.sum_nonneg fun r _ ↦
          (Complex.le_def.mp (map_nonneg τ (star_mul_self_nonneg (a r)))).1
      have hsub1 : (M_H_w / M_H + η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re ≤
          (1 - gap_1) * ∑ r : Fin k', (τ (star (a r) * a r)).re :=
        mul_le_mul_of_nonneg_right hgap_le hT_tot_nn
      have hsub2 : ∑ r : Fin k', (τ (star (a r) * a r)).re ≤ (1 - α_rem)⁻¹ * ∑ i : Fin R, T_c i :=
        (le_inv_mul_iff₀ h1α).mpr hT_rem_le
      have h1g_nn : 0 ≤ 1 - gap_1 := by
        have : 0 ≤ M_H_w / M_H + η_Y_F / η_Y := by positivity
        linarith
      calc (M_H_w / M_H + η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re
          ≤ (1 - gap_1) * ∑ r : Fin k', (τ (star (a r) * a r)).re := hsub1
        _ ≤ (1 - gap_1) * ((1 - α_rem)⁻¹ * ∑ i : Fin R, T_c i) :=
            mul_le_mul_of_nonneg_left hsub2 h1g_nn
        _ = ((1 - gap_1) / (1 - α_rem)) * ∑ i : Fin R, T_c i := by ring
    have h4 : (gap_1 / 4) * (k' : ℝ) * ∑ i : Fin R, (τ (c i)).re ≤
        (gap_1 / 3) * ∑ i : Fin R, T_c i := by
      calc (gap_1 / 4) * (k' : ℝ) * ∑ i : Fin R, (τ (c i)).re
          ≤ (gap_1 / 4) * (k' : ℝ) * 1 := mul_le_mul_of_nonneg_left hsum_c_le (by positivity)
        _ = (gap_1 / 3) * ((3 / 4 : ℝ) * (k' : ℝ)) := by ring
        _ ≤ (gap_1 / 3) * ∑ i : Fin R, T_c i :=
            mul_le_mul_of_nonneg_left hT_ge (by positivity)
    calc (∑ i : Fin R, H_c i) / M_H + (∑ i : Fin R, Y_c i) / η_Y +
          (gap_1 / 4) * (k' : ℝ) * ∑ i : Fin R, (τ (c i)).re
        ≤ (M_H_w / M_H + η_Y_F / η_Y) * ∑ r : Fin k', (τ (star (a r) * a r)).re +
          (gap_1 / 4) * (k' : ℝ) * ∑ i : Fin R, (τ (c i)).re := by linarith
      _ ≤ ((1 - gap_1) / (1 - α_rem)) * ∑ i : Fin R, T_c i +
          (gap_1 / 3) * ∑ i : Fin R, T_c i := add_le_add h3 h4
      _ = ((1 - gap_1) / (1 - α_rem) + gap_1 / 3) * ∑ i : Fin R, T_c i := by ring
      _ < 1 * ∑ i : Fin R, T_c i := mul_lt_mul_of_pos_right hpig_sum hT_pos
      _ = ∑ i : Fin R, T_c i := one_mul _
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_lt_of_sum_lt htot_le
  have hTc_pos : 0 < T_c i₀ := by
    have h1 : 0 ≤ H_c i₀ / M_H + Y_c i₀ / η_Y + (gap_1 / 4) * (k' : ℝ) * (τ (c i₀)).re := by
      have := hH_nn i₀; have := hY_nn i₀; have := (hc_pos i₀).le; positivity
    linarith
  have hHc_le : H_c i₀ ≤ M_H * T_c i₀ := by
    have := hY_nn i₀; have := (hc_pos i₀).le
    have h2 : 0 ≤ Y_c i₀ / η_Y + (gap_1 / 4) * (k' : ℝ) * (τ (c i₀)).re := by positivity
    have hlt : H_c i₀ / M_H ≤ T_c i₀ := by linarith
    exact ((div_le_iff₀ hMH).mp hlt).trans_eq (mul_comm _ _)
  have hYc_le : Y_c i₀ ≤ η_Y * T_c i₀ := by
    have := hH_nn i₀; have := (hc_pos i₀).le
    have h2 : 0 ≤ H_c i₀ / M_H + (gap_1 / 4) * (k' : ℝ) * (τ (c i₀)).re := by positivity
    have hlt : Y_c i₀ / η_Y ≤ T_c i₀ := by linarith
    exact ((div_le_iff₀ hηY).mp hlt).trans_eq (mul_comm _ _)
  have hfloor : (gap_1 / 4) * (k' : ℝ) * (τ (c i₀)).re ≤ T_c i₀ := by
    have := hH_nn i₀; have := hY_nn i₀
    have h2 : 0 ≤ H_c i₀ / M_H + Y_c i₀ / η_Y := by positivity
    linarith
  exact ⟨i₀, hTc_pos, hHc_le, hYc_le, hfloor⟩

private lemma centralSliceMap_toGNS_pave_sq_eq
    {τ : M →ₚ[ℂ] ℂ} {c' q : M} (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ c').re) (hc'q : c' * q = q) (x : M) :
    ‖(centralSliceMap hc' hc'_pos).toGNS (q * x * q - (centralSliceMap hc' hc'_pos) x • q)‖ ^ 2 =
      (τ c').re⁻¹ * ‖τ.toGNS (q * x * q - (τ (c' * x) / τ c') • q)‖ ^ 2 := by
  have hc'_real : τ c' = ((τ c').re : ℂ) :=
    Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ hc'.isStarProjection).2
  have hτ'_eq : centralSliceMap hc' hc'_pos x = τ (c' * x) / τ c' := by
    change (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * x) = τ (c' * x) / τ c'
    conv_rhs => rw [hc'_real]
    rw [div_eq_inv_mul]; push_cast; ring
  have hc'err : c' * (q * x * q - (τ (c' * x) / τ c') • q) =
      q * x * q - (τ (c' * x) / τ c') • q := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, hc'q, mul_smul_comm, hc'q]
  have hn := norm_toGNS_sub_of_central_mul hc' hc'_pos hc'err
  rw [hτ'_eq]
  calc ‖(centralSliceMap hc' hc'_pos).toGNS (q * x * q - (τ (c' * x) / τ c') • q)‖ ^ 2
      = (τ c').re⁻¹ * ((τ c').re *
          ‖(centralSliceMap hc' hc'_pos).toGNS (q * x * q - (τ (c' * x) / τ c') • q)‖ ^ 2) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc'_pos.ne', one_mul]
    _ = (τ c').re⁻¹ * ‖τ.toGNS (q * x * q - (τ (c' * x) / τ c') • q)‖ ^ 2 := by rw [← hn]

private lemma slice_quantized_from_paving
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    {m k : ℕ} (hk_pos : 0 < k)
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    {u : Fin m → M} (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {h : M} {a_new : Fin k → M} {mu : Fin m → Fin k → Fin k → ℂ}
    {M_h C_H C_lam θ δ η τ_max δ_osc ε_p : ℝ}
    (hMh_pos : 0 < M_h) (hh_le : ‖h‖ ≤ M_h)
    (ha_new_on : ∀ α β : Fin k,
      centralSliceMap hc hc_pos (star (a_new α) * a_new β) = if α = β then 1 else 0)
    (hC_lam : 0 ≤ C_lam) (hmu_le : ∀ j β α, ‖mu j β α‖ ≤ C_lam)
    (hη : 0 < η) (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hε_p_pos : 0 < ε_p)
    (hε_theta : 2 * ε_p ≤ θ ^ 2 * (k : ℝ) / 2)
    (hε_y : Real.sqrt (((m : ℝ) + 1) * (k : ℝ)) * Real.sqrt ε_p ≤ η / 16 * (k : ℝ))
    (hε_H : Real.sqrt (k : ℝ) * Real.sqrt ε_p ≤ δ / 6 * (k : ℝ))
    (hθ_delta : 3 * M_h * θ ≤ δ / 6)
    (hθ_eta : ((m : ℝ) + 1) * ((1 + C_lam * (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16)
    (hosc_aa : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c → ∀ α β : Fin k,
      ‖centralSliceMap hc' hc'_pos (star (a_new α) * a_new β) -
        centralSliceMap hc hc_pos (star (a_new α) * a_new β)‖ ≤ δ_osc)
    (hosc_H : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c →
      ∑ α : Fin k, ((centralSliceMap hc' hc'_pos) (star (a_new α) * h * a_new α)).re ≤
        (C_H + 2 * δ / 3) * (k : ℝ))
    (hosc_y : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c →
      ∑ j : Fin m, ∑ α : Fin k,
        ((centralSliceMap hc' hc'_pos) (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        (3 * η / 16) * (k : ℝ))
    (hosc_rho : 2 * (k : ℝ) ^ 2 * δ_osc ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2)
    {c' q Q V : M} (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ c').re) (hc'_le : StarProjection.ProjLe c' c)
    (hqp0 : IsStarProjection q) (hq0_pos : 0 < (τ q).re) (hc'q : c' * q = q) (hqc' : q * c' = q)
    (hQp : IsStarProjection Q) (hQ_le_c' : StarProjection.ProjLe Q c')
    (hQ_τ : (τ Q).re = (k : ℝ) * (τ q).re)
    {v : Fin k → M} (hv_star : ∀ r, star (v r) * v r = q)
    (hv_right : ∀ r, v r * q = v r)
    (hv_orth : ∀ r s, r ≠ s → star (v r) * v s = 0)
    (hvr_Q : ∀ r, star (v r) * Q = star (v r))
    (hQ_sum : ∑ r : Fin k, v r * star (v r) = Q)
    (hV_star_V : star V * V = Q) (hVQ : V * Q = V)
    (hVp : IsStarProjection (V * star V))
    (hc'p : c' * (V * star V) = V * star V) (hc'V : c' * V = V)
    (hVX_le : ‖τ.toGNS (V - ∑ r : Fin k, (c' * a_new r) * star (v r))‖ ≤
      ‖τ.toGNS (star (∑ r : Fin k, (c' * a_new r) * star (v r)) *
        (∑ r : Fin k, (c' * a_new r) * star (v r)) - Q)‖)
    (hp_τ : (τ (V * star V)).re = (τ Q).re)
    (hp_pos : 0 < (τ (V * star V)).re) (hp_le_τmax : (τ (V * star V)).re ≤ τ_max)
    (hpave_aa : ∑ α : Fin k, ∑ β : Fin k,
      ‖(centralSliceMap hc' hc'_pos).toGNS
        (q * (star (a_new α) * a_new β) * q -
          (centralSliceMap hc' hc'_pos) (star (a_new α) * a_new β) • q)‖ ^ 2 ≤
      ε_p * (centralSliceMap hc' hc'_pos q).re)
    (hpave_H : ∑ α : Fin k,
      ‖(centralSliceMap hc' hc'_pos).toGNS
        (q * (star (a_new α) * h * a_new α) * q -
          (centralSliceMap hc' hc'_pos) (star (a_new α) * h * a_new α) • q)‖ ^ 2 ≤
      ε_p * (centralSliceMap hc' hc'_pos q).re)
    (hpave_y : ∑ j : Fin m, ∑ α : Fin k,
      ‖(centralSliceMap hc' hc'_pos).toGNS
        (q * (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β)) * q -
          (centralSliceMap hc' hc'_pos)
            (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
              (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β)) • q)‖ ^ 2 ≤
      ε_p * (centralSliceMap hc' hc'_pos q).re) :
    ∃ (p : M) (e : Fin k → Fin k → M) (b : Fin m → M),
      IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧
      (∀ r s, star (e r s) = e s r) ∧
      (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = p) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e r s) ∧
      (∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re) ∧
      ((τ (p * h * p)).re ≤ (C_H + δ) * (τ p).re) := by
  have hu_norm : ∀ j, ‖u j‖ ≤ 1 := fun j ↦ norm_le_one_of_star_mul_self_eq_one (hu j).1
  let τ' := centralSliceMap hc' hc'_pos
  have hτ'_tr : τ'.IsTracialState := centralSliceMap_isTracialState hτ hc' hc'_pos
  have hτ'q_pos : 0 < (τ' q).re := by
    change 0 < ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * q)).re
    rw [hc'q, Complex.re_ofReal_mul]
    exact mul_pos (inv_pos.mpr hc'_pos) hq0_pos
  have hτ'q_real : τ' q = ((τ' q).re : ℂ) :=
    Complex.ext rfl (positiveLinearMap_map_proj_nonneg_im_zero τ' hqp0).2
  let p : M := V * star V
  let X : M := ∑ r : Fin k, (c' * a_new r) * star (v r)
  have hc'X : c' * X = X := by
    dsimp only [X]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← mul_assoc, ← mul_assoc, hc'.isStarProjection.isIdempotentElem.eq]
  have hp_τ' : (τ' p).re = (τ' Q).re := by
    change ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * p)).re =
      ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * Q)).re
    rw [hc'p, hQ_le_c'.mul_eq_right hQp hc'.isStarProjection,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hp_τ]
  have hp_re' : (τ' p).re = (k : ℝ) * (τ' q).re := by
    rw [hp_τ']
    change ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * Q)).re =
      (k : ℝ) * ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * q)).re
    rw [hQ_le_c'.mul_eq_right hQp hc'.isStarProjection, hc'q,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hQ_τ]
    ring
  have hVX_le' : ‖τ'.toGNS (V - X)‖ ≤ ‖τ'.toGNS (star X * X - Q)‖ := by
    have h1 : c' * (V - X) = V - X := by rw [mul_sub, hc'V, hc'X]
    have h2 : c' * (star X * X - Q) = star X * X - Q := by
      rw [mul_sub, ← mul_assoc, (hc'.mul_comm (star X)).symm, mul_assoc, hc'X,
        hQ_le_c'.mul_eq_right hQp hc'.isStarProjection]
    have hn1 := norm_toGNS_sub_of_central_mul hc' hc'_pos h1
    have hn2 := norm_toGNS_sub_of_central_mul hc' hc'_pos h2
    have hsq : ‖τ'.toGNS (V - X)‖ ^ 2 ≤ ‖τ'.toGNS (star X * X - Q)‖ ^ 2 := by
      have hVX_sq : ‖τ.toGNS (V - X)‖ ^ 2 ≤ ‖τ.toGNS (star X * X - Q)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hVX_le 2
      rw [hn1, hn2] at hVX_sq
      exact (mul_le_mul_iff_right₀ hc'_pos).mp hVX_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) hsq
  have hc'_pair : ∀ x y : M, star (c' * x) * (c' * y) = c' * (star x * y) := fun x y ↦
    calc star (c' * x) * (c' * y)
        = (star x * c') * (c' * y) := by rw [star_mul, hc'.isStarProjection.isSelfAdjoint.star_eq]
      _ = star x * (c' * c') * y := by simp only [mul_assoc]
      _ = (star x * c') * y := by rw [hc'.isStarProjection.isIdempotentElem.eq]
      _ = (c' * star x) * y := by rw [hc'.mul_comm (star x)]
      _ = c' * (star x * y) := mul_assoc _ _ _
  have hc'_triple : ∀ x : M, star (c' * x) * h * (c' * x) = c' * (star x * h * x) := fun x ↦
    calc star (c' * x) * h * (c' * x)
        = ((star x * c') * h) * (c' * x) := by
            rw [star_mul, hc'.isStarProjection.isSelfAdjoint.star_eq]
      _ = ((c' * star x) * h) * (c' * x) := by rw [hc'.mul_comm (star x)]
      _ = c' * ((star x * h) * (c' * x)) := by simp only [mul_assoc]
      _ = c' * (c' * (star x * h * x)) := by
            congr 1
            calc (star x * h) * (c' * x)
                = ((star x * h) * c') * x := (mul_assoc _ _ _).symm
              _ = (c' * (star x * h)) * x := by rw [hc'.mul_comm (star x * h)]
              _ = c' * (star x * h * x) := mul_assoc _ _ _
      _ = (c' * c') * (star x * h * x) := (mul_assoc _ _ _).symm
      _ = c' * (star x * h * x) := by rw [hc'.isStarProjection.isIdempotentElem.eq]
  have hq_ca : ∀ α β : Fin k,
      q * (star (c' * a_new α) * (c' * a_new β)) * q = q * (star (a_new α) * a_new β) * q :=
    fun α β ↦ by rw [hc'_pair, ← mul_assoc q c', hqc']
  have hτ_ca : ∀ α β : Fin k,
      τ' (star (c' * a_new α) * (c' * a_new β)) = τ' (star (a_new α) * a_new β) := fun α β ↦ by
    change (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (c' * a_new α) * (c' * a_new β))) =
      (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (a_new α) * a_new β))
    rw [hc'_pair, ← mul_assoc, hc'.isStarProjection.isIdempotentElem.eq]
  have hpave_aa' : ∑ α : Fin k, ∑ β : Fin k,
      ‖τ'.toGNS (q * (star (c' * a_new α) * (c' * a_new β)) * q -
        τ' (star (c' * a_new α) * (c' * a_new β)) • q)‖ ^ 2 ≤ ε_p * (τ' q).re := by
    simpa only [hq_ca, hτ_ca] using hpave_aa
  have hq_ch : ∀ α : Fin k,
      q * (star (c' * a_new α) * h * (c' * a_new α)) * q =
      q * (star (a_new α) * h * a_new α) * q := fun α ↦ by
    rw [hc'_triple, ← mul_assoc q c', hqc']
  have hτ_ch : ∀ α : Fin k,
      τ' (star (c' * a_new α) * h * (c' * a_new α)) =
      τ' (star (a_new α) * h * a_new α) := fun α ↦ by
    change (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (c' * a_new α) * h * (c' * a_new α))) =
      (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (a_new α) * h * a_new α))
    rw [hc'_triple, ← mul_assoc, hc'.isStarProjection.isIdempotentElem.eq]
  have hpave_H' : ∑ α : Fin k,
      ‖τ'.toGNS (q * (star (c' * a_new α) * h * (c' * a_new α)) * q -
        τ' (star (c' * a_new α) * h * (c' * a_new α)) • q)‖ ^ 2 ≤ ε_p * (τ' q).re := by
    simpa only [hq_ch, hτ_ch] using hpave_H
  let y_new : Fin m → Fin k → M := fun j α ↦ u j * a_new α - ∑ β : Fin k, mu j β α • a_new β
  let y_c' : Fin m → Fin k → M := fun j α ↦
    u j * (c' * a_new α) - ∑ β : Fin k, mu j β α • (c' * a_new β)
  have hy_c'_eq : ∀ j α, y_c' j α = c' * y_new j α := fun j α ↦ by
    dsimp only [y_c', y_new]
    rw [mul_sub, Finset.mul_sum, ← mul_assoc (u j), hc'.mul_comm (u j), mul_assoc]
    congr 1; exact Finset.sum_congr rfl fun β _ ↦ (mul_smul_comm _ _ _).symm
  have hq_cy : ∀ j α,
      q * (star (y_c' j α) * y_c' j α) * q = q * (star (y_new j α) * y_new j α) * q :=
    fun j α ↦ by rw [hy_c'_eq j α, hc'_pair, ← mul_assoc q c', hqc']
  have hτ_cy : ∀ j α, τ' (star (y_c' j α) * y_c' j α) = τ' (star (y_new j α) * y_new j α) :=
    fun j α ↦ by
      change (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (y_c' j α) * y_c' j α)) =
        (((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (star (y_new j α) * y_new j α))
      rw [hy_c'_eq j α, hc'_pair, ← mul_assoc, hc'.isStarProjection.isIdempotentElem.eq]
  have hpave_y' : ∑ j : Fin m, ∑ α : Fin k,
      ‖τ'.toGNS (q * (star (y_c' j α) * y_c' j α) * q - τ' (star (y_c' j α) * y_c' j α) • q)‖ ^ 2 ≤
      ε_p * (τ' q).re := by
    simpa only [hq_cy, hτ_cy] using hpave_y
  have ha_inner' : ∀ α β : Fin k,
      ‖τ' (star (c' * a_new α) * (c' * a_new β)) - (if α = β then 1 else 0)‖ ≤ 3 * (δ_osc / 3) :=
    fun α β ↦ by
      rw [hτ_ca α β, ← ha_new_on α β]
      have hle := hosc_aa c' hc' hc'_pos hc'_le α β
      linarith
  have hρ_theta' : 2 * (k : ℝ) ^ 2 * (3 * (δ_osc / 3)) ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2 := by
    simpa only [show 3 * (δ_osc / 3) = δ_osc by ring] using hosc_rho
  have hVX_bound : ‖τ'.toGNS (V - X)‖ ≤ θ * Real.sqrt (τ' p).re :=
    quantized_polar_norm_le hτ'_tr.map_mul_comm hk_pos hqp0 hτ'q_pos hv_star (fun _ ↦ rfl)
      hv_right hv_orth hQ_sum rfl hVX_le' hθ_pos hp_re' ha_inner' hpave_aa' hρ_theta' hε_theta
  let e : Fin k → Fin k → M := fun r s ↦ V * v r * star (v s) * star V
  obtain ⟨he_star, he_mul, he_sum⟩ :=
    matrixUnits_of_partialIsometries hv_star hv_right hv_orth hvr_Q hQ_sum hV_star_V hVQ
  let b : Fin m → M := fun j ↦ ∑ r : Fin k, ∑ s : Fin k, mu j r s • e r s
  have hml : ∀ x y : M, ‖τ'.toGNS (x * y)‖ ≤ ‖x‖ * ‖τ'.toGNS y‖ := fun x y ↦
    norm_toGNS_mul_left_abs τ' (one := (1 : M))
      (fun z ↦ by
        have h1 := le_norm_smul_one_of_nonneg (star_mul_self_nonneg z)
        rwa [CStarRing.norm_star_mul_self, ← sq] at h1)
      one_mul x y
  have hmr : ∀ x y : M, ‖τ'.toGNS (x * y)‖ ≤ ‖τ'.toGNS x‖ * ‖y‖ :=
    norm_toGNS_mul_right_abs hτ'_tr.map_mul_comm hml
  have hy_sum' : ∑ j : Fin m, ∑ α : Fin k, (τ' (star (y_c' j α) * y_c' j α)).re ≤
      (3 * η / 16) * (k : ℝ) := by
    have hre : ∀ j α, (τ' (star (y_c' j α) * y_c' j α)).re =
        (τ' (star (y_new j α) * y_new j α)).re := fun j α ↦ congrArg Complex.re (hτ_cy j α)
    simp_rw [hre]; exact hosc_y c' hc' hc'_pos hc'_le
  have hH_sum' : ∑ α : Fin k, (τ' (star (c' * a_new α) * h * (c' * a_new α))).re ≤
      (C_H + 2 * δ / 3) * (k : ℝ) := by
    have hre : ∀ α, (τ' (star (c' * a_new α) * h * (c' * a_new α))).re =
        (τ' (star (a_new α) * h * a_new α)).re := fun α ↦ congrArg Complex.re (hτ_ch α)
    simp_rw [hre]
    exact hosc_H c' hc' hc'_pos hc'_le
  have hunit_τ' : ∑ j : Fin m, ‖τ'.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ' p).re :=
    quantized_unitary_defect_le_clam hτ'_tr.map_mul_comm hml hmr hk_pos hqp0 hQp hτ'q_pos hτ'q_real
      hp_re' hv_star hv_right hv_orth hvr_Q hu_norm hC_lam hmu_le (fun _ _ ↦ rfl) hV_star_V hVQ
      rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) hη hε_p_pos hy_sum' hpave_y' hVX_bound hθ_eta hε_y
  have henr_τ' : (τ' (p * h * p)).re ≤ (C_H + δ) * (τ' p).re :=
    quantized_energy_bound_const hτ'_tr.map_mul_comm hml hk_pos hqp0 hQp hτ'q_pos hτ'q_real
      hp_τ' hp_re' hv_star hv_orth hV_star_V hVQ rfl rfl hMh_pos hh_le hθ_pos hθ_le1 hε_p_pos
      hθ_delta hε_H hH_sum' hpave_H' hVX_bound
  have hτ'_p : (τ' p).re = (τ c').re⁻¹ * (τ p).re := by
    change ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * p)).re = _
    rw [hc'p, Complex.re_ofReal_mul]
  have hunit_τ : ∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re := by
    have hmul_c' : ∀ j : Fin m, c' * (u j * p - b j) = u j * p - b j := fun j ↦ by
      have hc'b : c' * b j = b j := by
        dsimp only [b]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ ↦ by
          dsimp only [e]
          rw [mul_smul_comm]; congr 1
          simp only [← mul_assoc, hc'V]
      rw [mul_sub, ← mul_assoc, ← hc'.mul_comm (u j), mul_assoc, hc'p, hc'b]
    have hnorm_j : ∀ j : Fin m,
        ‖τ.toGNS (u j * p - b j)‖ ^ 2 = (τ c').re * ‖τ'.toGNS (u j * p - b j)‖ ^ 2 := fun j ↦
      norm_toGNS_sub_of_central_mul hc' hc'_pos (hmul_c' j)
    simp_rw [hnorm_j, ← Finset.mul_sum]
    calc (τ c').re * ∑ j : Fin m, ‖τ'.toGNS (u j * p - b j)‖ ^ 2
        ≤ (τ c').re * (η * (τ' p).re) := mul_le_mul_of_nonneg_left hunit_τ' hc'_pos.le
      _ = η * ((τ c').re * ((τ c').re⁻¹ * (τ p).re)) := by rw [hτ'_p]; ring
      _ = η * (τ p).re := by rw [mul_inv_cancel_left₀ hc'_pos.ne']
  have henr_τ : (τ (p * h * p)).re ≤ (C_H + δ) * (τ p).re := by
    have hτ'_php : (τ' (p * h * p)).re = (τ c').re⁻¹ * (τ (p * h * p)).re := by
      change ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * (p * h * p))).re = _
      have heq : c' * (p * h * p) = p * h * p := by
        calc c' * (p * h * p) = (c' * p) * h * p := by simp only [mul_assoc]
          _ = p * h * p := by rw [hc'p]
      rw [heq, Complex.re_ofReal_mul]
    rw [hτ'_php, hτ'_p] at henr_τ'
    have hmul := mul_le_mul_of_nonneg_left henr_τ' hc'_pos.le
    calc (τ (p * h * p)).re = (τ c').re * ((τ c').re⁻¹ * (τ (p * h * p)).re) :=
          (mul_inv_cancel_left₀ hc'_pos.ne' (τ (p * h * p)).re).symm
      _ ≤ (τ c').re * ((C_H + δ) * ((τ c').re⁻¹ * (τ p).re)) := hmul
      _ = (C_H + δ) * (τ p).re := by
          rw [mul_left_comm (τ c').re, mul_inv_cancel_left₀ hc'_pos.ne']
  exact ⟨p, e, b, hVp, hp_pos, hp_le_τmax, he_star, he_mul, he_sum, fun j ↦ ⟨mu j, rfl⟩,
    hunit_τ, henr_τ⟩

lemma exists_quantized_on_slice_complete
    (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {m k : ℕ} (hk_pos : 0 < k)
    {c : M} (hc : StarProjection.IsCentralStarProjection c) (hc_pos : 0 < (τ c).re)
    {u : Fin m → M} (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {h : M} {a_new : Fin k → M} {mu : Fin m → Fin k → Fin k → ℂ}
    {M_h C_H C_lam θ δ η τ_max δ_osc : ℝ}
    (hMh_pos : 0 < M_h) (hh_le : ‖h‖ ≤ M_h)
    (ha_new_on : ∀ α β : Fin k,
      centralSliceMap hc hc_pos (star (a_new α) * a_new β) = if α = β then 1 else 0)
    (hC_lam : 0 ≤ C_lam) (hmu_le : ∀ j β α, ‖mu j β α‖ ≤ C_lam)
    (hδ : 0 < δ) (hη : 0 < η) (hτ_max : 0 < τ_max)
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1)
    (hθ_delta : 3 * M_h * θ ≤ δ / 6)
    (hθ_eta : ((m : ℝ) + 1) * ((1 + C_lam * (k : ℝ) ^ 2) * θ) ^ 2 ≤ η / 16)
    (hosc_aa : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c → ∀ α β : Fin k,
      ‖centralSliceMap hc' hc'_pos (star (a_new α) * a_new β) -
        centralSliceMap hc hc_pos (star (a_new α) * a_new β)‖ ≤ δ_osc)
    (hosc_H : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c →
      ∑ α : Fin k, ((centralSliceMap hc' hc'_pos) (star (a_new α) * h * a_new α)).re ≤
        (C_H + 2 * δ / 3) * (k : ℝ))
    (hosc_y : ∀ (c' : M) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ c').re), StarProjection.ProjLe c' c →
      ∑ j : Fin m, ∑ α : Fin k,
        ((centralSliceMap hc' hc'_pos) (star (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
          (u j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        (3 * η / 16) * (k : ℝ))
    (hosc_rho : 2 * (k : ℝ) ^ 2 * δ_osc ^ 2 ≤ θ ^ 2 * (k : ℝ) / 2) :
    ∃ (p : M) (e : Fin k → Fin k → M) (b : Fin m → M),
      IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧
      (∀ r s, star (e r s) = e s r) ∧
      (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = p) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e r s) ∧
      (∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re) ∧
      ((τ (p * h * p)).re ≤ (C_H + δ) * (τ p).re) := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  let y_new : Fin m → Fin k → M := fun j α ↦ u j * a_new α - ∑ β : Fin k, mu j β α • a_new β
  let ι := (Fin k × Fin k) ⊕ Fin k ⊕ (Fin m × Fin k)
  let d_f : ℕ := Fintype.card ι
  let eqF : Fin d_f ≃ ι := (Fintype.equivFin ι).symm
  let F_ι : ι → M := Sum.elim (fun p ↦ star (a_new p.1) * a_new p.2)
    (Sum.elim (fun s ↦ star (a_new s) * h * a_new s)
      (fun p ↦ star (y_new p.1 p.2) * y_new p.1 p.2))
  let F : Fin d_f → M := fun i ↦ F_ι (eqF i)
  let ε_p : ℝ := min (θ ^ 2 * (k : ℝ) / 4) (min ((δ * Real.sqrt (k : ℝ) / 6) ^ 2)
    ((η * (k : ℝ) / (16 * Real.sqrt (((m : ℝ) + 1) * (k : ℝ)))) ^ 2))
  obtain ⟨hε_p_pos, hε_theta, hε_y, hε_H⟩ := quantized_eps_bounds (m := m) hk_pos hδ hη hθ_pos
  let τ_max_pave : ℝ := min (τ_max / (k : ℝ)) ((k : ℝ)⁻¹)
  have hτ_max_pave : 0 < τ_max_pave := lt_min (div_pos hτ_max hk_posR) (inv_pos.mpr hk_posR)
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, map_zero, Complex.zero_re] at hc_pos; linarith
  obtain ⟨c', N, hN_nz, q_part, hc', hc'0, hc'_le, hqp, hqo, hqeq, hqsum, hN_inv_le, hq0_pos,
      hpave⟩ :=
    exists_central_paving_proj_tracial hno_ab hτ hfaith hτ_ul hc hc0 F hε_p_pos hτ_max_pave
  have hc'_pos : 0 < (τ c').re :=
    re_pos_of_isStarProjection_ne_zero hfaith hc'.isStarProjection hc'0
  have hN_pos : 0 < N := NeZero.pos N
  have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hk_le_N : k ≤ N := by
    have h1 : (N : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ := hN_inv_le.trans (min_le_right _ _)
    have h2 : (k : ℝ) ≤ (N : ℝ) := (inv_le_inv₀ hN_posR hk_posR).mp h1
    exact_mod_cast h2
  let q : M := q_part 0
  have hqp0 : IsStarProjection q := hqp 0
  let qr : Fin k → M := fun r ↦ q_part ⟨r.val, lt_of_lt_of_le r.isLt hk_le_N⟩
  have hqrp : ∀ r : Fin k, IsStarProjection (qr r) := fun r ↦ hqp _
  have hqro : ∀ r s : Fin k, r ≠ s → qr r * qr s = 0 := fun r s hrs ↦
    hqo _ _ (fun h ↦ hrs (Fin.ext (by simpa using congrArg Fin.val h)))
  have hqreq : ∀ r : Fin k, StarProjection.MurrayVonNeumannEquiv q (qr r) := fun r ↦ hqeq _ _
  have hv_ex : ∀ r : Fin k, ∃ v : M, star v * v = q ∧ v * star v = qr r ∧
      qr r * v = v ∧ v * q = v := fun r ↦ by
    obtain ⟨w, hw_star, hw_mul⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp (hqreq r)
    let v : M := qr r * w * q
    have hv := StarProjection.normalized_partialIsometry_of_star_mul hqp0 (hqrp r) hw_star hw_mul
    exact ⟨v, hv.1, hv.2.1,
      by dsimp only [v]; rw [← mul_assoc, ← mul_assoc, (hqrp r).isIdempotentElem.eq],
      by dsimp only [v]; rw [mul_assoc, hqp0.isIdempotentElem.eq]⟩
  choose v hv_star hv_mul hv_left hv_right using hv_ex
  have hvr_qr : ∀ r : Fin k, star (v r) = star (v r) * qr r := fun r ↦ by
    simpa [star_mul, (hqrp r).isSelfAdjoint.star_eq] using congrArg star (hv_left r).symm
  have hv_orth : ∀ r s : Fin k, r ≠ s → star (v r) * v s = 0 := fun r s hrs ↦ by
    calc star (v r) * v s = star (v r) * (qr r * qr s) * v s := by
          rw [← mul_assoc, ← hvr_qr r, mul_assoc, hv_left s]
      _ = 0 := by rw [hqro r s hrs, mul_zero, zero_mul]
  let Q : M := ∑ r : Fin k, qr r
  have hQp : IsStarProjection Q :=
    isStarProjection_finset_sum Finset.univ qr (fun r _ ↦ hqrp r) (fun r _ s _ hrs ↦ hqro r s hrs)
  have hQ_sum : ∑ r : Fin k, v r * star (v r) = Q := by simp_rw [hv_mul]; exact rfl
  have hqr_le_c' : ∀ i : Fin N, StarProjection.ProjLe (q_part i) c' := fun i ↦ by
    rw [← hqsum]
    exact projLe_finset_sum (fun j _ ↦ hqp j) (fun j _ l _ hjl ↦ hqo j l hjl) (Finset.mem_univ i)
  have hQ_le_c' : StarProjection.ProjLe Q c' := by
    rw [StarProjection.projLe_iff]
    dsimp only [Q]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ (hqr_le_c' _).mul_eq
  have hvr_Q : ∀ r : Fin k, star (v r) * Q = star (v r) := fun r ↦ by
    have hle : StarProjection.ProjLe (qr r) Q :=
      projLe_finset_sum (fun i _ ↦ hqrp i) (fun i _ j _ hij ↦ hqro i j hij) (Finset.mem_univ r)
    calc star (v r) * Q = star (v r) * (qr r * Q) := by rw [← mul_assoc, ← hvr_qr r]
      _ = star (v r) := by rw [hle.mul_eq, ← hvr_qr r]
  have hc'q : c' * q = q := (hqr_le_c' 0).mul_eq_right hqp0 hc'.isStarProjection
  have hqc' : q * c' = q := (hqr_le_c' 0).mul_eq
  let τ' := centralSliceMap hc' hc'_pos
  have hq0_τ : (τ q).re = (N : ℝ)⁻¹ * (τ c').re := by
    have hsum_τ : ∑ i : Fin N, (τ (q_part i)).re = (τ c').re := by
      rw [← Complex.re_sum, ← map_sum, hqsum]
    have heq_τ : ∀ i : Fin N, (τ (q_part i)).re = (τ q).re := fun i ↦
      congrArg Complex.re (trace_eq_of_murrayVonNeumannEquiv hτ (hqeq i 0))
    simp_rw [heq_τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_τ
    calc (τ q).re = (N : ℝ)⁻¹ * ((N : ℝ) * (τ q).re) := by field_simp [hN_posR.ne']
      _ = (N : ℝ)⁻¹ * (τ c').re := by rw [hsum_τ]
  have hQ_τ : (τ Q).re = (k : ℝ) * (τ q).re := by
    dsimp only [Q]
    rw [map_sum, Complex.re_sum]
    have heq_τ : ∀ r : Fin k, (τ (qr r)).re = (τ q).re := fun r ↦
      congrArg Complex.re (trace_eq_of_murrayVonNeumannEquiv hτ (hqreq r).symm)
    simp_rw [heq_τ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let X : M := ∑ r : Fin k, (c' * a_new r) * star (v r)
  have hXQ : X * Q = X := by
    dsimp only [X]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_assoc, hvr_Q r]
  have hc'X : c' * X = X := by
    dsimp only [X]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by
      rw [← mul_assoc, ← mul_assoc, hc'.isStarProjection.isIdempotentElem.eq]
  obtain ⟨V, hV_star_V, hVQ, hVp, hVp_le_c', hEVp, hVX_le⟩ :=
    PaperLib.VonNeumannAlgebra.exists_polar_isometry_on_proj_tracial
      hτ hfaith hτ_ul hc' hQp hQ_le_c' hXQ hc'X
  let p : M := V * star V
  have hc'p : c' * p = p := hVp_le_c'.mul_eq_right hVp hc'.isStarProjection
  have hc'V : c' * V = V := by
    calc c' * V = c' * ((V * star V) * V) := by rw [mul_assoc, hV_star_V, hVQ]
      _ = (c' * p) * V := by dsimp only [p]; simp only [mul_assoc]
      _ = p * V := by rw [hc'p]
      _ = V := by dsimp only [p]; rw [mul_assoc, hV_star_V, hVQ]
  have hp_τ : (τ p).re = (τ Q).re := by
    have htp := congrArg Complex.re (trace_centerTrace hτ hfaith hτ_ul p)
    have htQ := congrArg Complex.re (trace_centerTrace hτ hfaith hτ_ul Q)
    rw [← htp, ← htQ, hEVp]
  have hp_pos : 0 < (τ p).re := by rw [hp_τ, hQ_τ]; exact mul_pos hk_posR hq0_pos
  have hc'_le1 : (τ c').re ≤ 1 := by
    have hle1 : StarProjection.ProjLe c' (1 : M) := by rw [StarProjection.projLe_iff, mul_one]
    have hre :=
      positiveLinearMap_re_le_of_projLe τ hc'.isStarProjection isStarProjection_one_mem hle1
    rwa [hτ.map_one, Complex.one_re] at hre
  have hp_le_τmax : (τ p).re ≤ τ_max := by
    have hq_le_max : (τ q).re ≤ τ_max / (k : ℝ) := by
      calc (τ q).re = (N : ℝ)⁻¹ * (τ c').re := hq0_τ
        _ ≤ (N : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hc'_le1 (inv_nonneg.mpr hN_posR.le)
        _ = (N : ℝ)⁻¹ := mul_one _
        _ ≤ τ_max_pave := hN_inv_le
        _ ≤ τ_max / (k : ℝ) := min_le_left _ _
    calc (τ p).re = (k : ℝ) * (τ q).re := by rw [hp_τ, hQ_τ]
      _ ≤ (k : ℝ) * (τ_max / (k : ℝ)) := mul_le_mul_of_nonneg_left hq_le_max hk_posR.le
      _ = τ_max := mul_div_cancel₀ _ hk_posR.ne'
  have hpave' : ∑ i : Fin d_f, ‖τ'.toGNS (q * F i * q - τ' (F i) • q)‖ ^ 2 <
      ε_p * (τ' q).re := by
    have hterm : ∀ i : Fin d_f, ‖τ'.toGNS (q * F i * q - τ' (F i) • q)‖ ^ 2 =
        (τ c').re⁻¹ * ‖τ.toGNS (q * F i * q - (τ (c' * F i) / τ c') • q)‖ ^ 2 :=
      fun i ↦ centralSliceMap_toGNS_pave_sq_eq hc' hc'_pos hc'q (F i)
    simp_rw [hterm, ← Finset.mul_sum]
    have hq_re' : (τ' q).re = (τ c').re⁻¹ * (τ q).re := by
      change ((((τ c').re⁻¹ : ℝ) : ℂ) * τ (c' * q)).re = _
      rw [hc'q, Complex.re_ofReal_mul]
    rw [hq_re']
    calc (τ c').re⁻¹ * ∑ i : Fin d_f,
          ‖τ.toGNS (q * F i * q - (τ (c' * F i) / τ c') • q)‖ ^ 2
        < (τ c').re⁻¹ * (ε_p * (τ q).re) :=
          mul_lt_mul_of_pos_left hpave (inv_pos.mpr hc'_pos)
      _ = ε_p * ((τ c').re⁻¹ * (τ q).re) := by ring
  obtain ⟨hpave_aa, hpave_H, hpave_y⟩ :=
    sum_triple_split (fun x : ι ↦ ‖τ'.toGNS (q * F_ι x * q - τ' (F_ι x) • q)‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hpave'
  exact slice_quantized_from_paving hτ hk_pos hc hc_pos hu hMh_pos hh_le ha_new_on hC_lam
    hmu_le hη hθ_pos hθ_le1 hε_p_pos hε_theta hε_y hε_H hθ_delta hθ_eta hosc_aa hosc_H
    hosc_y hosc_rho hc' hc'_pos hc'_le hqp0 hq0_pos hc'q hqc' hQp hQ_le_c' hQ_τ hv_star hv_right
    hv_orth hvr_Q hQ_sum hV_star_V hVQ hVp hc'p hc'V hVX_le hp_τ hp_pos hp_le_τmax
    hpave_aa hpave_H hpave_y

end QuantizeSlice

end VonNeumannAlgebra
