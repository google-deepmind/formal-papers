/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.QuantizeSlice

import PaperLib.Analysis.OperatorAlgebraClassification.PopaBlock

/-!
# Popa Single-Projection Quantization for Diffuse Finite Tracial von Neumann Algebras

This module proves the non-factor diffuse finite tracial version of Popa's single-projection
quantization lemma (`VonNeumannAlgebra.exists_quantized_matrix_subalgebra_tracial`), combining
the slice quantization setup in `QuantizeSlice` with upper central spectral cutting,
hypertrace Følner orthonormalization, multi-element central bisection, central-partition
pigeonhole selection, and tracial band-slicing.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace NNReal

namespace VonNeumannAlgebra

section TracialQuantization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma lam_entry_norm_le_one {m k' : ℕ} (lam : Fin m → Fin k' → Fin k' → ℂ)
    (hL_contr : ∀ (j : Fin m) (ξ : Fin k' → ℂ),
      ∑ r' : Fin k', ‖∑ s' : Fin k', lam j r' s' * ξ s'‖ ^ 2 ≤ ∑ r' : Fin k', ‖ξ r'‖ ^ 2)
    (j : Fin m) (r s : Fin k') : ‖lam j r s‖ ≤ 1 := by
  let ξ : Fin k' → ℂ := fun s' ↦ if s' = s then 1 else 0
  have h1 := hL_contr j ξ
  have hsingle : ‖∑ s' : Fin k', lam j r s' * ξ s'‖ ^ 2 ≤
      ∑ r' : Fin k', ‖∑ s' : Fin k', lam j r' s' * ξ s'‖ ^ 2 :=
    Finset.single_le_sum (f := fun r' ↦ ‖∑ s' : Fin k', lam j r' s' * ξ s'‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ r)
  have hlhs : ∑ s' : Fin k', lam j r s' * ξ s' = lam j r s := by
    simp [ξ]
  have hrhs : ∑ r' : Fin k', ‖ξ r'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single s]
    · simp [ξ]
    · intro x _ hx; simp [ξ, hx]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  rw [hlhs] at hsingle
  rw [hrhs] at h1
  have hsq : ‖lam j r s‖ ^ 2 ≤ 1 := hsingle.trans h1
  nlinarith [norm_nonneg (lam j r s)]

private lemma one_sub_re_le_norm_sub_one (z : ℂ) : 1 - z.re ≤ ‖z - 1‖ := by
  calc 1 - z.re = (1 - z).re := (Complex.sub_re 1 z).symm
    _ ≤ ‖1 - z‖ := Complex.re_le_norm _
    _ = ‖z - 1‖ := norm_sub_rev _ _

private lemma oscillation_bilin_sum_le
    {N₀ : Type*} [Ring N₀] [Algebra ℂ N₀]
    {k' : ℕ} {φ ψ : N₀ →ₗ[ℂ] ℂ} {u v : Fin k' → ℂ} {Cu Cv δ : ℝ}
    (hCu : 0 ≤ Cu) (hCv : 0 ≤ Cv) (_hδ : 0 ≤ δ)
    (hu : ∀ r, ‖u r‖ ≤ Cu) (hv : ∀ s, ‖v s‖ ≤ Cv)
    {X : Fin k' → Fin k' → N₀} (hX : ∀ r s, ‖φ (X r s) - ψ (X r s)‖ ≤ δ) :
    ‖φ (∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • X r s) -
      ψ (∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • X r s)‖ ≤
      (k' : ℝ) ^ 2 * (Cu * Cv) * δ := by
  have hdiff : φ (∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • X r s) -
      ψ (∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • X r s) =
      ∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • (φ (X r s) - ψ (X r s)) := by
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, map_smul, smul_sub]
  rw [hdiff]
  calc ‖∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • (φ (X r s) - ψ (X r s))‖
      ≤ ∑ r : Fin k', ∑ s : Fin k',
          ‖(starRingEnd ℂ (u r) * v s) • (φ (X r s) - ψ (X r s))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _r : Fin k', ∑ _s : Fin k', (Cu * Cv) * δ := by
        refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun s _ ↦ ?_
        rw [norm_smul, norm_mul, RCLike.norm_conj]
        exact mul_le_mul (mul_le_mul (hu r) (hv s) (norm_nonneg _) hCu) (hX r s)
          (norm_nonneg _) (mul_nonneg hCu hCv)
    _ = (k' : ℝ) ^ 2 * (Cu * Cv) * δ := by
        simp [Finset.sum_const, nsmul_eq_mul, sq]; ring

private lemma trace_central_cut_remainder_le
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} (τ₀ : N₀ →ₚ[ℂ] ℂ)
    {R k' : ℕ} {c : Fin R → N₀} (hc : ∀ i, StarProjection.IsCentralStarProjection (c i))
    (hc_orth : ∀ i₁ i₂, i₁ ≠ i₂ → c i₁ * c i₂ = 0)
    {a₀ : Fin k' → N₀} {α_rem η_bis : ℝ}
    (_hα_pos : 0 ≤ α_rem) (_hη_bis_pos : 0 ≤ η_bis)
    (hrem_lt : (τ₀ (1 - ∑ i : Fin R, c i)).re ≤ η_bis)
    (hsum_le : (∑ r : Fin k', ‖star (a₀ r) * a₀ r‖) * η_bis ≤
      α_rem * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re) :
    (1 - α_rem) * (∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re) ≤
      ∑ i : Fin R, ∑ r : Fin k', (τ₀ (c i * (star (a₀ r) * a₀ r))).re := by
  let c_sum : N₀ := ∑ i : Fin R, c i
  have hcsum_p : IsStarProjection c_sum :=
    isStarProjection_finset_sum Finset.univ c (fun i _ ↦ (hc i).isStarProjection)
      (fun i₁ _ i₂ _ hne ↦ hc_orth i₁ i₂ hne)
  have hcsum_c : IsCentral c_sum := isCentral_finset_sum Finset.univ c
    fun i _ ↦ (isCentralStarProjection_iff.mp (hc i)).2
  have hrem_p : IsStarProjection (1 - c_sum) := hcsum_p.one_sub
  have hrem_c : IsCentral (1 - c_sum) := isCentral_sub (isCentral_one N₀) hcsum_c
  have hrem_bnd : ∀ r : Fin k',
      (τ₀ ((1 - c_sum) * (star (a₀ r) * a₀ r))).re ≤ ‖star (a₀ r) * a₀ r‖ * η_bis := fun r ↦ by
    let z : N₀ := star (a₀ r) * a₀ r
    have hz_sa : IsSelfAdjoint z := (star_mul_self_nonneg (a₀ r)).isSelfAdjoint
    have hz_le : z ≤ ((‖z‖ : ℝ) : ℂ) • (1 : N₀) := le_norm_smul_one_of_isSelfAdjoint hz_sa
    have hdiff_nn : 0 ≤ star (1 - c_sum) * (((‖z‖ : ℝ) : ℂ) • (1 : N₀) - z) * (1 - c_sum) :=
      star_left_conjugate_nonneg (sub_nonneg.mpr hz_le) (1 - c_sum)
    have heq1 : star (1 - c_sum) * (((‖z‖ : ℝ) : ℂ) • (1 : N₀) - z) * (1 - c_sum) =
        ((‖z‖ : ℝ) : ℂ) • (1 - c_sum) - (1 - c_sum) * z := by
      rw [hrem_p.isSelfAdjoint.star_eq]
      calc (1 - c_sum) * (((‖z‖ : ℝ) : ℂ) • (1 : N₀) - z) * (1 - c_sum)
          = (1 - c_sum) * ((((‖z‖ : ℝ) : ℂ) • (1 : N₀) - z) * (1 - c_sum)) := mul_assoc _ _ _
        _ = (1 - c_sum) * (((‖z‖ : ℝ) : ℂ) • (1 - c_sum) - z * (1 - c_sum)) :=
            congrArg ((1 - c_sum) * ·) (by rw [sub_mul, smul_mul_assoc, one_mul])
        _ = (1 - c_sum) * (((‖z‖ : ℝ) : ℂ) • (1 - c_sum)) - (1 - c_sum) * (z * (1 - c_sum)) :=
            mul_sub _ _ _
        _ = ((‖z‖ : ℝ) : ℂ) • ((1 - c_sum) * (1 - c_sum)) - (1 - c_sum) * ((1 - c_sum) * z) := by
            rw [mul_smul_comm, hrem_c z]
        _ = ((‖z‖ : ℝ) : ℂ) • (1 - c_sum) - (1 - c_sum) * z := by
            rw [← mul_assoc (1 - c_sum) (1 - c_sum), hrem_p.isIdempotentElem.eq]
    rw [heq1, sub_nonneg] at hdiff_nn
    have hτ_le := (Complex.le_def.mp (OrderHomClass.mono τ₀ hdiff_nn)).1
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul] at hτ_le
    exact hτ_le.trans (mul_le_mul_of_nonneg_left hrem_lt (norm_nonneg z))
  have hsplit : ∑ i : Fin R, ∑ r : Fin k', (τ₀ (c i * (star (a₀ r) * a₀ r))).re +
      ∑ r : Fin k', (τ₀ ((1 - c_sum) * (star (a₀ r) * a₀ r))).re =
      ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Complex.re_sum, ← map_sum, ← Finset.sum_mul]
    change (τ₀ (c_sum * (star (a₀ r) * a₀ r))).re +
      (τ₀ ((1 - c_sum) * (star (a₀ r) * a₀ r))).re = (τ₀ (star (a₀ r) * a₀ r)).re
    rw [← Complex.add_re, ← map_add, ← add_mul, add_sub_cancel, one_mul]
  have hrem_tot : ∑ r : Fin k', (τ₀ ((1 - c_sum) * (star (a₀ r) * a₀ r))).re ≤
      α_rem * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    calc ∑ r : Fin k', (τ₀ ((1 - c_sum) * (star (a₀ r) * a₀ r))).re
        ≤ ∑ r : Fin k', ‖star (a₀ r) * a₀ r‖ * η_bis :=
          Finset.sum_le_sum fun r _ ↦ hrem_bnd r
      _ = (∑ r : Fin k', ‖star (a₀ r) * a₀ r‖) * η_bis := (Finset.sum_mul _ _ _).symm
      _ ≤ α_rem * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := hsum_le
  linarith

private lemma oscillation_aa_bound
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} {k k' : ℕ} {φ ψ : N₀ →ₚ[ℂ] ℂ}
    {a₀ : Fin k' → N₀} {a_new : Fin k → N₀} {ca_coeff : Fin k → Fin k' → ℂ}
    {K_a K_den δ_bis δ_osc_max : ℝ}
    (hKa : 0 ≤ K_a) (hδb : 0 ≤ δ_bis) (hKden_pos : 0 < K_den)
    (hKa_le_Kden : (k' : ℝ) ^ 2 * (K_a * K_a) ≤ K_den)
    (hδ_le : δ_bis ≤ δ_osc_max / K_den)
    (hca_le : ∀ α r, ‖ca_coeff α r‖ ≤ K_a)
    (ha_new_expand : ∀ α, a_new α = ∑ r : Fin k', ca_coeff α r • a₀ r)
    (hosc : ∀ r s, ‖φ (star (a₀ r) * a₀ s) - ψ (star (a₀ r) * a₀ s)‖ ≤ δ_bis)
    (α β : Fin k) :
    ‖φ (star (a_new α) * a_new β) - ψ (star (a_new α) * a_new β)‖ ≤ δ_osc_max := by
  have hmul_eq : star (a_new α) * a_new β = ∑ r : Fin k', ∑ s : Fin k',
      (starRingEnd ℂ (ca_coeff α r) * ca_coeff β s) • (star (a₀ r) * a₀ s) := by
    rw [ha_new_expand α, ha_new_expand β, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [star_smul, Complex.star_def, smul_mul_smul_comm]
  rw [hmul_eq]
  calc ‖φ.toLinearMap _ - ψ.toLinearMap _‖
      ≤ (k' : ℝ) ^ 2 * (K_a * K_a) * δ_bis :=
        oscillation_bilin_sum_le hKa hKa hδb (hca_le α) (hca_le β) hosc
    _ ≤ K_den * δ_bis := mul_le_mul_of_nonneg_right hKa_le_Kden hδb
    _ ≤ K_den * (δ_osc_max / K_den) := mul_le_mul_of_nonneg_left hδ_le hKden_pos.le
    _ = δ_osc_max := mul_div_cancel₀ _ hKden_pos.ne'

private lemma oscillation_H_bound
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} {k k' : ℕ} {φ ψ : N₀ →ₚ[ℂ] ℂ}
    {a₀ : Fin k' → N₀} {a_new : Fin k → N₀} {ca_coeff : Fin k → Fin k' → ℂ} {h₀ : N₀}
    {K_a K_den δ_bis δ M_H' τh_re : ℝ}
    (hk_posR : 0 < (k : ℝ)) (hKa : 0 ≤ K_a) (hδb : 0 ≤ δ_bis) (hKden_pos : 0 < K_den)
    (hKa_le_Kden : (k' : ℝ) ^ 2 * (K_a * K_a) ≤ K_den)
    (hδ_le : δ_bis ≤ (δ / 12) / K_den)
    (hca_le : ∀ α r, ‖ca_coeff α r‖ ≤ K_a)
    (ha_new_expand : ∀ α, a_new α = ∑ r : Fin k', ca_coeff α r • a₀ r)
    (hosc : ∀ r s, ‖φ (star (a₀ r) * h₀ * a₀ s) - ψ (star (a₀ r) * h₀ * a₀ s)‖ ≤ δ_bis)
    (ha_new_H : ∑ α : Fin k, (ψ (star (a_new α) * h₀ * a_new α)).re ≤ M_H' * (k : ℝ))
    (hle_m : M_H' + δ / 12 ≤ τh_re + 2 * δ / 3) :
    ∑ α : Fin k, (φ (star (a_new α) * h₀ * a_new α)).re ≤ (τh_re + 2 * δ / 3) * (k : ℝ) := by
  have hdiff_α : ∀ α : Fin k,
      (φ (star (a_new α) * h₀ * a_new α)).re -
        (ψ (star (a_new α) * h₀ * a_new α)).re ≤ δ / 12 := fun α ↦ by
    have hmul_eq : star (a_new α) * h₀ * a_new α = ∑ r : Fin k', ∑ s : Fin k',
        (starRingEnd ℂ (ca_coeff α r) * ca_coeff α s) • (star (a₀ r) * h₀ * a₀ s) := by
      rw [ha_new_expand α, star_sum, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by
        rw [star_smul, Complex.star_def, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          smul_smul, mul_assoc, mul_comm (ca_coeff α s)]
    calc (φ (star (a_new α) * h₀ * a_new α)).re - (ψ (star (a_new α) * h₀ * a_new α)).re
        ≤ ‖φ.toLinearMap (star (a_new α) * h₀ * a_new α) -
            ψ.toLinearMap (star (a_new α) * h₀ * a_new α)‖ := by
          rw [← Complex.sub_re]; exact Complex.re_le_norm _
      _ ≤ (k' : ℝ) ^ 2 * (K_a * K_a) * δ_bis := by
          rw [hmul_eq]
          exact oscillation_bilin_sum_le hKa hKa hδb (hca_le α) (hca_le α) hosc
      _ ≤ K_den * δ_bis := mul_le_mul_of_nonneg_right hKa_le_Kden hδb
      _ ≤ K_den * ((δ / 12) / K_den) := mul_le_mul_of_nonneg_left hδ_le hKden_pos.le
      _ = δ / 12 := mul_div_cancel₀ _ hKden_pos.ne'
  calc ∑ α : Fin k, (φ (star (a_new α) * h₀ * a_new α)).re
      ≤ ∑ α : Fin k, ((ψ (star (a_new α) * h₀ * a_new α)).re + δ / 12) :=
        Finset.sum_le_sum fun α _ ↦ by linarith [hdiff_α α]
    _ = ∑ α : Fin k, (ψ (star (a_new α) * h₀ * a_new α)).re + (k : ℝ) * (δ / 12) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ M_H' * (k : ℝ) + (k : ℝ) * (δ / 12) := add_le_add ha_new_H le_rfl
    _ = (M_H' + δ / 12) * (k : ℝ) := by ring
    _ ≤ (τh_re + 2 * δ / 3) * (k : ℝ) := mul_le_mul_of_nonneg_right hle_m hk_posR.le

private lemma oscillation_y_bound
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} {m k k' : ℕ} {φ ψ : N₀ →ₚ[ℂ] ℂ}
    {a₀ : Fin k' → N₀} {y₀ : Fin m → Fin k' → N₀} {y_new : Fin m → Fin k → N₀}
    {ca_coeff : Fin k → Fin k' → ℂ} {cb_coeff : Fin m → Fin k → Fin k' → ℂ}
    {K_a K_b K_den δ_bis η η_bY η_bL : ℝ}
    (hk_posR : 0 < (k : ℝ)) (hKa : 0 ≤ K_a) (hKb : 0 ≤ K_b) (hδb : 0 ≤ δ_bis)
    (hKden_pos : 0 < K_den) (hKab_le_Kden : (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 ≤ K_den)
    (hδ_le : δ_bis ≤ (η / (32 * ((m : ℝ) + 1))) / K_den)
    (hca_le : ∀ α r, ‖ca_coeff α r‖ ≤ K_a) (hcb_le : ∀ j α s, ‖cb_coeff j α s‖ ≤ K_b)
    (hy_expand : ∀ j α, y_new j α =
      (∑ r : Fin k', ca_coeff α r • y₀ j r) + ∑ s : Fin k', cb_coeff j α s • a₀ s)
    (hosc_aa : ∀ r s, ‖φ (star (a₀ r) * a₀ s) - ψ (star (a₀ r) * a₀ s)‖ ≤ δ_bis)
    (hosc_yy : ∀ j r s, ‖φ (star (y₀ j r) * y₀ j s) - ψ (star (y₀ j r) * y₀ j s)‖ ≤ δ_bis)
    (hosc_ya : ∀ j r s, ‖φ (star (y₀ j r) * a₀ s) - ψ (star (y₀ j r) * a₀ s)‖ ≤ δ_bis)
    (hosc_ay : ∀ j r s, ‖φ (star (a₀ r) * y₀ j s) - ψ (star (a₀ r) * y₀ j s)‖ ≤ δ_bis)
    (hy_new_sum : ∑ j : Fin m, ∑ α : Fin k, (ψ (star (y_new j α) * y_new j α)).re ≤
      2 * (η_bY + η_bL) * (k : ℝ))
    (hηb_sum : 2 * (η_bY + η_bL) ≤ 3 * η / 16 - η / 32)
    (hη_nn : 0 ≤ η) :
    ∑ j : Fin m, ∑ α : Fin k, (φ (star (y_new j α) * y_new j α)).re ≤
      (3 * η / 16) * (k : ℝ) := by
  have hmul_sum (u v : Fin k' → ℂ) (p q : Fin k' → N₀) :
      star (∑ r : Fin k', u r • p r) * (∑ s : Fin k', v s • q s) =
        ∑ r : Fin k', ∑ s : Fin k', (starRingEnd ℂ (u r) * v s) • (star (p r) * q s) := by
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [star_smul, Complex.star_def, smul_mul_smul_comm]
  have hdiff_jα : ∀ j α, (φ (star (y_new j α) * y_new j α)).re -
      (ψ (star (y_new j α) * y_new j α)).re ≤ η / (32 * ((m : ℝ) + 1)) := fun j α ↦ by
    let Y₁ : N₀ := ∑ r : Fin k', ca_coeff α r • y₀ j r
    let Y₂ : N₀ := ∑ s : Fin k', cb_coeff j α s • a₀ s
    have hdiff_op : φ (star (y_new j α) * y_new j α) - ψ (star (y_new j α) * y_new j α) =
        (φ (star Y₁ * Y₁) - ψ (star Y₁ * Y₁)) + (φ (star Y₁ * Y₂) - ψ (star Y₁ * Y₂)) +
        (φ (star Y₂ * Y₁) - ψ (star Y₂ * Y₁)) + (φ (star Y₂ * Y₂) - ψ (star Y₂ * Y₂)) := by
      rw [hy_expand j α, star_add, add_mul, mul_add, mul_add]
      simp only [map_add]; ring
    have hb1 : ‖φ (star Y₁ * Y₁) - ψ (star Y₁ * Y₁)‖ ≤ (k' : ℝ) ^ 2 * (K_a * K_a) * δ_bis := by
      dsimp only [Y₁]; rw [hmul_sum]
      exact oscillation_bilin_sum_le hKa hKa hδb (hca_le α) (hca_le α) (hosc_yy j)
    have hb2 : ‖φ (star Y₁ * Y₂) - ψ (star Y₁ * Y₂)‖ ≤ (k' : ℝ) ^ 2 * (K_a * K_b) * δ_bis := by
      dsimp only [Y₁, Y₂]; rw [hmul_sum]
      exact oscillation_bilin_sum_le hKa hKb hδb (hca_le α) (hcb_le j α) (hosc_ya j)
    have hb3 : ‖φ (star Y₂ * Y₁) - ψ (star Y₂ * Y₁)‖ ≤ (k' : ℝ) ^ 2 * (K_b * K_a) * δ_bis := by
      dsimp only [Y₁, Y₂]; rw [hmul_sum]
      exact oscillation_bilin_sum_le hKb hKa hδb (hcb_le j α) (hca_le α) (hosc_ay j)
    have hb4 : ‖φ (star Y₂ * Y₂) - ψ (star Y₂ * Y₂)‖ ≤ (k' : ℝ) ^ 2 * (K_b * K_b) * δ_bis := by
      dsimp only [Y₂]; rw [hmul_sum]
      exact oscillation_bilin_sum_le hKb hKb hδb (hcb_le j α) (hcb_le j α) hosc_aa
    calc (φ (star (y_new j α) * y_new j α)).re - (ψ (star (y_new j α) * y_new j α)).re
        ≤ ‖φ (star (y_new j α) * y_new j α) - ψ (star (y_new j α) * y_new j α)‖ := by
          rw [← Complex.sub_re]; exact Complex.re_le_norm _
      _ ≤ ‖φ (star Y₁ * Y₁) - ψ (star Y₁ * Y₁)‖ + ‖φ (star Y₁ * Y₂) - ψ (star Y₁ * Y₂)‖ +
            ‖φ (star Y₂ * Y₁) - ψ (star Y₂ * Y₁)‖ + ‖φ (star Y₂ * Y₂) - ψ (star Y₂ * Y₂)‖ := by
          rw [hdiff_op]
          exact (norm_add_le _ _).trans
            (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      _ ≤ (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 * δ_bis := by linarith
      _ ≤ K_den * δ_bis := mul_le_mul_of_nonneg_right hKab_le_Kden hδb
      _ ≤ K_den * ((η / (32 * ((m : ℝ) + 1))) / K_den) :=
          mul_le_mul_of_nonneg_left hδ_le hKden_pos.le
      _ = η / (32 * ((m : ℝ) + 1)) := mul_div_cancel₀ _ hKden_pos.ne'
  calc ∑ j : Fin m, ∑ α : Fin k, (φ (star (y_new j α) * y_new j α)).re
      ≤ ∑ j : Fin m, ∑ α : Fin k,
          ((ψ (star (y_new j α) * y_new j α)).re + η / (32 * ((m : ℝ) + 1))) :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun α _ ↦ by linarith [hdiff_jα j α]
    _ = ∑ j : Fin m, ∑ α : Fin k, (ψ (star (y_new j α) * y_new j α)).re +
          (m : ℝ) * (k : ℝ) * (η / (32 * ((m : ℝ) + 1))) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]; ring
    _ ≤ 2 * (η_bY + η_bL) * (k : ℝ) + ((m : ℝ) + 1) * (k : ℝ) * (η / (32 * ((m : ℝ) + 1))) := by
        have h1 : (m : ℝ) * (k : ℝ) * (η / (32 * ((m : ℝ) + 1))) ≤
            ((m : ℝ) + 1) * (k : ℝ) * (η / (32 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hk_posR.le)
            (div_nonneg hη_nn (by positivity))
        exact add_le_add hy_new_sum h1
    _ ≤ (3 * η / 16 - η / 32) * (k : ℝ) + (η / 32) * (k : ℝ) := by
        have h1 : ((m : ℝ) + 1) * (k : ℝ) * (η / (32 * ((m : ℝ) + 1))) = (η / 32) * (k : ℝ) := by
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
        rw [h1]
        exact add_le_add (mul_le_mul_of_nonneg_right hηb_sum hk_posR.le) le_rfl
    _ = (3 * η / 16) * (k : ℝ) := by ring

private structure QuantizedBisectionData
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    (N₀ : VonNeumannAlgebra K₀) (τ₀ : N₀ →ₚ[ℂ] ℂ)
    {m : ℕ} (u₀ : Fin m → N₀) (h₀ : N₀)
    (M_H η_Y ε_spec η_tail gap_1 tau_h_re δ η : ℝ) where
  k' : ℕ
  a₀ : Fin k' → N₀
  lam : Fin m → Fin k' → Fin k' → ℂ
  y₀ : Fin m → Fin k' → N₀
  c₀ : N₀
  hc₀ : StarProjection.IsCentralStarProjection c₀
  hc₀_pos : 0 < (τ₀ c₀).re
  M_h : ℝ
  C_lam : ℝ
  θ : ℝ
  t₀ : ℝ
  L_dT : ℝ
  K_a : ℝ
  K_b : ℝ
  K_den : ℝ
  δ_osc_max : ℝ
  δ_bis : ℝ
  hk'_pos : 0 < k'
  hL_contr : ∀ (j : Fin m) (v : Fin k' → ℂ),
    ∑ r : Fin k', ‖∑ s : Fin k', lam j r s * v s‖ ^ 2 ≤ ∑ r : Fin k', ‖v r‖ ^ 2
  hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1
  hy₀_eq : ∀ j s, y₀ j s = u₀ j * a₀ s - ∑ r : Fin k', lam j r s • a₀ r
  hMh_pos : 0 < M_h
  hh₀_norm : ‖h₀‖ ≤ M_h
  hC_lam_eq : C_lam = Real.sqrt (1 + ε_spec)
  hθ_pos : 0 < θ
  hθ_le1 : θ ≤ 1
  hθ_delta : 3 * M_h * θ ≤ δ / 6
  hθ_eta_le : θ ≤ Real.sqrt (η / (16 * ((m : ℝ) + 1))) / (1 + C_lam * (k' : ℝ) ^ 2)
  ht₀_eq : t₀ = η_tail / ((k' : ℝ) * (1 + ε_spec))
  hLdT_eq : L_dT = t₀ * ((gap_1 / 4) * (k' : ℝ))
  hKa_eq : K_a = (Real.sqrt L_dT)⁻¹
  hKb_eq : K_b = (k' : ℝ) * K_a * (1 + C_lam)
  hKden_pos : 0 < K_den
  hKden_ge1 : (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 ≤ K_den
  hKden_ge2 : (k' : ℝ) ^ 2 * (K_a * K_a) ≤ K_den
  hδ_osc_max_eq : δ_osc_max = θ / (2 * (k' : ℝ) + 1)
  hδ_bis_pos : 0 < δ_bis
  hδ_bis_1 : δ_bis ≤ δ_osc_max / K_den
  hδ_bis_2 : δ_bis ≤ (δ / 12) / K_den
  hδ_bis_3 : δ_bis ≤ (η / (32 * ((m : ℝ) + 1))) / K_den
  hTc_pos : 0 < ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re
  hTc_floor : (gap_1 / 4) * (k' : ℝ) ≤
    ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re
  hHc_c : ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ r)).re ≤
    M_H * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re
  hYc_c : ∑ j : Fin m, ∑ s : Fin k',
    (centralSliceMap hc₀ hc₀_pos (star (y₀ j s) * y₀ j s)).re ≤
    η_Y * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re
  hosc_aa₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
    ‖centralSliceMap hc' hc'_pos (star (a₀ r) * a₀ s) -
      centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ s)‖ ≤ δ_bis
  hosc_H₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
    ‖centralSliceMap hc' hc'_pos (star (a₀ r) * h₀ * a₀ s) -
      centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ s)‖ ≤ δ_bis
  hosc_yy₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
    ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * y₀ j s) -
      centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * y₀ j s)‖ ≤ δ_bis
  hosc_ya₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
    ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * a₀ s) -
      centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * a₀ s)‖ ≤ δ_bis
  hosc_ay₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
    (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
    ‖centralSliceMap hc' hc'_pos (star (a₀ r) * y₀ j s) -
      centralSliceMap hc₀ hc₀_pos (star (a₀ r) * y₀ j s)‖ ≤ δ_bis

private lemma exists_central_cut_folner
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} {τ₀ : N₀ →ₚ[ℂ] ℂ}
    (hτ₀_tr : τ₀.IsTracialState) (hfaith₀ : τ₀.IsFaithful) (hτ₀_ul : IsUltraweakNormLimit τ₀)
    {m k' : ℕ} (hk'_pos : 0 < k') (a₀ : Fin k' → N₀) (y₀ : Fin m → Fin k' → N₀)
    {h₀ : N₀} (hh₀ : 0 ≤ h₀)
    {M_H_w M_H η_Y_F η_Y α_rem gap_1 ρ_want δ_bis : ℝ}
    (hMHw_pos : 0 < M_H_w) (hMH_pos : 0 < M_H) (hηYF_pos : 0 < η_Y_F) (hηY_pos : 0 < η_Y)
    (hα_pos : 0 < α_rem) (hα_lt1 : α_rem < 1) (hgap_pos : 0 < gap_1)
    (hgap_sum : M_H_w / M_H + η_Y_F / η_Y + gap_1 ≤ 1)
    (hpig_lt1 : (1 - gap_1) / (1 - α_rem) + gap_1 / 3 < 1)
    (hT_rem_bnd : (3 / 4 : ℝ) ≤ (1 - α_rem) * (1 - ρ_want))
    (hT_tot_ge : (1 - ρ_want) * (k' : ℝ) ≤ ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re)
    (h78_le : (7 / 8 : ℝ) * (k' : ℝ) ≤ ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re)
    (hH_tot : ∑ r : Fin k', (τ₀ (star (a₀ r) * h₀ * a₀ r)).re ≤
      M_H_w * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re)
    (hY_tot : ∑ j : Fin m, ∑ s : Fin k', (τ₀ (star (y₀ j s) * y₀ j s)).re ≤
      η_Y_F * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re)
    (hδ_bis_pos : 0 < δ_bis) :
    ∃ (c₀ : N₀) (hc₀ : StarProjection.IsCentralStarProjection c₀) (hc₀_pos : 0 < (τ₀ c₀).re),
      (0 < ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re) ∧
      ((gap_1 / 4) * (k' : ℝ) ≤
        ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re) ∧
      (∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ r)).re ≤
        M_H * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re) ∧
      (∑ j : Fin m, ∑ s : Fin k',
        (centralSliceMap hc₀ hc₀_pos (star (y₀ j s) * y₀ j s)).re ≤
        η_Y * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re) ∧
      (∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c') (hc'_pos : 0 < (τ₀ c').re),
        StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
        ‖centralSliceMap hc' hc'_pos (star (a₀ r) * a₀ s) -
          centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ s)‖ ≤ δ_bis) ∧
      (∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c') (hc'_pos : 0 < (τ₀ c').re),
        StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
        ‖centralSliceMap hc' hc'_pos (star (a₀ r) * h₀ * a₀ s) -
          centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ s)‖ ≤ δ_bis) ∧
      (∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c') (hc'_pos : 0 < (τ₀ c').re),
        StarProjection.ProjLe c' c₀ → ∀ j r s,
        ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * y₀ j s) -
          centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * y₀ j s)‖ ≤ δ_bis) ∧
      (∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c') (hc'_pos : 0 < (τ₀ c').re),
        StarProjection.ProjLe c' c₀ → ∀ j r s,
        ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * a₀ s) -
          centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * a₀ s)‖ ≤ δ_bis) ∧
      (∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c') (hc'_pos : 0 < (τ₀ c').re),
        StarProjection.ProjLe c' c₀ → ∀ j r s,
        ‖centralSliceMap hc' hc'_pos (star (a₀ r) * y₀ j s) -
          centralSliceMap hc₀ hc₀_pos (star (a₀ r) * y₀ j s)‖ ≤ δ_bis) := by
  have hk'_posR : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
  let C_aa : ℝ := ∑ r : Fin k', ‖star (a₀ r) * a₀ r‖ + 1
  have hCaa_pos : 0 < C_aa := by positivity
  let η_bis : ℝ := (α_rem * ((3 / 4 : ℝ) * (k' : ℝ))) / C_aa
  have hη_bis_pos : 0 < η_bis := by positivity
  let ι_bis :=
    (Fin k' × Fin k') ⊕ (Fin k' × Fin k') ⊕
    (Fin m × Fin k' × Fin k') ⊕ (Fin m × Fin k' × Fin k') ⊕ (Fin m × Fin k' × Fin k')
  let K_bis : ℕ := Fintype.card ι_bis
  let eq_bis : Fin K_bis ≃ ι_bis := (Fintype.equivFin ι_bis).symm
  let F_bis_ι : ι_bis → N₀ :=
    Sum.elim (fun p ↦ star (a₀ p.1) * a₀ p.2)
      (Sum.elim (fun p ↦ star (a₀ p.1) * h₀ * a₀ p.2)
        (Sum.elim (fun p ↦ star (y₀ p.1 p.2.1) * y₀ p.1 p.2.2)
          (Sum.elim (fun p ↦ star (y₀ p.1 p.2.1) * a₀ p.2.2)
            (fun p ↦ star (a₀ p.2.1) * y₀ p.1 p.2.2))))
  let F_bis : Fin K_bis → N₀ := fun idx ↦ F_bis_ι (eq_bis idx)
  obtain ⟨R, c, hc, _hc0, hc_orth, hc_pos, hrem_lt, hosc_bis⟩ :=
    exists_central_partition_osc_le_general hτ₀_tr hfaith₀ hτ₀_ul F_bis hη_bis_pos hδ_bis_pos
  have hsum_c_le : ∑ i : Fin R, (τ₀ (c i)).re ≤ 1 := by
    let c_sum : N₀ := ∑ i : Fin R, c i
    have hcsum_p : IsStarProjection c_sum :=
      isStarProjection_finset_sum Finset.univ c (fun i _ ↦ (hc i).isStarProjection)
        (fun i₁ _ i₂ _ hne ↦ hc_orth i₁ i₂ hne)
    have hle1 : StarProjection.ProjLe c_sum (1 : N₀) := by rw [StarProjection.projLe_iff, mul_one]
    have hre := positiveLinearMap_re_le_of_projLe τ₀ hcsum_p isStarProjection_one_mem hle1
    rwa [hτ₀_tr.map_one, Complex.one_re, map_sum, Complex.re_sum] at hre
  have hc_le1 : ∀ i : Fin R, (τ₀ (c i)).re ≤ 1 := fun i ↦ by
    have hle1 : StarProjection.ProjLe (c i) (1 : N₀) := by rw [StarProjection.projLe_iff, mul_one]
    have hre := positiveLinearMap_re_le_of_projLe τ₀ (hc i).isStarProjection
      isStarProjection_one_mem hle1
    rwa [hτ₀_tr.map_one, Complex.one_re] at hre
  have hT_rem_le : (1 - α_rem) * (∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re) ≤
      ∑ i : Fin R, ∑ r : Fin k', (τ₀ (c i * (star (a₀ r) * a₀ r))).re :=
    trace_central_cut_remainder_le τ₀ hc hc_orth hα_pos.le hη_bis_pos.le hrem_lt.le <| by
      calc (∑ r : Fin k', ‖star (a₀ r) * a₀ r‖) * η_bis
          ≤ C_aa * η_bis := mul_le_mul_of_nonneg_right (by dsimp only [C_aa]; linarith)
              hη_bis_pos.le
        _ = α_rem * ((3 / 4 : ℝ) * (k' : ℝ)) := by
            dsimp only [η_bis]; field_simp [hCaa_pos.ne']
        _ ≤ α_rem * ((7 / 8 : ℝ) * (k' : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by norm_num) hk'_posR.le)
              hα_pos.le
        _ ≤ α_rem * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re :=
            mul_le_mul_of_nonneg_left h78_le hα_pos.le
  have hT_ge : (3 / 4 : ℝ) * (k' : ℝ) ≤
      ∑ i : Fin R, ∑ r : Fin k', (τ₀ (c i * (star (a₀ r) * a₀ r))).re := by
    have h1 : (3 / 4 : ℝ) * (k' : ℝ) ≤ (1 - α_rem) * ((1 - ρ_want) * (k' : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_right hT_rem_bnd hk'_posR.le
      linarith
    have h3 : (1 - α_rem) * ((1 - ρ_want) * (k' : ℝ)) ≤
        (1 - α_rem) * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re :=
      mul_le_mul_of_nonneg_left hT_tot_ge (by linarith)
    linarith
  obtain ⟨i₀, hTc_sum_pos, hHc_le, hYc_le, hfloor⟩ :=
    tracial_pigeonhole_central hτ₀_tr hk'_pos hc hc_orth hc_pos hh₀ hMHw_pos hMH_pos
      hηYF_pos.le hηY_pos hα_pos hα_lt1 hgap_pos hpig_lt1 (by linarith [hgap_sum]) hT_ge
      hc_le1 hsum_c_le hH_tot hY_tot hT_rem_le
  let c₀ := c i₀
  have hc₀ := hc i₀
  have hc₀_pos := hc_pos i₀
  let τ_c := centralSliceMap hc₀ hc₀_pos
  have hTc_eq : (∑ r : Fin k', (τ_c (star (a₀ r) * a₀ r)).re) =
      (τ₀ c₀).re⁻¹ * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * a₀ r))).re := by
    dsimp only [τ_c]
    simp_rw [centralSliceMap_apply]
    change ∑ r : Fin k', ((((τ₀ c₀).re⁻¹ : ℝ) : ℂ) * τ₀ (c₀ * (star (a₀ r) * a₀ r))).re = _
    simp_rw [Complex.re_ofReal_mul, ← Finset.mul_sum]
  have hTc_pos : 0 < ∑ r : Fin k', (τ_c (star (a₀ r) * a₀ r)).re := by
    rw [hTc_eq]; exact mul_pos (inv_pos.mpr hc₀_pos) hTc_sum_pos
  have hTc_floor : (gap_1 / 4) * (k' : ℝ) ≤ ∑ r : Fin k', (τ_c (star (a₀ r) * a₀ r)).re := by
    rw [hTc_eq, le_inv_mul_iff₀ hc₀_pos]; linarith [hfloor]
  have hHc_c : ∑ r : Fin k', (τ_c (star (a₀ r) * h₀ * a₀ r)).re ≤
      M_H * ∑ r : Fin k', (τ_c (star (a₀ r) * a₀ r)).re := by
    dsimp only [τ_c]
    change ∑ r : Fin k', ((((τ₀ c₀).re⁻¹ : ℝ) : ℂ) * τ₀ (c₀ * (star (a₀ r) * h₀ * a₀ r))).re ≤ _
    simp_rw [Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [hTc_eq]
    calc (τ₀ c₀).re⁻¹ * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * h₀ * a₀ r))).re
        ≤ (τ₀ c₀).re⁻¹ * (M_H * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * a₀ r))).re) :=
          mul_le_mul_of_nonneg_left hHc_le (inv_nonneg.mpr hc₀_pos.le)
      _ = M_H * ((τ₀ c₀).re⁻¹ * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * a₀ r))).re) := by ring
  have hYc_c : ∑ j : Fin m, ∑ s : Fin k', (τ_c (star (y₀ j s) * y₀ j s)).re ≤
      η_Y * ∑ r : Fin k', (τ_c (star (a₀ r) * a₀ r)).re := by
    dsimp only [τ_c]
    change ∑ j : Fin m, ∑ s : Fin k',
        ((((τ₀ c₀).re⁻¹ : ℝ) : ℂ) * τ₀ (c₀ * (star (y₀ j s) * y₀ j s))).re ≤ _
    simp_rw [Complex.re_ofReal_mul, ← Finset.mul_sum]
    rw [hTc_eq]
    calc (τ₀ c₀).re⁻¹ * ∑ j : Fin m, ∑ s : Fin k', (τ₀ (c₀ * (star (y₀ j s) * y₀ j s))).re
        ≤ (τ₀ c₀).re⁻¹ * (η_Y * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * a₀ r))).re) :=
          mul_le_mul_of_nonneg_left hYc_le (inv_nonneg.mpr hc₀_pos.le)
      _ = η_Y * ((τ₀ c₀).re⁻¹ * ∑ r : Fin k', (τ₀ (c₀ * (star (a₀ r) * a₀ r))).re) := by ring
  have hosc_elem : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re) (hc'_le : StarProjection.ProjLe c' c₀) (idx : ι_bis),
      ‖centralSliceMap hc' hc'_pos (F_bis_ι idx) - τ_c (F_bis_ι idx)‖ ≤ δ_bis := by
    intro c' hc' hc'_pos hc'_le idx
    let k_idx : Fin K_bis := eq_bis.symm idx
    have hF_eq : F_bis k_idx = F_bis_ι idx := by simp [F_bis, k_idx]
    have h := hosc_bis i₀ c' hc' hc'_pos hc'_le k_idx
    rw [hF_eq] at h
    exact h
  exact ⟨c₀, hc₀, hc₀_pos, hTc_pos, hTc_floor, hHc_c, hYc_c,
    fun c' hc' hc'_pos hle r s ↦ hosc_elem c' hc' hc'_pos hle (Sum.inl (r, s)),
    fun c' hc' hc'_pos hle r s ↦ hosc_elem c' hc' hc'_pos hle (Sum.inr (Sum.inl (r, s))),
    fun c' hc' hc'_pos hle j r s ↦
      hosc_elem c' hc' hc'_pos hle (Sum.inr (Sum.inr (Sum.inl (j, r, s)))),
    fun c' hc' hc'_pos hle j r s ↦
      hosc_elem c' hc' hc'_pos hle (Sum.inr (Sum.inr (Sum.inr (Sum.inl (j, r, s))))),
    fun c' hc' hc'_pos hle j r s ↦
      hosc_elem c' hc' hc'_pos hle (Sum.inr (Sum.inr (Sum.inr (Sum.inr (j, r, s)))))⟩

private lemma mk_quantized_bisection_data
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} {τ₀ : N₀ →ₚ[ℂ] ℂ}
    {m : ℕ} {u₀ : Fin m → N₀} {h₀ : N₀} {M_H η_Y ε_spec η_tail gap_1 tau_h_re δ η : ℝ}
    (k' : ℕ) (a₀ : Fin k' → N₀) (lam : Fin m → Fin k' → Fin k' → ℂ)
    (y₀ : Fin m → Fin k' → N₀) (c₀ : N₀)
    (hc₀ : StarProjection.IsCentralStarProjection c₀) (hc₀_pos : 0 < (τ₀ c₀).re)
    (M_h C_lam θ t₀ L_dT K_a K_b K_den δ_osc_max δ_bis : ℝ)
    (hk'_pos : 0 < k')
    (hL_contr : ∀ j (v : Fin k' → ℂ),
      (∑ r : Fin k', ‖∑ s : Fin k', lam j r s * v s‖ ^ 2) ≤ ∑ s : Fin k', ‖v s‖ ^ 2)
    (hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1)
    (hy₀_eq : ∀ j s, y₀ j s = u₀ j * a₀ s - ∑ r : Fin k', lam j r s • a₀ r)
    (hMh_pos : 0 < M_h) (hh₀_norm : ‖h₀‖ ≤ M_h)
    (hC_lam_eq : C_lam = Real.sqrt (1 + ε_spec))
    (hθ_pos : 0 < θ) (hθ_le1 : θ ≤ 1) (hθ_delta : 3 * M_h * θ ≤ δ / 6)
    (hθ_eta_le : θ ≤ Real.sqrt (η / (16 * ((m : ℝ) + 1))) / (1 + C_lam * (k' : ℝ) ^ 2))
    (ht₀_eq : t₀ = η_tail / ((k' : ℝ) * (1 + ε_spec)))
    (hLdT_eq : L_dT = t₀ * ((gap_1 / 4) * (k' : ℝ)))
    (hKa_eq : K_a = (Real.sqrt L_dT)⁻¹)
    (hKb_eq : K_b = (k' : ℝ) * K_a * (1 + C_lam))
    (hKden_pos : 0 < K_den)
    (hKden_ge1 : (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 ≤ K_den)
    (hKden_ge2 : (k' : ℝ) ^ 2 * (K_a * K_a) ≤ K_den)
    (hδ_osc_max_eq : δ_osc_max = θ / (2 * (k' : ℝ) + 1))
    (hδ_bis_pos : 0 < δ_bis)
    (hδ_bis_1 : δ_bis ≤ δ_osc_max / K_den)
    (hδ_bis_2 : δ_bis ≤ (δ / 12) / K_den)
    (hδ_bis_3 : δ_bis ≤ (η / (32 * ((m : ℝ) + 1))) / K_den)
    (hTc_pos : 0 < ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re)
    (hTc_floor : (gap_1 / 4) * (k' : ℝ) ≤
      ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re)
    (hHc_c : ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ r)).re ≤
      M_H * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re)
    (hYc_c : ∑ j : Fin m, ∑ s : Fin k',
      (centralSliceMap hc₀ hc₀_pos (star (y₀ j s) * y₀ j s)).re ≤
      η_Y * ∑ r : Fin k', (centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ r)).re)
    (hosc_aa₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
      ‖centralSliceMap hc' hc'_pos (star (a₀ r) * a₀ s) -
        centralSliceMap hc₀ hc₀_pos (star (a₀ r) * a₀ s)‖ ≤ δ_bis)
    (hosc_H₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ r s : Fin k',
      ‖centralSliceMap hc' hc'_pos (star (a₀ r) * h₀ * a₀ s) -
        centralSliceMap hc₀ hc₀_pos (star (a₀ r) * h₀ * a₀ s)‖ ≤ δ_bis)
    (hosc_yy₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
      ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * y₀ j s) -
        centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * y₀ j s)‖ ≤ δ_bis)
    (hosc_ya₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
      ‖centralSliceMap hc' hc'_pos (star (y₀ j r) * a₀ s) -
        centralSliceMap hc₀ hc₀_pos (star (y₀ j r) * a₀ s)‖ ≤ δ_bis)
    (hosc_ay₀ : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re), StarProjection.ProjLe c' c₀ → ∀ j r s,
      ‖centralSliceMap hc' hc'_pos (star (a₀ r) * y₀ j s) -
        centralSliceMap hc₀ hc₀_pos (star (a₀ r) * y₀ j s)‖ ≤ δ_bis) :
    Nonempty (QuantizedBisectionData N₀ τ₀ u₀ h₀ M_H η_Y ε_spec η_tail gap_1 tau_h_re δ η) :=
  ⟨{
    k' := k'
    a₀ := a₀
    lam := lam
    y₀ := y₀
    c₀ := c₀
    hc₀ := hc₀
    hc₀_pos := hc₀_pos
    M_h := M_h
    C_lam := C_lam
    θ := θ
    t₀ := t₀
    L_dT := L_dT
    K_a := K_a
    K_b := K_b
    K_den := K_den
    δ_osc_max := δ_osc_max
    δ_bis := δ_bis
    hk'_pos := hk'_pos
    hL_contr := hL_contr
    hlam_le1 := hlam_le1
    hy₀_eq := hy₀_eq
    hMh_pos := hMh_pos
    hh₀_norm := hh₀_norm
    hC_lam_eq := hC_lam_eq
    hθ_pos := hθ_pos
    hθ_le1 := hθ_le1
    hθ_delta := hθ_delta
    hθ_eta_le := hθ_eta_le
    ht₀_eq := ht₀_eq
    hLdT_eq := hLdT_eq
    hKa_eq := hKa_eq
    hKb_eq := hKb_eq
    hKden_pos := hKden_pos
    hKden_ge1 := hKden_ge1
    hKden_ge2 := hKden_ge2
    hδ_osc_max_eq := hδ_osc_max_eq
    hδ_bis_pos := hδ_bis_pos
    hδ_bis_1 := hδ_bis_1
    hδ_bis_2 := hδ_bis_2
    hδ_bis_3 := hδ_bis_3
    hTc_pos := hTc_pos
    hTc_floor := hTc_floor
    hHc_c := hHc_c
    hYc_c := hYc_c
    hosc_aa₀ := hosc_aa₀
    hosc_H₀ := hosc_H₀
    hosc_yy₀ := hosc_yy₀
    hosc_ya₀ := hosc_ya₀
    hosc_ay₀ := hosc_ay₀ }⟩

private lemma exists_quantized_bisection_data
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀} (hN₀_inj : N₀.IsInjective)
    {τ₀ : N₀ →ₚ[ℂ] ℂ} (hτ₀_tr : τ₀.IsTracialState) (hfaith₀ : τ₀.IsFaithful)
    (hτ₀_ul : IsUltraweakNormLimit τ₀)
    {m : ℕ} {u₀ : Fin m → N₀} (hu₀ : ∀ j, star (u₀ j) * u₀ j = 1 ∧ u₀ j * star (u₀ j) = 1)
    {h₀ : N₀} (hh₀ : 0 ≤ h₀)
    {tau_h_re δ η M_H_w M_H η_Y ε_spec η_tail η_Y_F α_rem gap_1 ρ_want : ℝ}
    (hτ₀_h₀ : (τ₀ h₀).re ≤ tau_h_re + δ / 12) (hδ : 0 < δ) (hη : 0 < η)
    (hMHw_pos : 0 < M_H_w) (hMH_pos : 0 < M_H) (hηY_pos : 0 < η_Y)
    (hε_spec : 0 < ε_spec) (hη_tail : 0 < η_tail) (hηYF_pos : 0 < η_Y_F)
    (hα_pos : 0 < α_rem) (hα_lt1 : α_rem < 1) (hgap_pos : 0 < gap_1)
    (hρw_pos : 0 < ρ_want) (hρw_E : tau_h_re + δ / 6 ≤ M_H_w * (1 - ρ_want))
    (hρw_le : ρ_want ≤ 1 / 8) (hgap_sum : M_H_w / M_H + η_Y_F / η_Y + gap_1 ≤ 1)
    (hpig_lt1 : (1 - gap_1) / (1 - α_rem) + gap_1 / 3 < 1)
    (hT_rem_bnd : (3 / 4 : ℝ) ≤ (1 - α_rem) * (1 - ρ_want)) :
    Nonempty (QuantizedBisectionData N₀ τ₀ u₀ h₀ M_H η_Y ε_spec η_tail gap_1 tau_h_re δ η) := by
  obtain ⟨Φ₀, hΦ1, hΦ_tr, hΦ_comm⟩ :=
    exists_hypertrace_of_isInjective_tracial hN₀_inj hτ₀_tr hfaith₀ hτ₀_ul
  have hδF : 0 < δ / 8 := by positivity
  have hηF : 0 < (7 / 8 : ℝ) * η_Y_F := by positivity
  obtain ⟨k', a₀, lam, ρ, hk'_pos, _hu₀_norm, hρ_pos, h3ρ_le, hL_contr, ha_inner, ha_H, hy_sum⟩ :=
    quantized_folner_contractive_from_hypertrace τ₀ hΦ1 hΦ_tr hΦ_comm hu₀
      ContinuousLinearMap.norm_id_le hh₀ hδF hηF hρw_pos
  have hk'_posR : (0 : ℝ) < (k' : ℝ) := Nat.cast_pos.mpr hk'_pos
  have hlam_le1 : ∀ j r s, ‖lam j r s‖ ≤ 1 := lam_entry_norm_le_one lam hL_contr
  let y₀ : Fin m → Fin k' → N₀ := fun j s ↦ u₀ j * a₀ s - ∑ r : Fin k', lam j r s • a₀ r
  have ha_ge : ∀ r : Fin k', 1 - ρ_want ≤ (τ₀ (star (a₀ r) * a₀ r)).re := fun r ↦ by
    have h1 := ha_inner r r
    simp only [↓reduceIte] at h1
    have hre := one_sub_re_le_norm_sub_one (τ₀ (star (a₀ r) * a₀ r))
    linarith
  have hT_tot_ge : (1 - ρ_want) * (k' : ℝ) ≤ ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    calc (1 - ρ_want) * (k' : ℝ) = ∑ _r : Fin k', (1 - ρ_want) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := Finset.sum_le_sum fun r _ ↦ ha_ge r
  have h78_le : (7 / 8 : ℝ) * (k' : ℝ) ≤ ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    have h1 : (7 / 8 : ℝ) * (k' : ℝ) ≤ (1 - ρ_want) * (k' : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith) hk'_posR.le
    exact h1.trans hT_tot_ge
  have hH_tot : ∑ r : Fin k', (τ₀ (star (a₀ r) * h₀ * a₀ r)).re ≤
      M_H_w * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    have h1 : (τ₀ h₀).re + 2 * (δ / 8) / 3 ≤ tau_h_re + δ / 6 := by linarith
    calc ∑ r : Fin k', (τ₀ (star (a₀ r) * h₀ * a₀ r)).re
        ≤ ((τ₀ h₀).re + 2 * (δ / 8) / 3) * (k' : ℝ) := ha_H
      _ ≤ (tau_h_re + δ / 6) * (k' : ℝ) := mul_le_mul_of_nonneg_right h1 hk'_posR.le
      _ ≤ (M_H_w * (1 - ρ_want)) * (k' : ℝ) := mul_le_mul_of_nonneg_right hρw_E hk'_posR.le
      _ = M_H_w * ((1 - ρ_want) * (k' : ℝ)) := by ring
      _ ≤ M_H_w * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re :=
          mul_le_mul_of_nonneg_left hT_tot_ge hMHw_pos.le
  have hY_tot : ∑ j : Fin m, ∑ s : Fin k', (τ₀ (star (y₀ j s) * y₀ j s)).re ≤
      η_Y_F * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re := by
    calc ∑ j : Fin m, ∑ s : Fin k', (τ₀ (star (y₀ j s) * y₀ j s)).re
        ≤ ((7 / 8 : ℝ) * η_Y_F) * (k' : ℝ) := hy_sum
      _ = η_Y_F * ((7 / 8 : ℝ) * (k' : ℝ)) := by ring
      _ ≤ η_Y_F * ∑ r : Fin k', (τ₀ (star (a₀ r) * a₀ r)).re :=
          mul_le_mul_of_nonneg_left h78_le hηYF_pos.le
  let M_h : ℝ := ‖h₀‖ + 1
  have hMh_pos : 0 < M_h := by positivity
  have hh₀_norm : ‖h₀‖ ≤ M_h := by dsimp only [M_h]; linarith
  let C_lam : ℝ := Real.sqrt (1 + ε_spec)
  let θ : ℝ := min 1 (min ((δ / 6) / (3 * M_h))
    (Real.sqrt (η / (16 * ((m : ℝ) + 1))) / (1 + C_lam * (k' : ℝ) ^ 2)))
  have hθ_pos : 0 < θ := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hθ_le1 : θ ≤ 1 := min_le_left _ _
  have hθ_delta : 3 * M_h * θ ≤ δ / 6 := by
    have h1 : θ ≤ (δ / 6) / (3 * M_h) := (min_le_right _ _).trans (min_le_left _ _)
    calc 3 * M_h * θ ≤ 3 * M_h * ((δ / 6) / (3 * M_h)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ / 6 := mul_div_cancel₀ _ (by positivity)
  have hθ_eta_le : θ ≤ Real.sqrt (η / (16 * ((m : ℝ) + 1))) / (1 + C_lam * (k' : ℝ) ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let t₀ : ℝ := η_tail / ((k' : ℝ) * (1 + ε_spec))
  have ht₀_pos : 0 < t₀ := by positivity
  let L_dT : ℝ := t₀ * ((gap_1 / 4) * (k' : ℝ))
  have hLdT_pos : 0 < L_dT := by positivity
  let K_a : ℝ := (Real.sqrt L_dT)⁻¹
  let K_b : ℝ := (k' : ℝ) * K_a * (1 + C_lam)
  let K_den : ℝ := (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 + (k' : ℝ) ^ 2 * K_a ^ 2 + 1
  have hKden_pos : 0 < K_den := by positivity
  have hKden_ge1 : (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 ≤ K_den := by
    have h1 : 0 ≤ (k' : ℝ) ^ 2 * K_a ^ 2 := by positivity
    dsimp only [K_den]; linarith
  have hKden_ge2 : (k' : ℝ) ^ 2 * (K_a * K_a) ≤ K_den := by
    have h1 : 0 ≤ (k' : ℝ) ^ 2 * (K_a + K_b) ^ 2 := by positivity
    have h2 : K_a ^ 2 = K_a * K_a := sq K_a
    dsimp only [K_den]; linarith
  let δ_osc_max : ℝ := θ / (2 * (k' : ℝ) + 1)
  have hδ_osc_max_pos : 0 < δ_osc_max := by positivity
  let δ_bis : ℝ := min (δ_osc_max / K_den)
    (min ((δ / 12) / K_den) ((η / (32 * ((m : ℝ) + 1))) / K_den))
  have hδ_bis_pos : 0 < δ_bis :=
    lt_min (by positivity) (lt_min (by positivity) (by positivity))
  obtain ⟨c₀, hc₀, hc₀_pos, hTc_pos, hTc_floor, hHc_c, hYc_c,
      hosc_aa₀, hosc_H₀, hosc_yy₀, hosc_ya₀, hosc_ay₀⟩ :=
    exists_central_cut_folner hτ₀_tr hfaith₀ hτ₀_ul hk'_pos a₀ y₀ hh₀ hMHw_pos hMH_pos
      hηYF_pos hηY_pos hα_pos hα_lt1 hgap_pos hgap_sum hpig_lt1 hT_rem_bnd hT_tot_ge h78_le
      hH_tot hY_tot hδ_bis_pos
  exact mk_quantized_bisection_data k' a₀ lam y₀ c₀ hc₀ hc₀_pos
    M_h C_lam θ t₀ L_dT K_a K_b K_den δ_osc_max δ_bis hk'_pos hL_contr hlam_le1
    (fun _ _ ↦ rfl) hMh_pos hh₀_norm rfl hθ_pos hθ_le1 hθ_delta hθ_eta_le rfl rfl rfl rfl
    hKden_pos hKden_ge1 hKden_ge2 rfl hδ_bis_pos (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _))
    ((min_le_right _ _).trans (min_le_right _ _))
    hTc_pos hTc_floor hHc_c hYc_c hosc_aa₀ hosc_H₀ hosc_yy₀ hosc_ya₀ hosc_ay₀

private lemma exists_quantized_slice_osc_step
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀}
    (hno_ab₀ : ∀ q : N₀, StarProjection.IsAbelianProjection q → q = 0)
    {τ₀ : N₀ →ₚ[ℂ] ℂ} (hτ₀_tr : τ₀.IsTracialState) (hfaith₀ : τ₀.IsFaithful)
    (hτ₀_ul : IsUltraweakNormLimit τ₀)
    {m : ℕ} {u₀ : Fin m → N₀} (hu₀ : ∀ j, star (u₀ j) * u₀ j = 1 ∧ u₀ j * star (u₀ j) = 1)
    {h₀ : N₀} {M_H M_H' η_band_Y η_band_L ε_spec η_tail η_Y gap_1 tau_h_re δ η τ₀_max : ℝ}
    (hgap_pos : 0 < gap_1) (hε_spec : 0 < ε_spec) (hη_tail : 0 < η_tail)
    (hMH'_le : M_H' + δ / 12 ≤ tau_h_re + 2 * δ / 3)
    (hηb_sum : 2 * (η_band_Y + η_band_L) ≤ 3 * η / 16 - η / 32)
    (hδ : 0 < δ) (hη : 0 < η) (hτ₀_max : 0 < τ₀_max)
    (d : N₀.QuantizedBisectionData τ₀ u₀ h₀ M_H η_Y ε_spec η_tail gap_1 tau_h_re δ η)
    (τ_c : N₀ →ₚ[ℂ] ℂ) (hτ_c_eq : τ_c = centralSliceMap d.hc₀ d.hc₀_pos)
    (T_c : ℝ) (hTc_eq : T_c = ∑ r : Fin d.k', (τ_c (star (d.a₀ r) * d.a₀ r)).re)
    {k : ℕ} (w_coeff : Fin k → Fin d.k' → ℂ) (d_band : Fin k → ℝ) (a_new : Fin k → N₀)
    (mu : Fin m → Fin k → Fin k → ℂ)
    (hk_pos : 0 < k) (hk_le : k ≤ d.k')
    (hd_bnds : ∀ α : Fin k, η_tail / ((d.k' : ℝ) * (1 + ε_spec)) ≤ d_band α ∧ d_band α ≤ 1 + ε_spec)
    (hw_coeff_le1 : ∀ α r, ‖w_coeff α r‖ ≤ 1)
    (ha_new_def : ∀ α, a_new α =
      ((Real.sqrt (d_band α * ∑ r : Fin d.k', (τ_c (star (d.a₀ r) * d.a₀ r)).re) : ℂ)⁻¹) •
        ∑ r : Fin d.k', w_coeff α r • d.a₀ r)
    (ha_new_on : ∀ α β, τ_c (star (a_new α) * a_new β) = if α = β then 1 else 0)
    (hmu_le : ∀ j β α, ‖mu j β α‖ ≤ Real.sqrt (1 + ε_spec))
    (ha_new_H : ∑ α : Fin k, (τ_c (star (a_new α) * h₀ * a_new α)).re ≤ M_H' * (k : ℝ))
    (hy_new_sum : ∑ j : Fin m, ∑ α : Fin k,
      (τ_c (star (u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
        (u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
      2 * (η_band_Y + η_band_L) * (k : ℝ))
    (ca_coeff : Fin k → Fin d.k' → ℂ)
    (hca_def : ∀ α r, ca_coeff α r = ((Real.sqrt (d_band α * T_c))⁻¹ : ℝ) * w_coeff α r)
    (y_new : Fin m → Fin k → N₀)
    (hy_new_def : ∀ j α, y_new j α = u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β)
    (cb_coeff : Fin m → Fin k → Fin d.k' → ℂ)
    (hcb_def : ∀ j α s, cb_coeff j α s =
      (∑ r : Fin d.k', d.lam j s r * ca_coeff α r) - (∑ β : Fin k, mu j β α * ca_coeff β s)) :
    ∃ (p₀ : N₀) (e₀ : Fin k → Fin k → N₀) (b₀ : Fin m → N₀),
      IsStarProjection p₀ ∧ 0 < (τ₀ p₀).re ∧ (τ₀ p₀).re ≤ τ₀_max ∧
      (∀ r s, star (e₀ r s) = e₀ s r) ∧
      (∀ r s t w, e₀ r s * e₀ t w = if s = t then e₀ r w else 0) ∧
      (∑ r : Fin k, e₀ r r = p₀) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b₀ j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e₀ r s) ∧
      (∑ j : Fin m, ‖τ₀.toGNS (u₀ j * p₀ - b₀ j)‖ ^ 2 ≤ η * (τ₀ p₀).re) ∧
      ((τ₀ (p₀ * h₀ * p₀)).re ≤ (tau_h_re + δ) * (τ₀ p₀).re) := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_leR : (k : ℝ) ≤ (d.k' : ℝ) := Nat.cast_le.mpr hk_le
  have hk'_posR : (0 : ℝ) < (d.k' : ℝ) := Nat.cast_pos.mpr d.hk'_pos
  have hθ_pos : 0 < d.θ := d.hθ_pos
  have hC_lam_nn : 0 ≤ d.C_lam := by rw [d.hC_lam_eq]; exact Real.sqrt_nonneg _
  have ht₀_pos : 0 < d.t₀ := by rw [d.ht₀_eq]; positivity
  have hLdT_pos : 0 < d.L_dT := by rw [d.hLdT_eq]; positivity
  have hKa_pos : 0 < d.K_a := by rw [d.hKa_eq]; exact inv_pos.mpr (Real.sqrt_pos.mpr hLdT_pos)
  have hKb_nn : 0 ≤ d.K_b := by rw [d.hKb_eq]; positivity
  have hTc_floor' : d.C_lam ≥ 0 ∧ (gap_1 / 4) * (d.k' : ℝ) ≤ T_c :=
    ⟨hC_lam_nn, hTc_eq.symm ▸ hτ_c_eq.symm ▸ d.hTc_floor⟩
  have hθ_eta : ((m : ℝ) + 1) * ((1 + d.C_lam * (k : ℝ) ^ 2) * d.θ) ^ 2 ≤ η / 16 := by
    have h2 : (1 + d.C_lam * (k : ℝ) ^ 2) * d.θ ≤ Real.sqrt (η / (16 * ((m : ℝ) + 1))) := by
      have hle_k : 1 + d.C_lam * (k : ℝ) ^ 2 ≤ 1 + d.C_lam * (d.k' : ℝ) ^ 2 := by gcongr
      calc (1 + d.C_lam * (k : ℝ) ^ 2) * d.θ
          ≤ (1 + d.C_lam * (d.k' : ℝ) ^ 2) * d.θ := mul_le_mul_of_nonneg_right hle_k hθ_pos.le
        _ ≤ (1 + d.C_lam * (d.k' : ℝ) ^ 2) *
              (Real.sqrt (η / (16 * ((m : ℝ) + 1))) / (1 + d.C_lam * (d.k' : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left d.hθ_eta_le (by positivity)
        _ = Real.sqrt (η / (16 * ((m : ℝ) + 1))) := mul_div_cancel₀ _ (by positivity)
    have hsq := pow_le_pow_left₀ (mul_nonneg (by positivity) hθ_pos.le) h2 2
    rw [Real.sq_sqrt (div_nonneg hη.le (by positivity))] at hsq
    calc ((m : ℝ) + 1) * ((1 + d.C_lam * (k : ℝ) ^ 2) * d.θ) ^ 2
        ≤ ((m : ℝ) + 1) * (η / (16 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = η / 16 := by field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have ha_new_expand : ∀ α, a_new α = ∑ r : Fin d.k', ca_coeff α r • d.a₀ r := fun α ↦ by
    rw [ha_new_def α, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hca_def α r, hTc_eq, Complex.ofReal_inv, ← smul_assoc, smul_eq_mul]
  have hca_le : ∀ α r, ‖ca_coeff α r‖ ≤ d.K_a := fun α r ↦ by
    have ht_le : d.t₀ ≤ d_band α := d.ht₀_eq.symm ▸ (hd_bnds α).1
    have hd_T : d.L_dT ≤ d_band α * T_c := by
      rw [d.hLdT_eq]
      exact mul_le_mul ht_le hTc_floor'.2
        (mul_nonneg (div_nonneg hgap_pos.le (by norm_num)) (Nat.cast_nonneg d.k'))
        (ht₀_pos.le.trans ht_le)
    have hsqrt_le : Real.sqrt d.L_dT ≤ Real.sqrt (d_band α * T_c) := Real.sqrt_le_sqrt hd_T
    have hinv_le : (Real.sqrt (d_band α * T_c))⁻¹ ≤ d.K_a :=
      d.hKa_eq.symm ▸ inv_anti₀ (Real.sqrt_pos.mpr hLdT_pos) hsqrt_le
    rw [hca_def α r, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    calc (Real.sqrt (d_band α * T_c))⁻¹ * ‖w_coeff α r‖
        ≤ d.K_a * 1 := mul_le_mul hinv_le (hw_coeff_le1 α r) (norm_nonneg _) hKa_pos.le
      _ = d.K_a := mul_one _
  have hy_new_expand : ∀ j α,
      y_new j α = (∑ r : Fin d.k', ca_coeff α r • d.y₀ j r) +
        ∑ s : Fin d.k', cb_coeff j α s • d.a₀ s := fun j α ↦ by
    have hu_a : u₀ j * a_new α = (∑ r : Fin d.k', ca_coeff α r • d.y₀ j r) +
        ∑ s : Fin d.k', (∑ r : Fin d.k', d.lam j s r * ca_coeff α r) • d.a₀ s := by
      rw [ha_new_expand α, Finset.mul_sum]
      have hterm : ∀ r : Fin d.k', u₀ j * (ca_coeff α r • d.a₀ r) =
          ca_coeff α r • d.y₀ j r +
            ca_coeff α r • (∑ s : Fin d.k', d.lam j s r • d.a₀ s) := fun r ↦ by
        rw [mul_smul_comm, ← smul_add]
        congr 1
        rw [d.hy₀_eq j r]; abel
      simp_rw [hterm, Finset.sum_add_distrib, Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, mul_comm (ca_coeff α r)]
    have hmu_a : ∑ β : Fin k, mu j β α • a_new β =
        ∑ s : Fin d.k', (∑ β : Fin k, mu j β α * ca_coeff β s) • d.a₀ s := by
      simp_rw [ha_new_expand, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun β _ ↦ by rw [smul_smul]
    rw [hy_new_def j α, hu_a, hmu_a, add_sub_assoc]
    congr 1
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hcb_def j α s, sub_smul]
  have hcb_le : ∀ j α s, ‖cb_coeff j α s‖ ≤ d.K_b := fun j α s ↦ by
    rw [hcb_def j α s]
    calc ‖(∑ r : Fin d.k', d.lam j s r * ca_coeff α r) -
            (∑ β : Fin k, mu j β α * ca_coeff β s)‖
        ≤ ‖∑ r : Fin d.k', d.lam j s r * ca_coeff α r‖ +
            ‖∑ β : Fin k, mu j β α * ca_coeff β s‖ := norm_sub_le _ _
      _ ≤ (∑ r : Fin d.k', ‖d.lam j s r * ca_coeff α r‖) +
            (∑ β : Fin k, ‖mu j β α * ca_coeff β s‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ _r : Fin d.k', 1 * d.K_a) + (∑ _β : Fin k, d.C_lam * d.K_a) := by
          refine add_le_add (Finset.sum_le_sum fun r _ ↦ ?_) (Finset.sum_le_sum fun β _ ↦ ?_)
          · rw [norm_mul]
            exact mul_le_mul (d.hlam_le1 j s r) (hca_le α r) (norm_nonneg _) zero_le_one
          · rw [norm_mul]
            exact mul_le_mul (d.hC_lam_eq ▸ hmu_le j β α) (hca_le β s) (norm_nonneg _) hC_lam_nn
      _ = (d.k' : ℝ) * d.K_a + (k : ℝ) * (d.C_lam * d.K_a) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d.k' : ℝ) * d.K_a + (d.k' : ℝ) * (d.C_lam * d.K_a) := by gcongr
      _ = d.K_b := by rw [d.hKb_eq]; ring
  have hosc_aa : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re) (hc'_le : StarProjection.ProjLe c' d.c₀) (α β : Fin k),
      ‖centralSliceMap hc' hc'_pos (star (a_new α) * a_new β) -
        centralSliceMap d.hc₀ d.hc₀_pos (star (a_new α) * a_new β)‖ ≤ d.δ_osc_max :=
    fun c' hc' hc'_pos hc'_le ↦
      oscillation_aa_bound hKa_pos.le d.hδ_bis_pos.le d.hKden_pos d.hKden_ge2 d.hδ_bis_1
        hca_le ha_new_expand (d.hosc_aa₀ c' hc' hc'_pos hc'_le)
  have hosc_H : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re) (hc'_le : StarProjection.ProjLe c' d.c₀),
      ∑ α : Fin k, ((centralSliceMap hc' hc'_pos) (star (a_new α) * h₀ * a_new α)).re ≤
        (tau_h_re + 2 * δ / 3) * (k : ℝ) := fun c' hc' hc'_pos hc'_le ↦
    oscillation_H_bound hk_posR hKa_pos.le d.hδ_bis_pos.le d.hKden_pos d.hKden_ge2 d.hδ_bis_2
      hca_le ha_new_expand (d.hosc_H₀ c' hc' hc'_pos hc'_le) (hτ_c_eq ▸ ha_new_H) hMH'_le
  have hosc_y : ∀ (c' : N₀) (hc' : StarProjection.IsCentralStarProjection c')
      (hc'_pos : 0 < (τ₀ c').re) (hc'_le : StarProjection.ProjLe c' d.c₀),
      ∑ j : Fin m, ∑ α : Fin k,
        ((centralSliceMap hc' hc'_pos)
          (star (u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β) *
            (u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β))).re ≤
        (3 * η / 16) * (k : ℝ) := fun c' hc' hc'_pos hc'_le ↦ by
    have hy_sum' : ∑ j : Fin m, ∑ α : Fin k,
        ((centralSliceMap d.hc₀ d.hc₀_pos) (star (y_new j α) * y_new j α)).re ≤
        2 * (η_band_Y + η_band_L) * (k : ℝ) := by
      simpa only [← hτ_c_eq, hy_new_def] using hy_new_sum
    have hbound := oscillation_y_bound hk_posR hKa_pos.le hKb_nn d.hδ_bis_pos.le d.hKden_pos
      d.hKden_ge1 d.hδ_bis_3 hca_le hcb_le hy_new_expand (d.hosc_aa₀ c' hc' hc'_pos hc'_le)
      (d.hosc_yy₀ c' hc' hc'_pos hc'_le) (d.hosc_ya₀ c' hc' hc'_pos hc'_le)
      (d.hosc_ay₀ c' hc' hc'_pos hc'_le) hy_sum' hηb_sum hη.le
    simpa only [hy_new_def] using hbound
  have hosc_rho : 2 * (k : ℝ) ^ 2 * d.δ_osc_max ^ 2 ≤ d.θ ^ 2 * (k : ℝ) / 2 := by
    have hδ_osc_nn : 0 ≤ d.δ_osc_max := by rw [d.hδ_osc_max_eq]; positivity
    have hδ_le : d.δ_osc_max ≤ d.θ / (2 * (k : ℝ)) := by
      rw [d.hδ_osc_max_eq]
      exact div_le_div_of_nonneg_left hθ_pos.le (by positivity) (by linarith)
    calc 2 * (k : ℝ) ^ 2 * d.δ_osc_max ^ 2
        ≤ 2 * (k : ℝ) ^ 2 * (d.θ / (2 * (k : ℝ))) ^ 2 := by gcongr
      _ = d.θ ^ 2 / 2 := by field_simp [hk_posR.ne']
      _ ≤ d.θ ^ 2 * (k : ℝ) / 2 := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          nlinarith [sq_nonneg d.θ]
  have hmu_le' : ∀ j β α, ‖mu j β α‖ ≤ d.C_lam := fun j β α ↦
    d.hC_lam_eq.symm ▸ hmu_le j β α
  have ha_new_on' : ∀ α β, centralSliceMap d.hc₀ d.hc₀_pos (star (a_new α) * a_new β) =
      if α = β then 1 else 0 := fun α β ↦ hτ_c_eq ▸ ha_new_on α β
  exact exists_quantized_on_slice_complete hno_ab₀ hτ₀_tr hfaith₀ hτ₀_ul hk_pos d.hc₀ d.hc₀_pos
    hu₀ d.hMh_pos d.hh₀_norm ha_new_on' hC_lam_nn hmu_le' hδ hη hτ₀_max hθ_pos d.hθ_le1
    d.hθ_delta hθ_eta hosc_aa hosc_H hosc_y hosc_rho

private lemma exists_quantized_on_bounded_trace
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀}
    (hN₀_inj : N₀.IsInjective) (hno_ab₀ : ∀ q : N₀, StarProjection.IsAbelianProjection q → q = 0)
    {τ₀ : N₀ →ₚ[ℂ] ℂ} (hτ₀_tr : τ₀.IsTracialState) (hfaith₀ : τ₀.IsFaithful)
    (hτ₀_ul : IsUltraweakNormLimit τ₀)
    {m : ℕ} (u₀ : Fin m → N₀) (hu₀ : ∀ j, star (u₀ j) * u₀ j = 1 ∧ u₀ j * star (u₀ j) = 1)
    {h₀ : N₀} (hh₀ : 0 ≤ h₀) {tau_h_re δ η τ₀_max : ℝ}
    (htau_h_nn : 0 ≤ tau_h_re) (hτ₀_h₀ : (τ₀ h₀).re ≤ tau_h_re + δ / 12)
    (hδ : 0 < δ) (hη : 0 < η) (hτ₀_max : 0 < τ₀_max) :
    ∃ (p₀ : N₀) (k : ℕ) (e₀ : Fin k → Fin k → N₀) (b₀ : Fin m → N₀),
      IsStarProjection p₀ ∧ 0 < (τ₀ p₀).re ∧ (τ₀ p₀).re ≤ τ₀_max ∧ 0 < k ∧
      (∀ r s, star (e₀ r s) = e₀ s r) ∧
      (∀ r s t w, e₀ r s * e₀ t w = if s = t then e₀ r w else 0) ∧
      (∑ r : Fin k, e₀ r r = p₀) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b₀ j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e₀ r s) ∧
      (∑ j : Fin m, ‖τ₀.toGNS (u₀ j * p₀ - b₀ j)‖ ^ 2 ≤ η * (τ₀ p₀).re) ∧
      ((τ₀ (p₀ * h₀ * p₀)).re ≤ (tau_h_re + δ) * (τ₀ p₀).re) := by
  obtain ⟨M_bands, M_H_w, M_H, M_H', η_band_Y, η_band_L, ε_spec, η_tail, η_Y, ε_L, η_Y_F,
    α_rem, gap_1, ρ_want, hMb_pos, hMHw_pos, hMH_pos, hMH'_pos, hηbY_pos, hηbL_pos, hε_spec,
    hη_tail, hη_tail_lt, hηY_pos, hεL_pos, hηYF_pos, hα_pos, hα_lt1, hgap_pos, hρw_pos,
    hMH'_le, hρw_E, hρw_le, hηb_sum, hηY_epsL, hgap_sum, hpig_lt1, hT_rem_bnd, hbudget⟩ :=
    tracial_quantization_constants htau_h_nn hδ hη m
  obtain ⟨d⟩ := exists_quantized_bisection_data hN₀_inj hτ₀_tr hfaith₀ hτ₀_ul hu₀ hh₀ hτ₀_h₀
    hδ hη hMHw_pos hMH_pos hηY_pos hε_spec hη_tail hηYF_pos hα_pos hα_lt1 hgap_pos hρw_pos
    hρw_E hρw_le (by linarith [hgap_sum]) hpig_lt1 hT_rem_bnd
  let τ_c := centralSliceMap d.hc₀ d.hc₀_pos
  have hτ_c_tr : τ_c.IsTracialState := centralSliceMap_isTracialState hτ₀_tr d.hc₀ d.hc₀_pos
  let T_c : ℝ := ∑ r : Fin d.k', (τ_c (star (d.a₀ r) * d.a₀ r)).re
  obtain ⟨k, w_coeff, d_band, a_new, mu, hk_pos, hk_le, hd_bnds, hw_coeff_le1, ha_new_def,
      ha_new_on, hmu_le, ha_new_H, hy_new_sum⟩ :=
    PaperLib.VonNeumannAlgebra.exists_band_slicing_of_tracial
      hτ_c_tr d.hk'_pos hMb_pos hu₀ hh₀ d.hL_contr rfl d.hTc_pos hMH_pos.le hηY_pos.le hεL_pos.le
      hMH'_pos hηbY_pos hηbL_pos hε_spec hη_tail hη_tail_lt d.hHc_c
      (by simpa only [← d.hy₀_eq] using d.hYc_c) hηY_epsL hbudget
  obtain ⟨p₀, e₀, b₀, hp₀, hp₀_pos, hp₀_le, he₀_star, he₀_mul, he₀_sum, hb₀_span,
      hb₀_def, hp₀_H⟩ :=
    exists_quantized_slice_osc_step hno_ab₀ hτ₀_tr hfaith₀ hτ₀_ul hu₀ hgap_pos hε_spec hη_tail
      hMH'_le hηb_sum hδ hη hτ₀_max d τ_c rfl T_c rfl w_coeff d_band a_new mu hk_pos hk_le
      hd_bnds hw_coeff_le1 ha_new_def ha_new_on hmu_le ha_new_H hy_new_sum
      (fun α r ↦ ((Real.sqrt (d_band α * T_c))⁻¹ : ℝ) * w_coeff α r) (fun _ _ ↦ rfl)
      (fun j α ↦ u₀ j * a_new α - ∑ β : Fin k, mu j β α • a_new β) (fun _ _ ↦ rfl)
      (fun j α s ↦ (∑ r : Fin d.k', d.lam j s r *
        (((Real.sqrt (d_band α * T_c))⁻¹ : ℝ) * w_coeff α r)) -
        (∑ β : Fin k, mu j β α * (((Real.sqrt (d_band β * T_c))⁻¹ : ℝ) * w_coeff β s)))
      (fun _ _ _ ↦ rfl)
  exact ⟨p₀, k, e₀, b₀, hp₀, hp₀_pos, hp₀_le, hk_pos, he₀_star, he₀_mul, he₀_sum,
    hb₀_span, hb₀_def, hp₀_H⟩

private lemma transfer_quantized_from_corner
    {K₀ : Type*} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀] [CompleteSpace K₀]
    {N₀ : VonNeumannAlgebra K₀}
    {τ : M →ₚ[ℂ] ℂ} {m : ℕ} {u : Fin m → M} {h : M} {δ η τ_max : ℝ}
    (w₀ : M) (hw₀ : StarProjection.IsCentralStarProjection w₀) (hw₀_pos : 0 < (τ w₀).re)
    (ι : N₀ →⋆ₙₐ[ℂ] M) (hι_p : ∀ q : N₀, IsStarProjection q → IsStarProjection (ι q))
    (hι_mul_l : ∀ x : N₀, w₀ * ι x = ι x) (hι_mul_r : ∀ x : N₀, ι x * w₀ = ι x)
    (τ₀ : N₀ →ₚ[ℂ] ℂ) (hτ₀_apply : ∀ x : N₀, τ₀ x = (((τ w₀).re⁻¹ : ℝ) : ℂ) * τ (ι x))
    (u₀ : Fin m → N₀) (hu₀_eq : ∀ j, ι (u₀ j) = w₀ * u j)
    (h₀ : N₀) (hh₀_eq : ι h₀ = w₀ * h)
    (hN₀_inj : N₀.IsInjective) (hno_ab₀ : ∀ q : N₀, StarProjection.IsAbelianProjection q → q = 0)
    (hτ₀_tr : τ₀.IsTracialState) (hfaith₀ : τ₀.IsFaithful)
    (hτ₀_ul : IsUltraweakNormLimit τ₀)
    (hu₀ : ∀ j, star (u₀ j) * u₀ j = 1 ∧ u₀ j * star (u₀ j) = 1) (hh₀ : 0 ≤ h₀)
    (hτ_re_nn : 0 ≤ (τ h).re) (hτ₀_h₀ : (τ₀ h₀).re ≤ (τ h).re + δ / 12)
    (hδ : 0 < δ) (hη : 0 < η) (hτ_max : 0 < τ_max) :
    ∃ (p : M) (k : ℕ) (e : Fin k → Fin k → M) (b : Fin m → M),
      IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧ 0 < k ∧
      (∀ r s, star (e r s) = e s r) ∧
      (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = p) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e r s) ∧
      (∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re) ∧
      ((τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re) := by
  have hw₀_ne : (τ w₀).re ≠ 0 := hw₀_pos.ne'
  obtain ⟨p₀, k, e₀, b₀, hp₀, hp₀_pos, hp₀_le, hk_pos, he₀_star, he₀_mul, he₀_sum,
      hb₀_span, hb₀_def, hp₀_H⟩ :=
    exists_quantized_on_bounded_trace hN₀_inj hno_ab₀ hτ₀_tr hfaith₀ hτ₀_ul u₀ hu₀ hh₀
      hτ_re_nn hτ₀_h₀ hδ hη (div_pos hτ_max hw₀_pos)
  have hp_tr : ∀ x : N₀, τ (ι x) = ((τ w₀).re : ℂ) * τ₀ x := fun x ↦ by
    rw [hτ₀_apply x, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hw₀_ne,
      Complex.ofReal_one, one_mul]
  have hp_re_tr : ∀ x : N₀, (τ (ι x)).re = (τ w₀).re * (τ₀ x).re := fun x ↦ by
    rw [hp_tr x, Complex.re_ofReal_mul]
  have hiu_mul : ∀ (j : Fin m) (x : N₀), ι (u₀ j * x) = u j * ι x := fun j x ↦ by
    rw [nu_map_mul ι, hu₀_eq j, (hw₀.mul_comm (u j)).symm, mul_assoc, hι_mul_l x]
  have hphp_eq : ι (p₀ * h₀ * p₀) = ι p₀ * h * ι p₀ := by
    rw [nu_map_mul ι, nu_map_mul ι, hh₀_eq, ← mul_assoc (ι p₀) w₀ h, hι_mul_r p₀]
  refine ⟨ι p₀, k, fun r s ↦ ι (e₀ r s), fun j ↦ ι (b₀ j), hι_p p₀ hp₀, ?_, ?_, hk_pos,
    fun r s ↦ by dsimp only; rw [← nu_map_star ι, he₀_star r s],
    fun r s t w ↦ by
      dsimp only; rw [← nu_map_mul ι, he₀_mul r s t w]
      split_ifs <;> [rfl; exact nu_map_zero ι],
    by dsimp only; rw [← nu_map_sum ι, he₀_sum],
    fun j ↦ ?_, ?_, ?_⟩
  · rw [hp_re_tr]; exact mul_pos hw₀_pos hp₀_pos
  · rw [hp_re_tr]
    exact (mul_le_mul_of_nonneg_left hp₀_le hw₀_pos.le).trans_eq (mul_div_cancel₀ _ hw₀_ne)
  · obtain ⟨coef, hcoef⟩ := hb₀_span j
    refine ⟨coef, ?_⟩
    change ι (b₀ j) = ∑ r : Fin k, ∑ s : Fin k, coef r s • ι (e₀ r s)
    rw [hcoef, nu_map_sum ι]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [nu_map_sum ι]
    exact Finset.sum_congr rfl fun s _ ↦ nu_map_smul ι _ _
  · have hterm : ∀ j : Fin m,
        ‖τ.toGNS (u j * ι p₀ - ι (b₀ j))‖ ^ 2 = (τ w₀).re * ‖τ₀.toGNS (u₀ j * p₀ - b₀ j)‖ ^ 2 :=
      fun j ↦ by
        rw [norm_toGNS_sq_eq_re, norm_toGNS_sq_eq_re]
        rw [← hiu_mul j p₀, ← nu_map_sub ι, ← nu_map_star ι, ← nu_map_mul ι, hp_re_tr]
    simp_rw [hterm, ← Finset.mul_sum]
    calc (τ w₀).re * ∑ j : Fin m, ‖τ₀.toGNS (u₀ j * p₀ - b₀ j)‖ ^ 2
        ≤ (τ w₀).re * (η * (τ₀ p₀).re) := mul_le_mul_of_nonneg_left hb₀_def hw₀_pos.le
      _ = η * ((τ w₀).re * (τ₀ p₀).re) := by ring
      _ = η * (τ (ι p₀)).re := by rw [← hp_re_tr p₀]
  · rw [← hphp_eq, hp_re_tr]
    calc (τ w₀).re * (τ₀ (p₀ * h₀ * p₀)).re
        ≤ (τ w₀).re * (((τ h).re + δ) * (τ₀ p₀).re) :=
          mul_le_mul_of_nonneg_left hp₀_H hw₀_pos.le
      _ = ((τ h).re + δ) * ((τ w₀).re * (τ₀ p₀).re) := by ring
      _ = ((τ h).re + δ) * (τ (ι p₀)).re := by rw [← hp_re_tr p₀]

/-- **Popa's single-projection quantization lemma for diffuse finite tracial injective von
Neumann algebras**: given an injective diffuse von Neumann algebra `M` with a faithful
ultraweak-norm-limit tracial state `τ`, finite unitaries `u : Fin m → M`, a positive element `h`,
and tolerances `δ, η, τ_max > 0`, there exist a nonzero projection `p` with `(τ p).re ≤ τ_max`,
matrix units `e : Fin k → Fin k → M` partitioning `p`, and elements `b j ∈ span {e r s}`
such that `∑ j, ‖u j * p - b j‖_2^2 ≤ η * (τ p).re` and
`(τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re`. -/
theorem exists_quantized_matrix_subalgebra_tracial
    (hM : M.IsInjective) (hno_ab : ∀ q : M, StarProjection.IsAbelianProjection q → q = 0)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hτ_ul : IsUltraweakNormLimit τ)
    {m : ℕ} (u : Fin m → M) (hu : ∀ j, star (u j) * u j = 1 ∧ u j * star (u j) = 1)
    {h : M} (hh : 0 ≤ h) {δ η τ_max : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hτ_max : 0 < τ_max) :
    ∃ (p : M) (k : ℕ) (e : Fin k → Fin k → M) (b : Fin m → M),
      IsStarProjection p ∧ 0 < (τ p).re ∧ (τ p).re ≤ τ_max ∧ 0 < k ∧
      (∀ r s, star (e r s) = e s r) ∧
      (∀ r s t w, e r s * e t w = if s = t then e r w else 0) ∧
      (∑ r : Fin k, e r r = p) ∧
      (∀ j, ∃ coef : Fin k → Fin k → ℂ,
        b j = ∑ r : Fin k, ∑ s : Fin k, coef r s • e r s) ∧
      (∑ j : Fin m, ‖τ.toGNS (u j * p - b j)‖ ^ 2 ≤ η * (τ p).re) ∧
      ((τ (p * h * p)).re ≤ ((τ h).re + δ) * (τ p).re) := by
  have hτ_re_nn : 0 ≤ (τ h).re := (Complex.le_def.mp (map_nonneg τ hh)).1
  obtain ⟨w₀, hw₀, _hw₀0, hw₀_pos, hw₀_cut⟩ :=
    exists_nonzero_upper_spectral_cut hτ hfaith hτ_ul hh (by positivity : 0 < δ / 12)
  have hw₀_ne : (τ w₀).re ≠ 0 := hw₀_pos.ne'
  let hw₀' := isStarProjection_coe hw₀.isStarProjection
  let N₀ := cornerVonNeumannAlgebra M w₀.property hw₀'
  let ι := cornerEmbed M w₀.property hw₀'
  let τ₀ := scaledPullbackState τ ι (inv_nonneg.mpr hw₀_pos.le)
  have hτ₀_tr : τ₀.IsTracialState :=
    isTracialState_scaledPullback_corner hτ hw₀.isStarProjection hw₀_pos
  have hfaith₀ : τ₀.IsFaithful :=
    isFaithful_scaledPullback_corner hfaith w₀.property hw₀' (inv_pos.mpr hw₀_pos)
  have hτ₀_ul : IsUltraweakNormLimit τ₀ :=
    isUltraweakNormLimit_scaledPullback_corner hτ_ul w₀.property hw₀' (inv_nonneg.mpr hw₀_pos.le)
  have hno_ab₀ : ∀ q : N₀, StarProjection.IsAbelianProjection q → q = 0 :=
    no_abelian_corner hno_ab w₀.property hw₀'
  have hN₀_inj : N₀.IsInjective := hM.cornerVonNeumannAlgebra w₀.property hw₀'
  let ψ := centralCompressStarAlgHom hw₀
  let u₀ : Fin m → N₀ := fun j ↦ ψ (u j)
  let h₀ : N₀ := ψ h
  have hh₀ : 0 ≤ h₀ := by
    obtain ⟨r, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hh
    dsimp only [h₀]
    rw [map_mul, map_star]
    exact star_mul_self_nonneg (ψ r)
  have hu₀ : ∀ j, star (u₀ j) * u₀ j = 1 ∧ u₀ j * star (u₀ j) = 1 := fun j ↦
    ⟨by rw [← map_star, ← map_mul, (hu j).1, map_one],
     by rw [← map_star, ← map_mul, (hu j).2, map_one]⟩
  have hτ₀_h₀ : (τ₀ h₀).re ≤ (τ h).re + δ / 12 := by
    change ((((τ w₀).re⁻¹ : ℝ) : ℂ) * τ (ι (ψ h))).re ≤ _
    rw [cornerEmbed_centralCompress hw₀ h, Complex.re_ofReal_mul]
    have hle := hw₀_cut w₀ hw₀ (StarProjection.projLe_refl hw₀.isStarProjection)
    calc (τ w₀).re⁻¹ * (τ (w₀ * h)).re
        ≤ (τ w₀).re⁻¹ * (((τ h).re + δ / 12) * (τ w₀).re) :=
          mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hw₀_pos.le)
      _ = (τ h).re + δ / 12 := by field_simp [hw₀_ne]
  exact transfer_quantized_from_corner w₀ hw₀ hw₀_pos ι
    (fun _ hq ↦ isStarProjection_cornerEmbed hq)
    (fun x ↦ Subtype.ext (mul_liftCornerOp_eq hw₀' x.val).1)
    (fun x ↦ Subtype.ext (mul_liftCornerOp_eq hw₀' x.val).2)
    τ₀ (fun _ ↦ rfl) u₀ (fun j ↦ cornerEmbed_centralCompress hw₀ (u j)) h₀
    (cornerEmbed_centralCompress hw₀ h) hN₀_inj hno_ab₀ hτ₀_tr hfaith₀ hτ₀_ul hu₀ hh₀
    hτ_re_nn hτ₀_h₀ hδ hη hτ_max

end TracialQuantization

end VonNeumannAlgebra
