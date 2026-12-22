module

public import PaperLib.Analysis.OperatorAlgebraClassification.CentralBisection
public import PaperLib.Analysis.OperatorAlgebraClassification.DiffuseHalving
public import PaperLib.Analysis.OperatorAlgebraClassification.FourierPaving

import Mathlib.Data.ZMod.Basic

/-!
# Corner Spectral Paving and Projection Carving Helpers

This module provides helper lemmas for central-corner paving in diffuse finite von Neumann
algebras: Murray–von Neumann equivalence of discrete Fourier projections, corner spectral step
approximation, carving mutually equivalent subprojections via central traces, and Fourier
diagonalization of equal-trace partitions.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section CornerStepHelpers

lemma re_pos_of_isStarProjection_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hfaith : τ.IsFaithful) {p : M} (hp : IsStarProjection p) (hp0 : p ≠ 0) :
    0 < (τ p).re := by
  have hnn := positiveLinearMap_map_proj_nonneg_im_zero τ hp
  refine lt_of_le_of_ne hnn.1 fun h0 ↦ hp0 (hfaith p ?_)
  rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  exact Complex.ext h0.symm hnn.2

lemma projLe_central_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {p c : M}
    (_hp : IsStarProjection p) (hc : StarProjection.IsCentralStarProjection c) :
    StarProjection.ProjLe (c * p) c := by
  rw [StarProjection.projLe_iff]
  calc (c * p) * c = c * (p * c) := by rw [mul_assoc]
    _ = c * (c * p) := by rw [hc.mul_comm p]
    _ = (c * c) * p := by rw [← mul_assoc]
    _ = c * p := by rw [hc.isStarProjection.isIdempotentElem.eq]

lemma trace_central_mul_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {p q w : M} (hw : StarProjection.IsCentralStarProjection w)
    (hpq : StarProjection.MurrayVonNeumannEquiv p q) :
    (τ (w * p)).re = (τ (w * q)).re := by
  obtain ⟨v, hv_star, hv_mul⟩ := StarProjection.murrayVonNeumannEquiv_iff.mp hpq
  have hweq : StarProjection.MurrayVonNeumannEquiv (w * p) (w * q) := by
    refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨w * v, ?_, ?_⟩
    · rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq]
      calc (star v * w) * (w * v)
          = star v * ((w * w) * v) := by simp only [mul_assoc]
        _ = star v * (w * v) := by rw [hw.isStarProjection.isIdempotentElem.eq]
        _ = (star v * w) * v := by rw [← mul_assoc]
        _ = (w * star v) * v := by rw [hw.mul_comm (star v)]
        _ = w * (star v * v) := by rw [mul_assoc]
        _ = w * p := by rw [hv_star]
    · rw [star_mul, hw.isStarProjection.isSelfAdjoint.star_eq]
      calc (w * v) * (star v * w)
          = w * (v * star v) * w := by simp only [mul_assoc]
        _ = w * (q * w) := by rw [hv_mul, mul_assoc]
        _ = w * (w * q) := by rw [hw.mul_comm q]
        _ = (w * w) * q := by rw [← mul_assoc]
        _ = w * q := by rw [hw.isStarProjection.isIdempotentElem.eq]
  exact re_eq_of_murrayVonNeumannEquiv hτ_tr hweq

lemma fourierProj_murrayVonNeumannEquiv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {L : ℕ} [NeZero L]
    (u : ZMod L → ZMod L → M) (hstar : ∀ a b, star (u a b) = u b a)
    (hmul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0) (j k : ZMod L) :
    StarProjection.MurrayVonNeumannEquiv (fourierProj u j) (fourierProj u k) := by
  let w : ZMod L → ZMod L → M := fun j₁ k₁ ↦
    (((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod L, ∑ b : ZMod L,
      zmodChar L (j₁ * a - k₁ * b) • u a b
  have hw_diag : ∀ j₁, w j₁ j₁ = fourierProj u j₁ := fun j₁ ↦ by
    change (((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod L, ∑ b : ZMod L,
      zmodChar L (j₁ * a - j₁ * b) • u a b =
      (((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod L, ∑ b : ZMod L,
        zmodChar L (j₁ * (a - b)) • u a b
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    congr 2; ring
  have hw_star : ∀ j₁ k₁, star (w j₁ k₁) = w k₁ j₁ := fun j₁ k₁ ↦ by
    dsimp only [w]
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
    congr 1
    calc ∑ a : ZMod L, star (∑ b : ZMod L, zmodChar L (j₁ * a - k₁ * b) • u a b)
        = ∑ a : ZMod L, ∑ b : ZMod L, zmodChar L (k₁ * b - j₁ * a) • u b a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [star_smul, zmodChar_star, hstar a b,
            show -(j₁ * a - k₁ * b) = k₁ * b - j₁ * a by ring]
      _ = ∑ b : ZMod L, ∑ a : ZMod L, zmodChar L (k₁ * b - j₁ * a) • u b a := Finset.sum_comm
  have hw_mul : ∀ j₁ k₁ l₁, w j₁ k₁ * w k₁ l₁ = w j₁ l₁ := fun j₁ k₁ l₁ ↦ by
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    dsimp only [w]
    rw [smul_mul_smul_comm, Finset.sum_mul]
    have hinner : ∀ a : ZMod L,
        (∑ b : ZMod L, zmodChar L (j₁ * a - k₁ * b) • u a b) *
          (∑ c : ZMod L, ∑ d : ZMod L, zmodChar L (k₁ * c - l₁ * d) • u c d) =
        ∑ d : ZMod L, ((L : ℂ) * zmodChar L (j₁ * a - l₁ * d)) • u a d := fun a ↦ by
      rw [Finset.sum_mul]
      calc ∑ b : ZMod L, (zmodChar L (j₁ * a - k₁ * b) • u a b) *
              ∑ c : ZMod L, ∑ d : ZMod L, zmodChar L (k₁ * c - l₁ * d) • u c d
          = ∑ b : ZMod L, ∑ d : ZMod L,
              (zmodChar L (j₁ * a - k₁ * b) * zmodChar L (k₁ * b - l₁ * d)) • u a d := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_eq_single b]
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [smul_mul_smul_comm, hmul a b b d]; simp only [↓reduceIte]
            · intro c _ hcb
              rw [Finset.mul_sum]
              exact Finset.sum_eq_zero fun d _ ↦ by
                rw [smul_mul_smul_comm, hmul a b c d]
                simp only [Ne.symm hcb, ↓reduceIte, smul_zero]
            · intro hb; exact absurd (Finset.mem_univ b) hb
        _ = ∑ d : ZMod L, ∑ b : ZMod L, zmodChar L (j₁ * a - l₁ * d) • u a d := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← zmodChar_add]; congr 2; ring
        _ = ∑ d : ZMod L, ((L : ℂ) * zmodChar L (j₁ * a - l₁ * d)) • u a d := by
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [Finset.sum_const, Finset.card_univ, ZMod.card,
              ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp_rw [hinner]
    have hfac : ∑ a : ZMod L, ∑ d : ZMod L, ((L : ℂ) * zmodChar L (j₁ * a - l₁ * d)) • u a d =
        (L : ℂ) • ∑ a : ZMod L, ∑ d : ZMod L, zmodChar L (j₁ * a - l₁ * d) • u a d := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ mul_smul _ _ _
    rw [hfac, smul_smul]
    congr 1; push_cast; field_simp
  refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨w k j, ?_, ?_⟩
  · rw [hw_star k j, hw_mul j k j, hw_diag j]
  · rw [hw_star k j, hw_mul k j k, hw_diag k]

lemma exists_spectral_step_approx_corner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H} {τ : M →ₚ[ℂ] ℂ}
    {e : M} (he : IsStarProjection e) (he_pos : 0 < (τ e).re)
    {x : M} (hx : IsSelfAdjoint x) {η : ℝ} (hη : 0 < η) :
    let x₀ : M := e * x * e
    let y : M := x₀ + ((‖x₀‖ : ℝ) : ℂ) • e
    let C : ℝ := 2 * ‖x₀‖ + 1
    ∃ (m : ℕ) (r : Fin m → M) (μ : Fin m → ℝ),
      0 < m ∧
      (∀ k, IsStarProjection (r k)) ∧
      (∀ i j, i ≠ j → r i * r j = 0) ∧
      (∑ k : Fin m, r k = e) ∧
      (∀ k, 0 ≤ μ k ∧ μ k ≤ C) ∧
      ‖τ.toGNS (y - ∑ k : Fin m, (μ k : ℂ) • r k)‖ < η * Real.sqrt (τ e).re := by
  intro x₀ y C
  have hx₀_sa : IsSelfAdjoint x₀ := by
    change star (e * x * e) = e * x * e
    rw [star_mul, star_mul, he.isSelfAdjoint.star_eq, hx.star_eq, mul_assoc]
  have hx₀_corner : e * x₀ * e = x₀ := by
    dsimp only [x₀]
    rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq, mul_assoc, mul_assoc,
      he.isIdempotentElem.eq, ← mul_assoc]
  have hx₀_right : x₀ * e = x₀ := by
    dsimp only [x₀]; rw [mul_assoc, he.isIdempotentElem.eq]
  have hy_nonneg : 0 ≤ y := by
    have hlo : -(((‖x₀‖ : ℝ) : ℂ) • (1 : M)) ≤ x₀ :=
      neg_norm_smul_one_le_of_isSelfAdjoint hx₀_sa
    have hconj := star_left_conjugate_le_of_le (u := e) hlo
    rw [he.isSelfAdjoint.star_eq, hx₀_corner, mul_neg, neg_mul, mul_smul_comm,
      smul_mul_assoc, mul_one, he.isIdempotentElem.eq] at hconj
    have hsub := sub_nonneg.mpr hconj
    rwa [sub_neg_eq_add] at hsub
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hy_le : y ≤ (C : ℂ) • (1 : M) := by
    have hx₀_le : x₀ ≤ ((‖x₀‖ : ℝ) : ℂ) • (1 : M) :=
      le_norm_smul_one_of_isSelfAdjoint hx₀_sa
    have he_le : ((‖x₀‖ : ℝ) : ℂ) • e ≤ ((‖x₀‖ : ℝ) : ℂ) • (1 : M) :=
      smul_le_smul_of_le (norm_nonneg x₀) (isStarProjection_le_one he)
    have h2x : y ≤ ((2 * ‖x₀‖ : ℝ) : ℂ) • (1 : M) := by
      calc y = x₀ + ((‖x₀‖ : ℝ) : ℂ) • e := rfl
        _ ≤ ((‖x₀‖ : ℝ) : ℂ) • (1 : M) + ((‖x₀‖ : ℝ) : ℂ) • (1 : M) := add_le_add hx₀_le he_le
        _ = ((2 * ‖x₀‖ : ℝ) : ℂ) • (1 : M) := by rw [← add_smul]; push_cast; ring_nf
    exact h2x.trans (smul_le_smul_of_nonneg (by dsimp only [C]; linarith)
      (isStarProjection_nonneg isStarProjection_one_mem))
  have hy_left : e * y = y := by
    have hx₀_left : e * x₀ = x₀ := by
      dsimp only [x₀]; rw [← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq]
    dsimp only [y]; rw [mul_add, hx₀_left, mul_smul_comm, he.isIdempotentElem.eq]
  have hy_right : y * e = y := by
    dsimp only [y]; rw [add_mul, hx₀_right, smul_mul_assoc, he.isIdempotentElem.eq]
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (C / η)
  obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, m = max m₀ 1 := ⟨max m₀ 1, rfl⟩
  have hm_pos : 0 < m := by omega
  have hm_posR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hCm_lt : C / (m : ℝ) < η := by
    have h1 : C / η < (m : ℝ) := hm₀.trans_le (Nat.cast_le.mpr (hm_eq ▸ le_max_left _ _))
    rw [div_lt_iff₀ hη] at h1
    rw [div_lt_iff₀ hm_posR]; linarith
  let P : ℕ → M := fun k ↦ if k = 0 then e else spectralProjGt y hy_nonneg ((k : ℝ) * C / m)
  have hPp : ∀ k, IsStarProjection (P k) := fun k ↦ by
    by_cases hk : k = 0
    · simp [P, hk, he]
    · simp [P, hk, isStarProjection_spectralProjGt]
  have hP_anti : ∀ k, StarProjection.ProjLe (P (k + 1)) (P k) := fun k ↦ by
    by_cases hk : k = 0
    · subst hk
      simp only [P, Nat.succ_ne_zero, ↓reduceIte]
      have ht1 : (0 : ℝ) < (((0 + 1 : ℕ) : ℝ) * C / m) := by positivity
      exact spectralProjGt_projLe_of_corner he hy_nonneg hy_left ht1
    · simp only [P, Nat.succ_ne_zero, ↓reduceIte, hk]
      refine projLe_spectralProjGt hy_nonneg ?_
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle hC_pos.le) hm_posR.le
  have hP_le : ∀ {a b : ℕ}, a ≤ b → StarProjection.ProjLe (P b) (P a) := by
    intro a b hab
    induction hab with
    | refl => exact StarProjection.projLe_refl (hPp a)
    | @step b _ ih => exact projLe_trans (hP_anti b) ih
  have hPm : P m = 0 := by
    have hm_ne : m ≠ 0 := hm_pos.ne'
    have hCm : (m : ℝ) * C / m = C := mul_div_cancel_left₀ C hm_posR.ne'
    simp only [P, hm_ne, ↓reduceIte, hCm]
    exact spectralProjGt_eq_zero_of_le hy_nonneg hy_le
  let r : Fin m → M := fun k ↦ P k.val - P (k.val + 1)
  have hrp : ∀ k, IsStarProjection (r k) := fun k ↦
    projLe_isStarProjection_sub (hPp k.val) (hPp (k.val + 1)) (hP_anti k.val)
  have hro : ∀ i j : Fin m, i ≠ j → r i * r j = 0 := by
    have hlt : ∀ i j : Fin m, i.val < j.val → r i * r j = 0 := fun i j hij ↦ by
      have h1 := hP_le hij
      have h2 := hP_le (Nat.le_succ_of_le hij)
      have h1' := hP_le hij.le
      have h2' := hP_le (Nat.le_succ_of_le hij.le)
      dsimp only [r]
      rw [sub_mul, mul_sub, mul_sub, h1'.mul_eq_right (hPp j.val) (hPp i.val),
        h2'.mul_eq_right (hPp (j.val +
            1)) (hPp i.val), h1.mul_eq_right (hPp j.val) (hPp (i.val + 1)),
        h2.mul_eq_right (hPp (j.val + 1)) (hPp (i.val + 1))]
      abel
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · exact StarProjection.mul_eq_zero_symm_of_isStarProjection (hrp j) (hrp i) (hlt j i h)
  have hrsum : ∑ k : Fin m, r k = e := by
    rw [show (∑ k : Fin m, r k) = ∑ k ∈ Finset.range m, (P k - P (k + 1)) from
      Fin.sum_univ_eq_sum_range (fun k ↦ P k - P (k + 1)) m]
    have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (P k - P (k + 1)) = P 0 - P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; abel
    rw [htel m, hPm, sub_zero]; simp [P]
  let μ : Fin m → ℝ := fun k ↦ (k.val : ℝ) * C / (m : ℝ)
  set z : M := ∑ k : Fin m, (μ k : ℂ) • r k
  have hz_abel : z = (((C / m : ℝ) : ℂ) •
      ∑ k ∈ Finset.Ico 1 m, spectralProjGt y hy_nonneg ((k : ℝ) * C / m)) := by
    have h1 : z = (((C / m : ℝ) : ℂ) • ∑ k ∈ Finset.range m, (k : ℂ) • (P k - P (k + 1))) := by
      dsimp only [z, r, μ]
      rw [Fin.sum_univ_eq_sum_range
        (fun k ↦ (((k : ℝ) * C / (m : ℝ) : ℝ) : ℂ) • (P k - P (k + 1))) m, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (((k : ℝ) * C / (m : ℝ) : ℝ) : ℂ) = (((C / m : ℝ) : ℂ) * (k : ℂ)) by
        push_cast; ring, mul_smul]
    have htel2 : ∀ n : ℕ, ∑ k ∈ Finset.range n, (k : ℂ) • (P k - P (k + 1)) =
        (∑ k ∈ Finset.Ico 1 n, P k) - ((n - 1 : ℕ) : ℂ) • P n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        cases n with
        | zero => simp
        | succ n =>
          rw [Finset.sum_range_succ, ih]
          have hico : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp)]
          simp only [Nat.add_sub_cancel, smul_sub]
          rw [show ((n + 1 : ℕ) : ℂ) = (n : ℂ) + 1 by push_cast; rfl, add_smul, one_smul]; abel
    rw [h1, htel2 m, hPm, smul_zero, sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    simp [P, hk0]
  have hyz_norm : ‖τ.toGNS (y - z)‖ < η * Real.sqrt (τ e).re := by
    obtain ⟨hlo, hhi⟩ := spectral_sandwich hy_nonneg hC_pos hy_le hm_pos
    rw [← hz_abel] at hlo
    have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_insert (by simp), smul_add, ← hz_abel] at hhi
    have h0_le : 0 ≤ y - z := sub_nonneg.mpr hlo
    have hcm_nnR : 0 ≤ C / (m : ℝ) := div_nonneg hC_pos.le hm_posR.le
    have hhi_le : y - z ≤ ((C / m : ℝ) : ℂ) • (1 : M) := by
      have hp0 : (((C / m : ℝ) : ℂ) • spectralProjGt y hy_nonneg ((0 : ℕ) * C / m)) ≤
          ((C / m : ℝ) : ℂ) • (1 : M) :=
        smul_le_smul_of_le hcm_nnR
          (isStarProjection_le_one (isStarProjection_spectralProjGt _ _ _))
      exact sub_le_iff_le_add.mpr (hhi.trans (add_le_add_left hp0 z))
    have hnorm_yz : ‖y - z‖ ≤ C / m := by
      refine norm_le_of_neg_smul_le_of_le_smul h0_le.isSelfAdjoint hcm_nnR ?_ hhi_le
      have hcm_nn : (0 : ℂ) ≤ ((C / m : ℝ) : ℂ) :=
        Complex.nonneg_iff.mpr ⟨by simp [hcm_nnR], rfl⟩
      have hneg : -(((C / m : ℝ) : ℂ) • (1 : M)) ≤ 0 :=
        neg_nonpos.mpr (smul_nonneg hcm_nn (isStarProjection_nonneg isStarProjection_one_mem))
      exact hneg.trans h0_le
    have hze : z * e = z := by
      dsimp only [z]; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : StarProjection.ProjLe (r k) e := by
        rw [← hrsum]
        exact projLe_finset_sum (fun a _ ↦ hrp a) (fun a _ b _ hab ↦ hro a b hab)
          (Finset.mem_univ k)
      rw [smul_mul_assoc, hle.mul_eq]
    have hyze : (y - z) * e = y - z := by rw [sub_mul, hy_right, hze]
    have he_norm : ‖τ.toGNS e‖ = Real.sqrt (τ e).re := by
      rw [← Real.sqrt_sq (norm_nonneg (τ.toGNS e)), norm_toGNS_proj_sq τ he]
    calc ‖τ.toGNS (y - z)‖ = ‖τ.toGNS ((y - z) * e)‖ := by rw [hyze]
      _ ≤ ‖y - z‖ * ‖τ.toGNS e‖ := norm_toGNS_mul_le_left τ (y - z) e
      _ ≤ (C / m) * Real.sqrt (τ e).re := by
          rw [he_norm]; exact mul_le_mul_of_nonneg_right hnorm_yz (Real.sqrt_nonneg _)
      _ < η * Real.sqrt (τ e).re := mul_lt_mul_of_pos_right hCm_lt (Real.sqrt_pos.mpr he_pos)
  refine ⟨m, r, μ, hm_pos, hrp, hro, hrsum, fun k ↦ ⟨?_, ?_⟩, hyz_norm⟩
  · dsimp only [μ]; positivity
  · dsimp only [μ]
    rw [div_le_iff₀ hm_posR, mul_comm C]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt k.isLt)) hC_pos.le

lemma fourier_paving_of_step_approx_corner {A : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ}
    (hτ_comm : ∀ a b : A, τ (a * b) = τ (b * a))
    {e x y z' : A} (he : IsStarProjection e) (ht_pos : 0 < (τ e).re)
    (hτe_eq : τ e = ((τ e).re : ℂ)) (α₀ : ℂ) (hy_def : y = e * x * e + α₀ • e)
    (hy_left : e * y = y) (hy_right : y * e = y)
    (hz'_left : e * z' = z') (hz'_right : z' * e = z')
    {L : ℕ} [NeZero L] {q : ZMod L → A}
    (hqp : ∀ j, IsStarProjection (q j)) (hqo : ∀ j k, j ≠ k → q j * q k = 0)
    (hqsum : ∑ j : ZMod L, q j = e)
    (hq_z' : ∀ j : ZMod L, q j * z' * q j = (τ z' / τ e) • q j) :
    ∑ j : ZMod L, ‖τ.toGNS (q j * x * q j - (τ (e * x * e) / τ e) • q j)‖ ^ 2 ≤
      4 * ‖τ.toGNS (y - z')‖ ^ 2 := by
  set t : ℝ := (τ e).re
  have hτe_ne : τ e ≠ 0 := by rw [hτe_eq]; exact Complex.ofReal_ne_zero.mpr ht_pos.ne'
  set β : ℂ := τ z' / τ e
  set α : ℂ := τ y / τ e
  have hqe_all : ∀ j : ZMod L, q j * e = q j := fun j ↦ by
    rw [← hqsum, Finset.mul_sum, Finset.sum_eq_single j]
    · exact (hqp j).isIdempotentElem.eq
    · intro k _ hkj; exact hqo j k hkj.symm
    · intro h; exact absurd (Finset.mem_univ j) h
  have heq_all : ∀ j : ZMod L, e * q j = q j := fun j ↦ by
    have h := congrArg star (hqe_all j)
    rwa [star_mul, he.isSelfAdjoint.star_eq, (hqp j).isSelfAdjoint.star_eq] at h
  have hqx_eq_qy : ∀ j : ZMod L,
      q j * x * q j - (τ (e * x * e) / τ e) • q j =
        q j * y * q j - α • q j := fun j ↦ by
    have hqe : q j * e = q j := hqe_all j
    have heq : e * q j = q j := heq_all j
    have hqx : q j * x * q j = q j * (e * x * e) * q j := by
      calc q j * x * q j = (q j * e) * x * (e * q j) := by rw [hqe, heq]
        _ = q j * (e * x * e) * q j := by simp only [mul_assoc]
    have hqy : q j * y * q j = q j * (e * x * e) * q j + α₀ • q j := by
      rw [hy_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hqe, (hqp j).isIdempotentElem.eq]
    have hτy : α = τ (e * x * e) / τ e + α₀ := by
      dsimp only [α]; rw [hy_def, map_add, map_smul, smul_eq_mul, add_div,
        mul_div_cancel_right₀ _ hτe_ne]
    rw [hqx, hqy, hτy, add_smul]; abel
  have hαβ : ‖β - α‖ * Real.sqrt t ≤ ‖τ.toGNS (y - z')‖ := by
    have hye_z'e : e * (z' - y) = z' - y := by rw [mul_sub, hz'_left, hy_left]
    have hcs : ‖τ (z' - y)‖ ≤ Real.sqrt t * ‖τ.toGNS (y - z')‖ := by
      have h1 : star e * (z' - y) = z' - y := by rw [he.isSelfAdjoint.star_eq, hye_z'e]
      have h2 : ‖τ.toGNS e‖ = Real.sqrt t := by
        rw [← Real.sqrt_sq (norm_nonneg _), norm_toGNS_proj_sq τ he]
      have h3 : ‖τ.toGNS (z' - y)‖ = ‖τ.toGNS (y - z')‖ := by
        rw [show z' - y = -(y - z') by abel, map_neg, norm_neg]
      have hle := norm_apply_star_mul_le τ e (z' - y)
      rwa [h1, h2, h3] at hle
    have hdiff : β - α = τ (z' - y) / τ e := by dsimp only [β, α]; rw [map_sub, sub_div]
    rw [hdiff, norm_div, hτe_eq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have hsqrt_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hdiv : ‖τ (z' - y)‖ / t * Real.sqrt t = ‖τ (z' - y)‖ / Real.sqrt t := by
      field_simp [ht_pos.ne', hsqrt_ne]
      rw [Real.sq_sqrt ht_pos.le]
    rw [hdiv, div_le_iff₀ (Real.sqrt_pos.mpr ht_pos), mul_comm]
    exact hcs
  have hterm_le : ∀ j : ZMod L,
      ‖τ.toGNS (q j * y * q j - α • q j)‖ ^ 2 ≤
        2 * ‖τ.toGNS (q j * (y - z') * q j)‖ ^ 2 + 2 * ‖β - α‖ ^ 2 * (τ (q j)).re := fun j ↦ by
    have hsplit : q j * y * q j - α • q j = q j * (y - z') * q j + (β - α) • q j := by
      rw [mul_sub, sub_mul, hq_z' j, sub_smul]; abel
    rw [hsplit, map_add, map_smul]
    have h1 : ‖τ.toGNS (q j * (y - z') * q j) + (β - α) • τ.toGNS (q j)‖ ^ 2 ≤
        2 * ‖τ.toGNS (q j * (y - z') * q j)‖ ^ 2 + 2 * ‖(β - α) • τ.toGNS (q j)‖ ^ 2 := by
      have htr := norm_add_le (τ.toGNS (q j * (y - z') * q j)) ((β - α) • τ.toGNS (q j))
      nlinarith [norm_nonneg (τ.toGNS (q j * (y - z') * q j) + (β - α) • τ.toGNS (q j)),
        norm_nonneg (τ.toGNS (q j * (y - z') * q j)), norm_nonneg ((β - α) • τ.toGNS (q j)),
        sq_nonneg (‖τ.toGNS (q j * (y - z') * q j)‖ - ‖(β - α) • τ.toGNS (q j)‖)]
    rw [norm_smul, mul_pow, norm_toGNS_proj_sq τ (hqp j), ← mul_assoc 2] at h1
    exact h1
  have hpinch : ∑ j : ZMod L, ‖τ.toGNS (q j * (y - z') * q j)‖ ^ 2 ≤
      ‖τ.toGNS (y - z')‖ ^ 2 := by
    have h1 := norm_toGNS_pinch_le_comm hτ_comm Finset.univ q (fun j _ ↦ hqp j)
      (fun j _ k _ hjk ↦ hqo j k hjk) (y - z')
    rw [hqsum] at h1
    have hze : e * (y - z') * e = y - z' := by
      rw [mul_sub, sub_mul, hy_left, hy_right, hz'_left, hz'_right]
    rwa [hze] at h1
  have hq_re_sum : ∑ j : ZMod L, (τ (q j)).re = t := by
    rw [← Complex.re_sum, ← map_sum, hqsum]
  have hαβ_sq : ‖β - α‖ ^ 2 * t ≤ ‖τ.toGNS (y - z')‖ ^ 2 := by
    have h1 : (‖β - α‖ * Real.sqrt t) ^ 2 ≤ ‖τ.toGNS (y - z')‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hαβ 2
    rwa [mul_pow, Real.sq_sqrt ht_pos.le] at h1
  calc ∑ j : ZMod L, ‖τ.toGNS (q j * x * q j - (τ (e * x * e) / τ e) • q j)‖ ^ 2
      = ∑ j : ZMod L, ‖τ.toGNS (q j * y * q j - α • q j)‖ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hqx_eq_qy j]
    _ ≤ ∑ j : ZMod L,
          (2 * ‖τ.toGNS (q j * (y - z') * q j)‖ ^ 2 + 2 * ‖β - α‖ ^ 2 * (τ (q j)).re) :=
        Finset.sum_le_sum fun j _ ↦ hterm_le j
    _ = 2 * (∑ j : ZMod L, ‖τ.toGNS (q j * (y - z') * q j)‖ ^ 2) +
          2 * ‖β - α‖ ^ 2 * (∑ j : ZMod L, (τ (q j)).re) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ 2 * ‖τ.toGNS (y - z')‖ ^ 2 + 2 * ‖τ.toGNS (y - z')‖ ^ 2 := by
        rw [hq_re_sum]; linarith
    _ = 4 * ‖τ.toGNS (y - z')‖ ^ 2 := by ring

lemma carve_equiv_subproj_from_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState) (hfaith : τ.IsFaithful)
    {c e u₀ : M} (hc : StarProjection.IsCentralStarProjection c)
    (he : IsStarProjection e) (hu₀ : IsStarProjection u₀)
    (hec : StarProjection.ProjLe e c) (hu₀c : StarProjection.ProjLe u₀ c) (n : ℕ)
    (hle : ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w c →
      (n : ℝ) * (τ (w * u₀)).re ≤ (τ (w * e)).re) :
    ∃ f : Fin n → M,
      (∀ i, IsStarProjection (f i)) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ i, StarProjection.ProjLe (f i) e) ∧
      (∀ i, StarProjection.MurrayVonNeumannEquiv (f i) u₀) := by
  induction n with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ n ih =>
    have hle_n : ∀ w : M, StarProjection.IsCentralStarProjection w → StarProjection.ProjLe w c →
        (n : ℝ) * (τ (w * u₀)).re ≤ (τ (w * e)).re := fun w hw hwc ↦ by
      have hu₀_nn : 0 ≤ (τ (w * u₀)).re :=
        (positiveLinearMap_map_proj_nonneg_im_zero τ
          (isStarProjection_mul_central' hw hu₀)).1
      have h1 : (n : ℝ) * (τ (w * u₀)).re ≤ ((n + 1 : ℕ) : ℝ) * (τ (w * u₀)).re :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hu₀_nn
      exact h1.trans (hle w hw hwc)
    obtain ⟨f, hfp, hfo, hfle, hfeq⟩ := ih hle_n
    set S : M := ∑ i : Fin n, f i
    have hSp : IsStarProjection S :=
      isStarProjection_finset_sum Finset.univ f (fun i _ ↦ hfp i) (fun i _ j _ hij ↦ hfo i j hij)
    have hSle : StarProjection.ProjLe S e := by
      rw [StarProjection.projLe_iff]; dsimp only [S]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ (hfle i).mul_eq
    set e' : M := e - S
    have he'p : IsStarProjection e' := projLe_isStarProjection_sub he hSp hSle
    have htrace_sub : ∀ w : M, StarProjection.IsCentralStarProjection w →
        StarProjection.ProjLe w c → (τ (w * u₀)).re ≤ (τ (w * e')).re := fun w hw hwc ↦ by
      have hS_τ : (τ (w * S)).re = (n : ℝ) * (τ (w * u₀)).re := by
        dsimp only [S]
        rw [Finset.mul_sum, map_sum, Complex.re_sum]
        have hterm : ∀ i : Fin n, (τ (w * f i)).re = (τ (w * u₀)).re := fun i ↦
          trace_central_mul_equiv hτ_tr hw (hfeq i)
        simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [e']
      rw [mul_sub, map_sub, Complex.sub_re, hS_τ]
      have h1 := hle w hw hwc
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at h1
      linarith
    have hsub := murrayVonNeumannSubequiv_of_central_trace_le hτ_tr hfaith hc hu₀ he'p htrace_sub
    have hcu₀ : c * u₀ = u₀ := hu₀c.mul_eq_right hu₀ hc.isStarProjection
    have hce' : c * e' = e' := by
      have hSe : StarProjection.ProjLe S c := projLe_trans hSle hec
      rw [mul_sub, hec.mul_eq_right he hc.isStarProjection,
        hSe.mul_eq_right hSp hc.isStarProjection]
    rw [hcu₀, hce'] at hsub
    obtain ⟨g, hgp, hgle', hgeq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    have hge' : StarProjection.ProjLe e' e := by
      rw [StarProjection.projLe_iff]; dsimp only [e']
      rw [sub_mul, he.isIdempotentElem.eq, hSle.mul_eq]
    have hgle : StarProjection.ProjLe g e := projLe_trans hgle' hge'
    have hgS : g * S = 0 := by
      calc g * S = (g * e') * S := by rw [hgle'.mul_eq]
        _ = g * (e' * S) := by rw [mul_assoc]
        _ = 0 := by
            have he'S : e' * S = 0 := by
              dsimp only [e']
              rw [sub_mul, hSle.mul_eq_right hSp he, hSp.isIdempotentElem.eq, sub_self]
            rw [he'S, mul_zero]
    have hgf : ∀ i : Fin n, g * f i = 0 := fun i ↦ by
      have hfi_S : StarProjection.ProjLe (f i) S := by
        dsimp only [S]
        exact projLe_finset_sum (fun j _ ↦ hfp j) (fun a _ b _ hab ↦ hfo a b hab)
          (Finset.mem_univ i)
      calc g * f i = g * (S * f i) := by rw [hfi_S.mul_eq_right (hfp i) hSp]
        _ = (g * S) * f i := by rw [← mul_assoc]
        _ = 0 := by rw [hgS, zero_mul]
    have hfg : ∀ i : Fin n, f i * g = 0 := fun i ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection hgp (hfp i) (hgf i)
    refine ⟨Fin.snoc f g, ?_, ?_, ?_, ?_⟩
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hgp
      · simpa using hfp j
    · intro i₁ i₂ hne
      refine Fin.lastCases (fun i₂' hne' ↦ ?_) (fun j₁ i₂' hne' ↦ ?_) i₁ i₂ hne
      · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j₂ _ ↦ ?_) i₂' hne'
        simpa using hgf j₂
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j₂ hne₂ ↦ ?_) i₂' hne'
        · simpa using hfg j₁
        · have hj : j₁ ≠ j₂ := fun h' ↦ hne₂ (by rw [h'])
          simpa using hfo j₁ j₂ hj
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hgle
      · simpa using hfle j
    · intro i; refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hgeq.symm
      · simpa using hfeq j

lemma fourier_proj_from_equiv_partition_tracial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {e : M} (he : IsStarProjection e) (he_pos : 0 < (τ e).re)
    {L : ℕ} [NeZero L]
    {pF : Fin L → M} (hpFp : ∀ a, IsStarProjection (pF a))
    (hpFo : ∀ a b, a ≠ b → pF a * pF b = 0)
    (hpFeq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (pF a) (pF b))
    (hpFsum : ∑ a : Fin L, pF a = e) (coeff : Fin L → ℂ) :
    ∃ q : ZMod L → M,
      (∀ j, IsStarProjection (q j)) ∧
      (∀ j k, j ≠ k → q j * q k = 0) ∧
      (∀ j k, StarProjection.MurrayVonNeumannEquiv (q j) (q k)) ∧
      (∑ j : ZMod L, q j = e) ∧
      (∀ j : ZMod L,
        q j * (∑ a : Fin L, coeff a • pF a) * q j =
          (τ (∑ a : Fin L, coeff a • pF a) / τ e) • q j) := by
  have hτe_eq : τ e = ((τ e).re : ℂ) := by
    have h := (positiveLinearMap_map_proj_nonneg_im_zero τ he).2
    exact Complex.ext rfl h
  have hτe_ne : τ e ≠ 0 := by rw [hτe_eq]; exact Complex.ofReal_ne_zero.mpr he_pos.ne'
  let eqZ : ZMod L ≃ Fin L := (ZMod.finEquiv L).toEquiv.symm
  let p : ZMod L → M := fun a ↦ pF (eqZ a)
  have hpp : ∀ a, IsStarProjection (p a) := fun a ↦ hpFp (eqZ a)
  have hpo : ∀ a b, a ≠ b → p a * p b = 0 := fun a b hab ↦
    hpFo (eqZ a) (eqZ b) (fun h ↦ hab (eqZ.injective h))
  have hpeq : ∀ a, StarProjection.MurrayVonNeumannEquiv (p a) (p 0) := fun a ↦
    hpFeq (eqZ a) (eqZ 0)
  have hpsum : ∑ a : ZMod L, p a = e := (Equiv.sum_comp eqZ pF).trans hpFsum
  obtain ⟨u, hu_diag, hu_star, hu_mul⟩ :=
    exists_matrixUnits_of_equiv_proj (0 : ZMod L) p hpp hpo hpeq
  let q : ZMod L → M := fourierProj u
  have hqp : ∀ j, IsStarProjection (q j) := fun j ↦
    fourierProj_isStarProjection u hu_star hu_mul j
  have hqo : ∀ j k, j ≠ k → q j * q k = 0 := fun j k hjk ↦ by
    dsimp only [q]; rw [fourierProj_mul u hu_mul j k]; simp only [hjk, ↓reduceIte]
  have hqeq : ∀ j k, StarProjection.MurrayVonNeumannEquiv (q j) (q k) := fun j k ↦
    fourierProj_murrayVonNeumannEquiv u hu_star hu_mul j k
  have hqsum : ∑ j : ZMod L, q j = e := by
    dsimp only [q]; rw [sum_fourierProj u]; simp_rw [hu_diag]; exact hpsum
  have hτp : ∀ a : ZMod L, τ (p a) = (((L : ℝ)⁻¹ : ℝ) : ℂ) * τ e := fun a ↦ by
    have hre : ∀ b : ZMod L, τ (p b) = τ (p a) := fun b ↦ by
      have h1 := re_eq_of_murrayVonNeumannEquiv hτ_tr (hpFeq (eqZ b) (eqZ a))
      have him1 := (positiveLinearMap_map_proj_nonneg_im_zero τ (hpp b)).2
      have him2 := (positiveLinearMap_map_proj_nonneg_im_zero τ (hpp a)).2
      exact Complex.ext h1 (him1.trans him2.symm)
    have hsum_τ : τ e = (L : ℂ) * τ (p a) := by
      rw [← hpsum, map_sum, Finset.sum_congr rfl fun b _ ↦ hre b, Finset.sum_const,
        Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [hsum_τ, ← mul_assoc]
    have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
    rw [show (((L : ℝ)⁻¹ : ℝ) : ℂ) * (L : ℂ) = 1 from by push_cast; exact inv_mul_cancel₀ hL_ne,
      one_mul]
  have hq_z' : ∀ j : ZMod L,
      q j * (∑ a : Fin L, coeff a • pF a) * q j =
        (τ (∑ a : Fin L, coeff a • pF a) / τ e) • q j := fun j ↦ by
    have hz'_zmod : ∑ a : Fin L, coeff a • pF a = ∑ a : ZMod L, coeff (eqZ a) • u a a := by
      rw [← Equiv.sum_comp eqZ (fun a ↦ coeff a • pF a)]
      refine Finset.sum_congr rfl fun a _ ↦ by rw [hu_diag a]
    have hβ_eq : τ (∑ a : Fin L, coeff a • pF a) / τ e =
        (((L : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod L, coeff (eqZ a) := by
      rw [hz'_zmod, map_sum]
      have hterm : ∀ a : ZMod L, τ (coeff (eqZ a) • u a a) =
          coeff (eqZ a) * ((((L : ℝ)⁻¹ : ℝ) : ℂ) * τ e) := fun a ↦ by
        rw [map_smul, smul_eq_mul, hu_diag a, hτp a]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← mul_assoc, mul_div_cancel_right₀ _ hτe_ne, mul_comm]
    rw [hβ_eq, hz'_zmod, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a : ZMod L, q j * (coeff (eqZ a) • u a a) * q j
        = ∑ a : ZMod L, (coeff (eqZ a) * (((L : ℝ)⁻¹ : ℝ) : ℂ)) • q j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, fourierProj_diag_conj u hu_mul j a, smul_smul]
      _ = ((((L : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod L, coeff (eqZ a)) • q j := by
          rw [← Finset.sum_smul, ← Finset.sum_mul, mul_comm]
  exact ⟨q, hqp, hqo, hqeq, hqsum, hq_z'⟩

lemma equiv_partition_central_trace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M : VonNeumannAlgebra H}
    {τ : M →ₚ[ℂ] ℂ} (hτ_tr : τ.IsTracialState)
    {c : M} (_hc : StarProjection.IsCentralStarProjection c)
    {N : ℕ} [NeZero N] {q : ZMod N → M}
    (hqeq : ∀ a b, StarProjection.MurrayVonNeumannEquiv (q a) (q b))
    (hqsum : ∑ a : ZMod N, q a = c)
    {w : M} (hw : StarProjection.IsCentralStarProjection w) (hwc : StarProjection.ProjLe w c)
    (a : ZMod N) :
    (τ (w * q a)).re = (N : ℝ)⁻¹ * (τ w).re := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  have hweq : ∀ b : ZMod N, (τ (w * q b)).re = (τ (w * q a)).re := fun b ↦
    trace_central_mul_equiv hτ_tr hw (hqeq b a)
  have hsum : (τ w).re = (N : ℝ) * (τ (w * q a)).re := by
    calc (τ w).re = (τ (w * c)).re := by rw [hwc.mul_eq]
      _ = ∑ b : ZMod N, (τ (w * q b)).re := by
          rw [← hqsum, Finset.mul_sum, map_sum, Complex.re_sum]
      _ = (N : ℝ) * (τ (w * q a)).re := by
          simp_rw [hweq, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  rw [hsum, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul]

end CornerStepHelpers

end VonNeumannAlgebra
