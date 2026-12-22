module

public import PaperLib.Analysis.OperatorAlgebraClassification.ProjectionPartition

import Mathlib.Data.ZMod.Basic

/-!
# Fourier Matrix-Unit Paving in Type $\mathrm{II}_1$ Factors

This module constructs discrete Fourier projections from matrix units on $\mathbb{Z}/L\mathbb{Z}$
and proves single-element and simultaneous within-block equal-trace paving for self-adjoint
families in a concrete Type $\mathrm{II}_1$ factor.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder ENNReal NNReal

namespace VonNeumannAlgebra

section FourierPaving

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Discrete Fourier projections built from a system of matrix units `u : ZMod L → ZMod L → M`. -/
noncomputable def fourierProj {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → M)
    (j : ZMod L) : M :=
  (((L : ℝ)⁻¹ : ℝ) : ℂ) • ∑ a : ZMod L, ∑ b : ZMod L,
    zmodChar L (j * (a - b)) • u a b

lemma fourierProj_mul {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → M)
    (hmul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0) (j k : ZMod L) :
    fourierProj u j * fourierProj u k = if j = k then fourierProj u j else 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  dsimp only [fourierProj]
  rw [smul_mul_smul_comm, Finset.sum_mul]
  have hinner : ∀ a : ZMod L,
      (∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b) *
        (∑ c : ZMod L, ∑ d : ZMod L, zmodChar L (k * (c - d)) • u c d) =
      ∑ d : ZMod L,
        ((∑ b : ZMod L, zmodChar L (b * (k - j))) *
          zmodChar L (j * a - k * d)) • u a d := fun a ↦ by
    rw [Finset.sum_mul]
    calc ∑ b : ZMod L, (zmodChar L (j * (a - b)) • u a b) *
            ∑ c : ZMod L, ∑ d : ZMod L, zmodChar L (k * (c - d)) • u c d
        = ∑ b : ZMod L, ∑ d : ZMod L,
            (zmodChar L (j * (a - b)) * zmodChar L (k * (b - d))) • u a d := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_eq_single b]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [smul_mul_smul_comm, hmul a b b d]
            simp only [↓reduceIte]
          · intro c _ hcb
            rw [Finset.mul_sum]
            exact Finset.sum_eq_zero fun d _ ↦ by
              rw [smul_mul_smul_comm, hmul a b c d]
              simp only [Ne.symm hcb, ↓reduceIte, smul_zero]
          · intro hb; exact absurd (Finset.mem_univ b) hb
      _ = ∑ d : ZMod L, ∑ b : ZMod L,
            (zmodChar L (j * (a - b)) * zmodChar L (k * (b - d))) • u a d := Finset.sum_comm
      _ = ∑ d : ZMod L,
            ((∑ b : ZMod L, zmodChar L (b * (k - j))) *
              zmodChar L (j * a - k * d)) • u a d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_smul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← zmodChar_add, ← zmodChar_add]
          congr 2; ring
  simp_rw [hinner, sum_zmodChar_mul]
  by_cases hjk : j = k
  · subst hjk
    simp only [sub_self, ↓reduceIte, ← mul_sub]
    have hfactor : ∑ a : ZMod L, ∑ d : ZMod L,
        ((L : ℂ) * zmodChar L (j * (a - d))) • u a d =
        (L : ℂ) • ∑ a : ZMod L, ∑ d : ZMod L, zmodChar L (j * (a - d)) • u a d := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ mul_smul _ _ _
    rw [hfactor, smul_smul]
    congr 1
    push_cast
    field_simp
  · have hkj : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
    simp [hjk, hkj]

lemma fourierProj_isStarProjection {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → M)
    (hstar : ∀ a b, star (u a b) = u b a)
    (hmul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0) (j : ZMod L) :
    IsStarProjection (fourierProj u j) := by
  refine ⟨?_, ?_⟩
  · change fourierProj u j * fourierProj u j = fourierProj u j
    rw [fourierProj_mul u hmul j j]
    simp only [↓reduceIte]
  · change star (fourierProj u j) = fourierProj u j
    dsimp only [fourierProj]
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, star_sum]
    congr 1
    calc ∑ a : ZMod L, star (∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b)
        = ∑ a : ZMod L, ∑ b : ZMod L, zmodChar L (j * (b - a)) • u b a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [star_sum]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [star_smul, zmodChar_star, hstar a b, show -(j * (a - b)) = j * (b - a) by ring]
      _ = ∑ b : ZMod L, ∑ a : ZMod L, zmodChar L (j * (b - a)) • u b a := Finset.sum_comm

lemma sum_fourierProj {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → M) :
    ∑ j : ZMod L, fourierProj u j = ∑ a : ZMod L, u a a := by
  have hL_ne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  dsimp only [fourierProj]
  rw [← Finset.smul_sum]
  have hswap : ∑ j : ZMod L, ∑ a : ZMod L, ∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b =
      ∑ a : ZMod L, ∑ b : ZMod L, (∑ j : ZMod L, zmodChar L (j * (a - b))) • u a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ by rw [Finset.sum_smul]
  rw [hswap]
  have hsimp : ∑ a : ZMod L, ∑ b : ZMod L, (∑ j : ZMod L, zmodChar L (j * (a - b))) • u a b =
      (L : ℂ) • ∑ a : ZMod L, u a a := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · rw [sub_self, sum_zmodChar_mul]
      simp only [↓reduceIte]
    · intro b _ hba
      rw [sum_zmodChar_mul]
      simp only [sub_ne_zero.mpr hba.symm, ↓reduceIte, zero_smul]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  rw [hsimp, smul_smul]
  have h1 : (((L : ℝ)⁻¹ : ℝ) : ℂ) * (L : ℂ) = 1 := by push_cast; exact inv_mul_cancel₀ hL_ne
  rw [h1, one_smul]

lemma fourierProj_diag_conj {L : ℕ} [NeZero L] (u : ZMod L → ZMod L → M)
    (hmul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0) (j c : ZMod L) :
    fourierProj u j * u c c * fourierProj u j = (((L : ℝ)⁻¹ : ℝ) : ℂ) • fourierProj u j := by
  dsimp only [fourierProj]
  rw [smul_mul_assoc, Finset.sum_mul]
  have hleft : ∑ a : ZMod L, (∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b) * u c c =
      ∑ a : ZMod L, zmodChar L (j * (a - c)) • u a c := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_eq_single c]
    · rw [smul_mul_assoc, hmul a c c c]
      simp only [↓reduceIte]
    · intro b _ hbc
      rw [smul_mul_assoc, hmul a b c c]
      simp only [hbc, ↓reduceIte, smul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hleft, smul_mul_smul_comm]
  have hright : (∑ a : ZMod L, zmodChar L (j * (a - c)) • u a c) *
      (∑ d : ZMod L, ∑ b : ZMod L, zmodChar L (j * (d - b)) • u d b) =
      ∑ a : ZMod L, ∑ b : ZMod L, zmodChar L (j * (a - b)) • u a b := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [smul_mul_smul_comm, hmul a c c b]
      simp only [↓reduceIte]
      rw [← zmodChar_add]
      congr 2; ring
    · intro d _ hdc
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun b _ ↦ by
        rw [smul_mul_smul_comm, hmul a c d b]
        simp only [Ne.symm hdc, ↓reduceIte, smul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [hright, mul_smul]

lemma trace_fourierProj {L : ℕ} [NeZero L] {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (u : ZMod L → ZMod L → M)
    (hmul : ∀ a b c d, u a b * u c d = if b = c then u a d else 0) (j : ZMod L) :
    τ (fourierProj u j) = (((L : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod L, τ (u a a) := by
  dsimp only [fourierProj]
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single a]
  · rw [sub_self, mul_zero, zmodChar_zero, one_smul]
  · intro b _ hba
    rw [map_smul, smul_eq_mul]
    have h0 : τ (u a b) = 0 := by
      have hu : u a b = u a a * u a b := by
        rw [hmul a a a b]; simp only [↓reduceIte]
      rw [hu, hτ.map_mul_comm (u a a), hmul a b a a]
      simp only [hba, ↓reduceIte, map_zero]
    rw [h0, mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

private lemma exists_spectral_step_approx {τ : M →ₚ[ℂ] ℂ}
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
    rw [sub_neg_eq_add] at hsub
    exact hsub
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

private lemma fourier_paving_of_step_approx {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {τ : A →ₚ[ℂ] ℂ} (hτ_comm : ∀ a b : A, τ (a * b) = τ (b * a))
    {e x y z' : A} (he : IsStarProjection e) (ht_pos : 0 < (τ e).re)
    (hτe_eq : τ e = ((τ e).re : ℂ)) (hy_def : y = e * x * e + ((‖e * x * e‖ : ℝ) : ℂ) • e)
    (hy_left : e * y = y) (hy_right : y * e = y)
    (hz'_left : e * z' = z') (hz'_right : z' * e = z')
    {L : ℕ} [NeZero L] {q : ZMod L → A}
    (hqp : ∀ j, IsStarProjection (q j)) (hqo : ∀ j k, j ≠ k → q j * q k = 0)
    (hqsum : ∑ j : ZMod L, q j = e)
    (hq_z' : ∀ j : ZMod L, q j * z' * q j = (τ z' / τ e) • q j)
    {ε : ℝ} (hε : 0 < ε)
    (hyz'_norm : ‖τ.toGNS (y - z')‖ < 2 * (Real.sqrt ε / 4) * Real.sqrt (τ e).re) :
    ∑ j : ZMod L, ‖τ.toGNS (q j * x * q j - (τ (e * x * e) / τ e) • q j)‖ ^ 2 <
      ε * (τ e).re := by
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
    have hqy : q j * y * q j = q j * (e * x * e) * q j + ((‖e * x * e‖ : ℝ) : ℂ) • q j := by
      rw [hy_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hqe, (hqp j).isIdempotentElem.eq]
    have hτy : α = τ (e * x * e) / τ e + ((‖e * x * e‖ : ℝ) : ℂ) := by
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
      rw [h1, h2, h3] at hle
      exact hle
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
  have h4sq : 4 * ‖τ.toGNS (y - z')‖ ^ 2 < ε * t := by
    have h1 : ‖τ.toGNS (y - z')‖ ^ 2 < (2 * (Real.sqrt ε / 4) * Real.sqrt t) ^ 2 :=
      pow_lt_pow_left₀ hyz'_norm (norm_nonneg _) two_ne_zero
    have h2 : 4 * (2 * (Real.sqrt ε / 4) * Real.sqrt t) ^ 2 = ε * t := by
      rw [mul_pow, mul_pow, Real.sq_sqrt ht_pos.le, div_pow, Real.sq_sqrt hε.le]
      ring
    linarith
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
    _ < ε * t := h4sq

private lemma step_approx_diff_norm_lt {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (τ : A →ₚ[ℂ] ℂ) {m L : ℕ} {C η t : ℝ} (ht_pos : 0 < t)
    (hη_pos : 0 < η) (hL_pos : 0 < L) (hL_gt : C ^ 2 * (m : ℝ) / η ^ 2 < (L : ℝ))
    {μ : Fin m → ℝ} {rem : Fin m → A} {y z z' : A}
    (hrem_p : ∀ j, IsStarProjection (rem j)) (hrem_o : ∀ i j, i ≠ j → rem i * rem j = 0)
    (hrem_nn : ∀ j, 0 ≤ (τ (rem j)).re) (hμ_bounds : ∀ j, 0 ≤ μ j ∧ μ j ≤ C)
    (hz_sub_z' : z - z' = ∑ j : Fin m, (μ j : ℂ) • rem j)
    (hRrem_re : ∑ j : Fin m, (τ (rem j)).re ≤ (m : ℝ) * (t / (L : ℝ)))
    (hyz_norm : ‖τ.toGNS (y - z)‖ < η * Real.sqrt t) :
    ‖τ.toGNS (y - z')‖ < 2 * η * Real.sqrt t := by
  have hsq : ‖τ.toGNS (z - z')‖ ^ 2 = ∑ j : Fin m, (μ j) ^ 2 * (τ (rem j)).re := by
    rw [hz_sub_z']
    exact norm_toGNS_sum_smul_proj_sq τ Finset.univ μ rem
      (fun j _ ↦ hrem_p j) (fun i _ j _ hij ↦ hrem_o i j hij)
  have hzz'_norm : ‖τ.toGNS (z - z')‖ < η * Real.sqrt t := by
    have hL_posR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
    have hsq_lt : ‖τ.toGNS (z - z')‖ ^ 2 < (η * Real.sqrt t) ^ 2 := by
      calc ‖τ.toGNS (z - z')‖ ^ 2
          = ∑ j : Fin m, (μ j) ^ 2 * (τ (rem j)).re := hsq
        _ ≤ ∑ j : Fin m, C ^ 2 * (τ (rem j)).re := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hμ_sq : (μ j) ^ 2 ≤ C ^ 2 := by nlinarith [(hμ_bounds j).1, (hμ_bounds j).2]
            exact mul_le_mul_of_nonneg_right hμ_sq (hrem_nn j)
        _ = C ^ 2 * ∑ j : Fin m, (τ (rem j)).re := (Finset.mul_sum _ _ _).symm
        _ ≤ C ^ 2 * ((m : ℝ) * (t / (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hRrem_re (sq_nonneg C)
        _ = (C ^ 2 * (m : ℝ) / (L : ℝ)) * t := by ring
        _ < η ^ 2 * t := by
            refine mul_lt_mul_of_pos_right ?_ ht_pos
            rw [div_lt_iff₀ hL_posR]
            have h1 := (div_lt_iff₀ (sq_pos_of_pos hη_pos)).mp hL_gt
            linarith
        _ = (η * Real.sqrt t) ^ 2 := by rw [mul_pow, Real.sq_sqrt ht_pos.le]
    nlinarith [norm_nonneg (τ.toGNS (z - z')), mul_nonneg hη_pos.le (Real.sqrt_nonneg t)]
  calc ‖τ.toGNS (y - z')‖ = ‖τ.toGNS (y - z) + τ.toGNS (z - z')‖ := by
        rw [← map_add, sub_add_sub_cancel]
    _ ≤ ‖τ.toGNS (y - z)‖ + ‖τ.toGNS (z - z')‖ := norm_add_le _ _
    _ < η * Real.sqrt t + η * Real.sqrt t := add_lt_add hyz_norm hzz'_norm
    _ = 2 * η * Real.sqrt t := by ring

private lemma fourier_proj_from_equal_partition {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {e : M} (he : IsStarProjection e) (ht_pos : 0 < (τ e).re)
    {L : ℕ} [NeZero L] (hL_pos : 0 < L)
    {pF : Fin L → M} (hpFp : ∀ a, IsStarProjection (pF a))
    (hpFo : ∀ a b, a ≠ b → pF a * pF b = 0)
    (hpFD : ∀ a, D (pF a) = D e / (L : ℝ≥0∞))
    (hpFsum : ∑ a : Fin L, pF a = e) (coeff : Fin L → ℂ) :
    ∃ q : ZMod L → M,
      (∀ j, IsStarProjection (q j)) ∧
      (∀ j k, j ≠ k → q j * q k = 0) ∧
      (∀ j, D (q j) = D e / (L : ℝ≥0∞)) ∧
      (∑ j : ZMod L, q j = e) ∧
      (∀ j : ZMod L,
        q j * (∑ a : Fin L, coeff a • pF a) * q j =
          (τ (∑ a : Fin L, coeff a • pF a) / τ e) • q j) := by
  set t : ℝ := (τ e).re
  have hDe_toReal : (D e).toReal = t := by
    have h := congrArg Complex.re (hτ_proj e he); simpa [t] using h.symm
  have hτe_eq : τ e = (t : ℂ) := by rw [hτ_proj e he, hDe_toReal]
  have hτe_ne : τ e ≠ 0 := by rw [hτe_eq]; exact Complex.ofReal_ne_zero.mpr ht_pos.ne'
  let eqZ : ZMod L ≃ Fin L := (ZMod.finEquiv L).toEquiv.symm
  let p : ZMod L → M := fun a ↦ pF (eqZ a)
  have hpp : ∀ a, IsStarProjection (p a) := fun a ↦ hpFp (eqZ a)
  have hpo : ∀ a b, a ≠ b → p a * p b = 0 := fun a b hab ↦
    hpFo (eqZ a) (eqZ b) (fun h ↦ hab (eqZ.injective h))
  have hpD : ∀ a, D (p a) = D e / (L : ℝ≥0∞) := fun a ↦ hpFD (eqZ a)
  have hpsum : ∑ a : ZMod L, p a = e := (Equiv.sum_comp eqZ pF).trans hpFsum
  obtain ⟨u, hu_diag, hu_star, hu_mul⟩ :=
    exists_matrixUnits_on_equal_proj hT (0 : ZMod L) p hpp hpo (fun a ↦ by rw [hpD a, hpD 0])
  let q : ZMod L → M := fourierProj u
  have hqp : ∀ j, IsStarProjection (q j) := fun j ↦
    fourierProj_isStarProjection u hu_star hu_mul j
  have hqo : ∀ j k, j ≠ k → q j * q k = 0 := fun j k hjk ↦ by
    dsimp only [q]; rw [fourierProj_mul u hu_mul j k]; simp only [hjk, ↓reduceIte]
  have hqsum : ∑ j : ZMod L, q j = e := by
    dsimp only [q]; rw [sum_fourierProj u]; simp_rw [hu_diag]; exact hpsum
  have hqD : ∀ j, D (q j) = D e / (L : ℝ≥0∞) := fun j ↦ by
    have hq_τ : τ (q j) = (((L : ℝ)⁻¹ : ℝ) : ℂ) * τ e := by
      dsimp only [q]; rw [trace_fourierProj hτ u hu_mul j]; simp_rw [hu_diag, ← map_sum, hpsum]
    have hre : (D (q j)).toReal = (D e / (L : ℝ≥0∞)).toReal := by
      have h1 := congrArg Complex.re (hτ_proj (q j) (hqp j))
      rw [hq_τ, hτe_eq, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, hDe_toReal, div_eq_inv_mul]
      exact h1.symm
    have h1_ne : D (q j) ≠ ⊤ := by
      have hm : D (q j) ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨q j, hqp j, rfl⟩
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      exact (hm.trans_lt ENNReal.one_lt_top).ne
    have h2_ne : D e / (L : ℝ≥0∞) ≠ ⊤ := by
      have hm : D e ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨e, he, rfl⟩
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      exact ENNReal.div_ne_top (hm.trans_lt ENNReal.one_lt_top).ne
        (Nat.cast_ne_zero.mpr hL_pos.ne')
    exact (ENNReal.toReal_eq_toReal_iff' h1_ne h2_ne).mp hre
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
        rw [map_smul, smul_eq_mul, hu_diag a, hτ_proj (p a) (hpp a), hpD a, ENNReal.toReal_div,
          ENNReal.toReal_natCast, hDe_toReal, hτe_eq, div_eq_inv_mul, Complex.ofReal_mul]
      simp_rw [hterm, ← Finset.sum_mul]
      rw [← mul_assoc, mul_div_cancel_right₀ _ hτe_ne, mul_comm]
    rw [hβ_eq, hz'_zmod, Finset.mul_sum, Finset.sum_mul]
    calc ∑ a : ZMod L, q j * (coeff (eqZ a) • u a a) * q j
        = ∑ a : ZMod L, (coeff (eqZ a) * (((L : ℝ)⁻¹ : ℝ) : ℂ)) • q j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_smul_comm, smul_mul_assoc, fourierProj_diag_conj u hu_mul j a, smul_smul]
      _ = ((((L : ℝ)⁻¹ : ℝ) : ℂ) * ∑ a : ZMod L, coeff (eqZ a)) • q j := by
          rw [← Finset.sum_smul, ← Finset.sum_mul, mul_comm]
  exact ⟨q, hqp, hqo, hqD, hqsum, hq_z'⟩

private lemma subdivision_coeff_props {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ}
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {e : M} (he : IsStarProjection e)
    {m L : ℕ} (hL_pos : 0 < L)
    {r rem : Fin m → M} {μ : Fin m → ℝ} {pF : Fin L → M}
    {cF : Fin L → Fin m} {goodF : Finset (Fin L)}
    (hpFp : ∀ a, IsStarProjection (pF a))
    (hpFo : ∀ a b, a ≠ b → pF a * pF b = 0)
    (hpFsum : ∑ a : Fin L, pF a = e)
    (hrem_p : ∀ j, IsStarProjection (rem j))
    (hrem_o : ∀ i j, i ≠ j → rem i * rem j = 0)
    (hrem_eq : ∀ j, (∑ a ∈ goodF.filter (fun a ↦ cF a = j), pF a) + rem j = r j)
    (hDRrem : D (∑ j : Fin m, rem j) ≤ (m : ℝ≥0∞) * (D e / (L : ℝ≥0∞))) :
    let coeff : Fin L → ℂ := fun a ↦ if a ∈ goodF then (μ (cF a) : ℂ) else 0
    (∑ k : Fin m, (μ k : ℂ) • r k) - (∑ a : Fin L, coeff a • pF a) =
        ∑ j : Fin m, (μ j : ℂ) • rem j ∧
      ∑ j : Fin m, (τ (rem j)).re ≤ (m : ℝ) * ((τ e).re / (L : ℝ)) ∧
      e * (∑ a : Fin L, coeff a • pF a) = ∑ a : Fin L, coeff a • pF a ∧
      (∑ a : Fin L, coeff a • pF a) * e = ∑ a : Fin L, coeff a • pF a := by
  intro coeff
  have hDe_toReal : (D e).toReal = (τ e).re := by
    have h := congrArg Complex.re (hτ_proj e he)
    simpa using h.symm
  have hle_pF : ∀ a : Fin L, StarProjection.ProjLe (pF a) e := fun a ↦ by
    rw [← hpFsum]
    exact projLe_finset_sum (fun i _ ↦ hpFp i) (fun i _ j _ hij ↦ hpFo i j hij)
      (Finset.mem_univ a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hz'_eq : ∑ a : Fin L, coeff a • pF a = ∑ j : Fin m,
        (μ j : ℂ) • (∑ a ∈ goodF.filter (fun a ↦ cF a = j), pF a) := by
      have h1' : ∑ a : Fin L, coeff a • pF a = ∑ a ∈ goodF, (μ (cF a) : ℂ) • pF a := by
        rw [← Finset.sum_subset (Finset.subset_univ goodF)]
        · refine Finset.sum_congr rfl fun a ha ↦ by simp [coeff, ha]
        · intro a _ hna; simp [coeff, hna]
      rw [h1', ← Finset.sum_fiberwise_of_maps_to (g := cF) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
    rw [hz'_eq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, ← hrem_eq j, add_sub_cancel_left]
  · have hRrem_p : IsStarProjection (∑ j : Fin m, rem j) :=
      isStarProjection_finset_sum Finset.univ rem (fun j _ ↦ hrem_p j)
        (fun i _ j _ hij ↦ hrem_o i j hij)
    have hsum_eq : ∑ j : Fin m, (τ (rem j)).re = (D (∑ j : Fin m, rem j)).toReal := by
      rw [← Complex.re_sum, ← map_sum, hτ_proj _ hRrem_p, Complex.ofReal_re]
    rw [hsum_eq]
    have hDe_ne : D e ≠ ⊤ := by
      have hm : D e ∈ StarProjection.dimensionRange M D :=
        StarProjection.mem_dimensionRange_iff.mpr ⟨e, he, rfl⟩
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
      exact (hm.trans_lt ENNReal.one_lt_top).ne
    have htop : (m : ℝ≥0∞) * (D e / (L : ℝ≥0∞)) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.div_ne_top hDe_ne (Nat.cast_ne_zero.mpr hL_pos.ne'))
    calc (D (∑ j : Fin m, rem j)).toReal
        ≤ ((m : ℝ≥0∞) * (D e / (L : ℝ≥0∞))).toReal := ENNReal.toReal_mono htop hDRrem
      _ = (m : ℝ) * ((τ e).re / (L : ℝ)) := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_div,
            ENNReal.toReal_natCast, hDe_toReal]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_smul_comm, (hle_pF a).mul_eq_right (hpFp a) he]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_mul_assoc, (hle_pF a).mul_eq]

/-- **Step 1 (Single self-adjoint element equal-trace paving on a corner $e$):**
given a projection $e \in \mathcal{P}(M)$ with $\tau(e) > 0$, a self-adjoint element $x \in M$,
$\varepsilon > 0$, and $L_0 \in \mathbb{N}$, there exist an odd integer $L \ge L_0$ and $L$
pairwise orthogonal projections $q_0, \dots, q_{L-1}$ summing to $e$ with equal dimension
$D(q_j) = D(e) / L$ such that
$\sum_j \|q_j x q_j - (\tau(e x e) / \tau(e)) q_j\|_2^2 < \varepsilon \tau(e)$. -/
theorem exists_equal_paving_single_sa {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {e : M} (he : IsStarProjection e) (he_pos : 0 < (τ e).re)
    {x : M} (hx : IsSelfAdjoint x) {ε : ℝ} (hε : 0 < ε) (L₀ : ℕ) :
    ∃ (L : ℕ) (_ : NeZero L) (q : ZMod L → M),
      Odd L ∧ L₀ ≤ L ∧
      (∀ j, IsStarProjection (q j)) ∧
      (∀ j k, j ≠ k → q j * q k = 0) ∧
      (∀ j, D (q j) = D e / (L : ℝ≥0∞)) ∧
      (∑ j : ZMod L, q j = e) ∧
      ∑ j : ZMod L, ‖τ.toGNS (q j * x * q j - (τ (e * x * e) / τ e) • q j)‖ ^ 2 <
        ε * (τ e).re := by
  have hDe_toReal : (D e).toReal = (τ e).re := by
    have h := congrArg Complex.re (hτ_proj e he); simpa using h.symm
  have hτe_eq : τ e = ((τ e).re : ℂ) :=
    (hτ_proj e he).trans (congrArg Complex.ofReal hDe_toReal)
  set x₀ : M := e * x * e
  set y : M := x₀ + ((‖x₀‖ : ℝ) : ℂ) • e
  set C : ℝ := 2 * ‖x₀‖ + 1
  have hy_left : e * y = y := by
    dsimp only [y, x₀]
    rw [mul_add, ← mul_assoc, ← mul_assoc, he.isIdempotentElem.eq, mul_smul_comm,
      he.isIdempotentElem.eq]
  have hy_right : y * e = y := by
    dsimp only [y, x₀]
    rw [add_mul, mul_assoc, he.isIdempotentElem.eq, smul_mul_assoc, he.isIdempotentElem.eq]
  set η : ℝ := Real.sqrt ε / 4
  have hη_pos : 0 < η := div_pos (Real.sqrt_pos.mpr hε) (by norm_num)
  obtain ⟨m, r, μ, _, hrp, hro, hrsum, hμ_bounds, hyz_norm⟩ :=
    exists_spectral_step_approx (τ := τ) he he_pos hx hη_pos
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (C ^ 2 * (m : ℝ) / η ^ 2)
  obtain ⟨L, hL_eq⟩ : ∃ L : ℕ, L = 2 * max L₀ K₀ + 1 := ⟨2 * max L₀ K₀ + 1, rfl⟩
  have hL_odd : Odd L := ⟨max L₀ K₀, hL_eq⟩
  have hL_pos : 0 < L := by omega
  have hL_ge : L₀ ≤ L := by omega
  have hL_gt : C ^ 2 * (m : ℝ) / η ^ 2 < (L : ℝ) :=
    hK₀.trans_le (Nat.cast_le.mpr (by omega))
  let _ : NeZero L := ⟨hL_pos.ne'⟩
  obtain ⟨pF, rem, cF, goodF, hpFp, hpFo, hpFD, hpFsum, hrem_p, _, hrem_o, hrem_eq, hDRrem⟩ :=
    exists_subdivision_equal_dim hT he (hDe_toReal.symm ▸ he_pos) r hrp hro hrsum hL_pos
  let coeff : Fin L → ℂ := fun a ↦ if a ∈ goodF then (μ (cF a) : ℂ) else 0
  obtain ⟨hz_sub_z', hRrem_re, hz'_left, hz'_right⟩ :=
    subdivision_coeff_props hT hτ_proj he hL_pos hpFp hpFo hpFsum hrem_p hrem_o hrem_eq hDRrem
  have hyz'_norm : ‖τ.toGNS (y - ∑ a : Fin L, coeff a • pF a)‖ < 2 * η * Real.sqrt (τ e).re :=
    step_approx_diff_norm_lt τ he_pos hη_pos hL_pos hL_gt hrem_p hrem_o
      (fun j ↦ by rw [hτ_proj _ (hrem_p j), Complex.ofReal_re]; exact ENNReal.toReal_nonneg)
      hμ_bounds hz_sub_z' hRrem_re hyz_norm
  obtain ⟨q, hqp, hqo, hqD, hqsum, hq_z'⟩ :=
    fourier_proj_from_equal_partition hT hτ hτ_proj he he_pos hL_pos hpFp hpFo hpFD hpFsum coeff
  have hsum_bound := fourier_paving_of_step_approx hτ.map_mul_comm he he_pos hτe_eq rfl
    hy_left hy_right hz'_left hz'_right hqp hqo hqsum hq_z' hε hyz'_norm
  exact ⟨L, inferInstance, q, hL_odd, hL_ge, hqp, hqo, hqD, hqsum, hsum_bound⟩

private lemma exists_within_block_paving_step {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {k : ℕ} (S : Fin (k + 1) → M) (hS : ∀ l, IsSelfAdjoint (S l))
    {ε : ℝ} (hε : 0 < ε) {N₀ N₁ : ℕ} [NeZero N₁] {q₁ : ZMod N₁ → M}
    (hN₁_odd : Odd N₁) (hN₁_ge : N₀ ≤ N₁)
    (hq₁p : ∀ a, IsStarProjection (q₁ a))
    (hq₁o : ∀ a b, a ≠ b → q₁ a * q₁ b = 0)
    (hq₁D : ∀ a, D (q₁ a) = (N₁ : ℝ≥0∞)⁻¹)
    (hq₁sum : ∑ a : ZMod N₁, q₁ a = 1)
    (hq₁bound : ∀ l : Fin k,
      ∑ a : ZMod N₁,
        ‖τ.toGNS (q₁ a * S l.castSucc * q₁ a -
          (τ (q₁ a * S l.castSucc * q₁ a) / τ (q₁ a)) • q₁ a)‖ ^ 2 < ε) :
    ∃ (N : ℕ) (_ : NeZero N) (q : ZMod N → M),
      Odd N ∧ N₀ ≤ N ∧
      (∀ a, IsStarProjection (q a)) ∧
      (∀ a b, a ≠ b → q a * q b = 0) ∧
      (∀ a, D (q a) = (N : ℝ≥0∞)⁻¹) ∧
      (∑ a : ZMod N, q a = 1) ∧
      ∀ l : Fin (k + 1),
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S l * q a - (τ (q a * S l * q a) / τ (q a)) • q a)‖ ^ 2 < ε := by
  have hq₁_pos : ∀ a : ZMod N₁, 0 < (τ (q₁ a)).re := fun a ↦ by
    rw [hτ_proj (q₁ a) (hq₁p a), hq₁D a, Complex.ofReal_re, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N₁))
  have hstep : ∀ a : ZMod N₁,
      ∃ (La : ℕ) (_ : NeZero La) (qa : ZMod La → M),
        Odd La ∧
        (∀ j, IsStarProjection (qa j)) ∧
        (∀ j₁ j₂, j₁ ≠ j₂ → qa j₁ * qa j₂ = 0) ∧
        (∀ j, D (qa j) = D (q₁ a) / (La : ℝ≥0∞)) ∧
        (∑ j : ZMod La, qa j = q₁ a) ∧
        ∑ j : ZMod La,
          ‖τ.toGNS (qa j * S (Fin.last k) * qa j -
            (τ (q₁ a * S (Fin.last k) * q₁ a) / τ (q₁ a)) • qa j)‖ ^ 2 <
          ε * (τ (q₁ a)).re := fun a ↦ by
    obtain ⟨La, hLa_nz, qa, hLa_odd, _, hqap, hqao, hqaD, hqasum, hqabound⟩ :=
      exists_equal_paving_single_sa hT hτ hτ_proj (hq₁p a) (hq₁_pos a) (hS (Fin.last k)) hε 1
    exact ⟨La, hLa_nz, qa, hLa_odd, hqap, hqao, hqaD, hqasum, hqabound⟩
  choose La hLa_nz qa hLa_odd hqap hqao hqaD hqasum hqabound using hstep
  obtain ⟨L, hL_eq⟩ : ∃ L : ℕ, L = ∏ a : ZMod N₁, La a := ⟨∏ a : ZMod N₁, La a, rfl⟩
  have hL_odd : Odd L := by
    rw [hL_eq]
    have hprod : ∀ s : Finset (ZMod N₁), Odd (∏ a ∈ s, La a) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ihs =>
        rw [Finset.prod_insert ha]
        exact (hLa_odd a).mul ihs
    exact hprod Finset.univ
  have hL_pos : 0 < L := Nat.pos_of_ne_zero (Odd.pos hL_odd).ne'
  have hLa_dvd : ∀ a : ZMod N₁, La a ∣ L := fun a ↦
    hL_eq ▸ Finset.dvd_prod_of_mem La (Finset.mem_univ a)
  let Ma : ZMod N₁ → ℕ := fun a ↦ L / La a
  have hMa_mul : ∀ a : ZMod N₁, La a * Ma a = L := fun a ↦ Nat.mul_div_cancel' (hLa_dvd a)
  have hMa_pos : ∀ a : ZMod N₁, 0 < Ma a := fun a ↦ by
    have h := hMa_mul a
    by_contra h0
    have h0' : Ma a = 0 := Nat.eq_zero_of_not_pos h0
    rw [h0', mul_zero] at h
    omega
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = N₁ * L := ⟨N₁ * L, rfl⟩
  have hN_odd : Odd N := hN_eq ▸ hN₁_odd.mul hL_odd
  have hN_pos : 0 < N := hN_eq ▸ Nat.mul_pos (NeZero.pos N₁) hL_pos
  have hN_ge : N₀ ≤ N := hN_eq ▸ hN₁_ge.trans (Nat.le_mul_of_pos_right N₁ hL_pos)
  let _ : NeZero N := ⟨hN_pos.ne'⟩
  have hqa_dim_split : ∀ (a : ZMod N₁) (j : ZMod (La a)),
      D (qa a j) = (Ma a : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := fun a j ↦ by
    rw [hqaD a j, hq₁D a, ENNReal.div_eq_inv_mul,
      ← ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne (La a))))
        (Or.inl (ENNReal.natCast_ne_top _))]
    have hN_cast : (N : ℝ≥0∞) = (La a : ℝ≥0∞) * (N₁ : ℝ≥0∞) * (Ma a : ℝ≥0∞) := by
      have hnat : N = La a * N₁ * Ma a := by
        calc N = N₁ * L := hN_eq
          _ = N₁ * (La a * Ma a) := by rw [hMa_mul a]
          _ = La a * N₁ * Ma a := by ring
      exact_mod_cast hnat
    rw [hN_cast, ENNReal.mul_inv (Or.inl (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne (La a)))
      (Nat.cast_ne_zero.mpr (NeZero.ne N₁))))
      (Or.inl (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))),
      ← mul_assoc, mul_comm (Ma a : ℝ≥0∞), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (hMa_pos a).ne') (ENNReal.natCast_ne_top _),
      mul_one]
  choose qb hqbp hqbo hqbD hqbsum using fun (a : ZMod N₁) (j : ZMod (La a)) ↦
    exists_equal_partition_of_proj hT (Ma a) (hqap a j) (hqa_dim_split a j)
  let ι := Σ a : ZMod N₁, Σ j : ZMod (La a), Fin (Ma a)
  have hcard : Fintype.card ι = N := by
    rw [hN_eq]
    simp only [ι, Fintype.card_sigma, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
      ZMod.card, smul_eq_mul, hMa_mul]
  let eqv : ZMod N ≃ ι :=
    ((ZMod.finEquiv N).toEquiv.symm).trans (Fintype.equivFinOfCardEq hcard).symm
  let q : ZMod N → M := fun b ↦ qb (eqv b).1 (eqv b).2.1 (eqv b).2.2
  have hqp : ∀ b, IsStarProjection (q b) := fun b ↦ hqbp _ _ _
  have hqD : ∀ b, D (q b) = (N : ℝ≥0∞)⁻¹ := fun b ↦ hqbD _ _ _
  have hq_orth_i : ∀ x y : ι, x ≠ y → qb x.1 x.2.1 x.2.2 * qb y.1 y.2.1 y.2.2 = 0 := by
    have hqb_le_qa : ∀ a j m, StarProjection.ProjLe (qb a j m) (qa a j) := fun a j m ↦ by
      rw [← hqbsum a j]
      exact projLe_finset_sum (fun u _ ↦ hqbp a j u) (fun u _ v _ huv ↦ hqbo a j u v huv)
        (Finset.mem_univ m)
    have hqa_le_q1 : ∀ a j, StarProjection.ProjLe (qa a j) (q₁ a) := fun a j ↦ by
      rw [← hqasum a]
      exact projLe_finset_sum (fun u _ ↦ hqap a u) (fun u _ v _ huv ↦ hqao a u v huv)
        (Finset.mem_univ j)
    intro ⟨a₁, j₁, m₁⟩ ⟨a₂, j₂, m₂⟩ hne
    by_cases ha : a₁ = a₂
    · subst ha
      by_cases hj : j₁ = j₂
      · subst hj
        exact hqbo a₁ j₁ m₁ m₂ (fun h ↦ hne (by rw [h]))
      · calc qb a₁ j₁ m₁ * qb a₁ j₂ m₂
            = (qb a₁ j₁ m₁ * qa a₁ j₁) * (qa a₁ j₂ * qb a₁ j₂ m₂) := by
              rw [(hqb_le_qa a₁ j₁ m₁).mul_eq,
                (hqb_le_qa a₁ j₂ m₂).mul_eq_right (hqbp a₁ j₂ m₂) (hqap a₁ j₂)]
          _ = qb a₁ j₁ m₁ * (qa a₁ j₁ * qa a₁ j₂) * qb a₁ j₂ m₂ := by simp only [mul_assoc]
          _ = 0 := by rw [hqao a₁ j₁ j₂ hj, mul_zero, zero_mul]
    · have hle₁ := projLe_trans (hqb_le_qa a₁ j₁ m₁) (hqa_le_q1 a₁ j₁)
      have hle₂ := projLe_trans (hqb_le_qa a₂ j₂ m₂) (hqa_le_q1 a₂ j₂)
      calc qb a₁ j₁ m₁ * qb a₂ j₂ m₂
          = (qb a₁ j₁ m₁ * q₁ a₁) * (q₁ a₂ * qb a₂ j₂ m₂) := by
            rw [hle₁.mul_eq, hle₂.mul_eq_right (hqbp a₂ j₂ m₂) (hq₁p a₂)]
        _ = qb a₁ j₁ m₁ * (q₁ a₁ * q₁ a₂) * qb a₂ j₂ m₂ := by simp only [mul_assoc]
        _ = 0 := by rw [hq₁o a₁ a₂ ha, mul_zero, zero_mul]
  have hqo : ∀ b₁ b₂, b₁ ≠ b₂ → q b₁ * q b₂ = 0 := fun b₁ b₂ hb ↦
    hq_orth_i (eqv b₁) (eqv b₂) (fun h ↦ hb (eqv.injective h))
  have hqsum : ∑ b : ZMod N, q b = 1 := by
    calc ∑ b : ZMod N, q b = ∑ x : ι, qb x.1 x.2.1 x.2.2 :=
          Equiv.sum_comp eqv (fun x ↦ qb x.1 x.2.1 x.2.2)
      _ = ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a), qb a j m := by
          simp only [ι, Fintype.sum_sigma]
      _ = ∑ a : ZMod N₁, q₁ a := by simp_rw [hqbsum, hqasum]
      _ = 1 := hq₁sum
  have hqb_pos : ∀ a j m, 0 < (τ (qb a j m)).re := fun a j m ↦ by
    rw [hτ_proj _ (hqbp a j m), hqbD a j m, Complex.ofReal_re, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
    exact inv_pos.mpr (Nat.cast_pos.mpr hN_pos)
  refine ⟨N, inferInstance, q, hN_odd, hN_ge, hqp, hqo, hqD, hqsum, fun l ↦ ?_⟩
  let f : ι → ℝ := fun x ↦
    ‖τ.toGNS (qb x.1 x.2.1 x.2.2 * S l * qb x.1 x.2.1 x.2.2 -
      (τ (qb x.1 x.2.1 x.2.2 * S l * qb x.1 x.2.1 x.2.2) /
        τ (qb x.1 x.2.1 x.2.2)) • qb x.1 x.2.1 x.2.2)‖ ^ 2
  have hsum_eq : ∑ b : ZMod N,
        ‖τ.toGNS (q b * S l * q b - (τ (q b * S l * q b) / τ (q b)) • q b)‖ ^ 2 =
      ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a), f ⟨a, j, m⟩ := by
    change ∑ b : ZMod N, f (eqv b) = _
    rw [Equiv.sum_comp eqv f]
    simp only [ι, Fintype.sum_sigma]
  rw [hsum_eq]
  dsimp only [f]
  refine Fin.lastCases ?_ (fun l' ↦ ?_) l
  · have h1 : ∀ (a : ZMod N₁) (j : ZMod (La a)),
        ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S (Fin.last k) * qb a j m -
            (τ (qb a j m * S (Fin.last k) * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        ‖τ.toGNS (qa a j * S (Fin.last k) * qa a j -
          (τ (q₁ a * S (Fin.last k) * q₁ a) / τ (q₁ a)) • qa a j)‖ ^ 2 := fun a j ↦ by
      have h := sum_norm_toGNS_sub_scalar_le hτ Finset.univ (qb a j) (fun m _ ↦ hqbp a j m)
        (fun m₁ _ m₂ _ hm ↦ hqbo a j m₁ m₂ hm) (fun m _ ↦ hqb_pos a j m) (S (Fin.last k))
        (τ (q₁ a * S (Fin.last k) * q₁ a) / τ (q₁ a))
      rwa [hqbsum a j] at h
    calc ∑ a : ZMod N₁, ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
            ‖τ.toGNS (qb a j m * S (Fin.last k) * qb a j m -
              (τ (qb a j m * S (Fin.last k) * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2
        ≤ ∑ a : ZMod N₁, ∑ j : ZMod (La a),
            ‖τ.toGNS (qa a j * S (Fin.last k) * qa a j -
              (τ (q₁ a * S (Fin.last k) * q₁ a) / τ (q₁ a)) • qa a j)‖ ^ 2 :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ h1 a j
      _ < ∑ a : ZMod N₁, ε * (τ (q₁ a)).re :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ ↦ hqabound a
      _ = ε * ∑ a : ZMod N₁, (τ (q₁ a)).re := (Finset.mul_sum _ _ _).symm
      _ = ε := by
          rw [← Complex.re_sum, ← map_sum, hq₁sum, hτ.map_one, Complex.one_re, mul_one]
  · have h1 : ∀ a : ZMod N₁,
        ∑ j : ZMod (La a), ∑ m : Fin (Ma a),
          ‖τ.toGNS (qb a j m * S l'.castSucc * qb a j m -
            (τ (qb a j m * S l'.castSucc * qb a j m) / τ (qb a j m)) • qb a j m)‖ ^ 2 ≤
        ‖τ.toGNS (q₁ a * S l'.castSucc * q₁ a -
          (τ (q₁ a * S l'.castSucc * q₁ a) / τ (q₁ a)) • q₁ a)‖ ^ 2 := fun a ↦ by
      have h := sum_norm_toGNS_sub_scalar_le hτ Finset.univ
        (fun y : Σ j : ZMod (La a), Fin (Ma a) ↦ qb a y.1 y.2)
        (fun y _ ↦ hqbp a y.1 y.2)
        (fun y₁ _ y₂ _ hy ↦ hq_orth_i ⟨a, y₁⟩ ⟨a, y₂⟩ (fun h ↦ hy (by injection h)))
        (fun y _ ↦ hqb_pos a y.1 y.2)
        (S l'.castSucc) (τ (q₁ a * S l'.castSucc * q₁ a) / τ (q₁ a))
      have hsum_a : ∑ y : Σ j : ZMod (La a), Fin (Ma a), qb a y.1 y.2 = q₁ a := by
        rw [Fintype.sum_sigma]; simp_rw [hqbsum, hqasum]
      rw [hsum_a, Fintype.sum_sigma] at h
      exact h
    exact (Finset.sum_le_sum fun a _ ↦ h1 a).trans_lt (hq₁bound l')

/-- **Step 2 (Simultaneous within-block paving for finitely many self-adjoint elements):**
given self-adjoint $S_0, \dots, S_{k-1} \in M$, $\varepsilon > 0$, and $N_0 \in \mathbb{N}$, there
exist an odd $N \ge N_0$ and $N$ equal-dimension projections $q_a$ ($D(q_a) = N^{-1}$,
$\sum_a q_a = 1$) paving all $S_l$ simultaneously within $\varepsilon$ in total $L^2$-error. -/
theorem exists_within_block_paving {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState)
    (hτ_proj : ∀ p : M, IsStarProjection p → τ p = ((D p).toReal : ℂ))
    {k : ℕ} (S : Fin k → M) (hS : ∀ l, IsSelfAdjoint (S l))
    {ε : ℝ} (hε : 0 < ε) (N₀ : ℕ) :
    ∃ (N : ℕ) (_ : NeZero N) (q : ZMod N → M),
      Odd N ∧ N₀ ≤ N ∧
      (∀ a, IsStarProjection (q a)) ∧
      (∀ a b, a ≠ b → q a * q b = 0) ∧
      (∀ a, D (q a) = (N : ℝ≥0∞)⁻¹) ∧
      (∑ a : ZMod N, q a = 1) ∧
      ∀ l : Fin k,
        ∑ a : ZMod N,
          ‖τ.toGNS (q a * S l * q a - (τ (q a * S l * q a) / τ (q a)) • q a)‖ ^ 2 < ε := by
  induction k generalizing N₀ with
  | zero =>
    obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = 2 * N₀ + 1 := ⟨2 * N₀ + 1, rfl⟩
    have hN_odd : Odd N := ⟨N₀, hN_eq⟩
    have hN_pos : 0 < N := by omega
    let _ : NeZero N := ⟨hN_pos.ne'⟩
    have hD1 : D (1 : M) = (N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
      rw [hT.apply_one_eq_one, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')
        (ENNReal.natCast_ne_top _)]
    obtain ⟨qF, hqFp, hqFo, hqFD, hqFsum⟩ :=
      exists_equal_partition_of_proj hT N isStarProjection_one_mem hD1
    let eqZ : ZMod N ≃ Fin N := (ZMod.finEquiv N).toEquiv.symm
    refine ⟨N, inferInstance, fun a ↦ qF (eqZ a), hN_odd, by omega,
      fun a ↦ hqFp (eqZ a), fun a b hab ↦ hqFo (eqZ a) (eqZ b) (fun h ↦ hab (eqZ.injective h)),
      fun a ↦ hqFD (eqZ a), (Equiv.sum_comp eqZ qF).trans hqFsum, fun l ↦ l.elim0⟩
  | succ k ih =>
    obtain ⟨N₁, hN₁_nz, q₁, hN₁_odd, hN₁_ge, hq₁p, hq₁o, hq₁D, hq₁sum, hq₁bound⟩ :=
      ih (fun l ↦ S l.castSucc) (fun l ↦ hS l.castSucc) N₀
    exact exists_within_block_paving_step hT hτ hτ_proj S hS hε hN₁_odd hN₁_ge hq₁p hq₁o hq₁D
      hq₁sum hq₁bound

end FourierPaving

end VonNeumannAlgebra
