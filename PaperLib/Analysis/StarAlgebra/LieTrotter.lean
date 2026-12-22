/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential

import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.LeftRegularNorm

/-!
# Lie–Trotter Product Formula in Unital Complex Banach Algebras

This module establishes the Lie–Trotter product formula
(`NormedSpace.tendsto_exp_div_mul_exp_div_pow`):
`lim_{n → ∞} (exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n = exp (x + y)` in any unital complex Banach
algebra, proved without `[NormOneClass A]` via `TauCeti.LeftRegularNorm`.

## References

* Rudi Brits, Muhammad Hassen, Cheick Toure, *The Multiplicative Kowalski-Slodkowski Theorem for
  Hermitian Algebras*, arXiv:2509.03663 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

/-! ### Lie–Trotter product formula in unital complex Banach algebras -/

namespace NormedSpace

private lemma pow_sub_pow_eq_sum {R : Type*} [Ring R] (u v : R) (n : ℕ) :
    u ^ n - v ^ n = ∑ k ∈ Finset.range n, u ^ k * (u - v) * v ^ (n - 1 - k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hstep : u ^ (n + 1) - v ^ (n + 1) = (u ^ n - v ^ n) * v + u ^ n * (u - v) := by
      rw [pow_succ, pow_succ]
      noncomm_ring
    rw [hstep, ih, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 1 ≤ n - k := Nat.sub_pos_of_lt (Finset.mem_range.mp hk)
    rw [mul_assoc (u ^ k * (u - v)), ← pow_succ, Nat.sub_sub, add_comm 1 k, ← Nat.sub_sub,
      Nat.sub_add_cancel hk_le]

private lemma tendsto_exp_div_mul_exp_div_pow_of_norm_one_le {B : Type*} [NormedRing B]
    [NormedAlgebra ℂ B] [CompleteSpace B] (h1 : ‖(1 : B)‖ ≤ 1) (x y : B) :
    Tendsto
      (fun n : ℕ ↦ (exp (((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y)) ^ n)
      atTop (𝓝 (exp (x + y))) := by
  let +nondep : NormedAlgebra ℚ B := RestrictScalars.normedAlgebra ℚ ℂ B
  set u : ℕ → B := fun n ↦ exp (((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y)
  set v : ℕ → B := fun n ↦ exp (((n : ℝ)⁻¹ : ℂ) • (x + y))
  have hv_pow : ∀ n : ℕ, 1 ≤ n → v n ^ n = exp (x + y) := by
    intro n hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← exp_nsmul, ← @Nat.cast_smul_eq_nsmul ℂ B _ _ _ n, smul_smul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, mul_inv_cancel₀ hn_ne, Complex.ofReal_one,
      one_smul]
  have hnorm_u : ∀ n : ℕ, ‖u n‖ ≤ Real.exp ((‖x‖ + ‖y‖) * (n : ℝ)⁻¹) := fun n ↦ by
    refine (norm_mul_le _ _).trans ?_
    have hx := TauCeti.norm_exp_smul_le h1 x ((n : ℝ)⁻¹ : ℂ)
    have hy := TauCeti.norm_exp_smul_le h1 y ((n : ℝ)⁻¹ : ℂ)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hx hy
    calc ‖exp (((n : ℝ)⁻¹ : ℂ) • x)‖ * ‖exp (((n : ℝ)⁻¹ : ℂ) • y)‖
        ≤ Real.exp (‖x‖ * (n : ℝ)⁻¹) * Real.exp (‖y‖ * (n : ℝ)⁻¹) :=
          mul_le_mul hx hy (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((‖x‖ + ‖y‖) * (n : ℝ)⁻¹) := by
          rw [← Real.exp_add, add_mul]
  have hnorm_v : ∀ n : ℕ, ‖v n‖ ≤ Real.exp ((‖x‖ + ‖y‖) * (n : ℝ)⁻¹) := fun n ↦ by
    have hxy := TauCeti.norm_exp_smul_le h1 (x + y) ((n : ℝ)⁻¹ : ℂ)
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)] at hxy
    refine hxy.trans (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (norm_add_le x y) (inv_nonneg.mpr (Nat.cast_nonneg n))
  set M : ℝ := Real.exp (‖x‖ + ‖y‖)
  have hM_ge_one : 1 ≤ M := Real.one_le_exp (by positivity)
  have hpow_le : ∀ {w : B} {n k : ℕ}, k ≤ n →
      ‖w‖ ≤ Real.exp ((‖x‖ + ‖y‖) * (n : ℝ)⁻¹) → ‖w ^ k‖ ≤ M := by
    intro w n k hk hw
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simpa only [pow_zero] using h1.trans hM_ge_one
    · have hn_pos : 0 < n := hk_pos.trans_le hk
      calc ‖w ^ k‖ ≤ ‖w‖ ^ k := norm_pow_le' w hk_pos
        _ ≤ (Real.exp ((‖x‖ + ‖y‖) * (n : ℝ)⁻¹)) ^ k :=
            pow_le_pow_left₀ (norm_nonneg w) hw k
        _ = Real.exp ((‖x‖ + ‖y‖) * ((k : ℝ) / n)) := by
            rw [← Real.exp_natCast_mul]; ring_nf
        _ ≤ M := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_of_le_one_right (by positivity)
              ((div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (Nat.cast_le.mpr hk))
  have hquad : (fun z : B ↦ exp z - 1 - z) =O[𝓝 (0 : B)] fun z ↦ ‖z‖ ^ 2 := by
    have h1' := (isBigO_exp_sub_quadratic ℂ (A := B)).trans
      (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := B) (show 2 ≤ 3 by norm_num))
    have h2' : (fun z : B ↦ (2⁻¹ : ℂ) • z ^ 2) =O[𝓝 (0 : B)] fun z ↦ ‖z‖ ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨2⁻¹, .of_forall fun z ↦ ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hhalf : ‖(2⁻¹ : ℂ)‖ = 2⁻¹ := by norm_num
      rw [hhalf]
      exact mul_le_mul_of_nonneg_left (norm_pow_le' z (by decide)) (by positivity)
    refine (h1'.add h2').congr' (.of_forall fun z ↦ ?_) EventuallyEq.rfl
    abel_nf
  have hlin : (fun z : B ↦ exp z - 1) =O[𝓝 (0 : B)] fun z ↦ ‖z‖ := by
    have hnorm2 : (fun z : B ↦ ‖z‖ ^ 2) =O[𝓝 (0 : B)] fun z ↦ ‖z‖ :=
      (Asymptotics.isBigO_norm_pow_norm_pow_nhds_zero_of_le (E := B)
        (show 1 ≤ 2 by norm_num)).congr' EventuallyEq.rfl (.of_forall fun _ ↦ pow_one _)
    have hid : (fun z : B ↦ z) =O[𝓝 (0 : B)] fun z ↦ ‖z‖ :=
      (Asymptotics.isBigO_refl (fun z : B ↦ z) (𝓝 0)).norm_right
    refine ((hquad.trans hnorm2).add hid).congr' (.of_forall fun z ↦ ?_) EventuallyEq.rfl
    abel_nf
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ)) atTop (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_zero, Complex.ofReal_inv] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_nhds_zero_nat
  have hx_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • x) atTop (𝓝 (0 : B)) := by
    simpa only [zero_smul] using h0.smul_const x
  have hy_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • y) atTop (𝓝 (0 : B)) := by
    simpa only [zero_smul] using h0.smul_const y
  have hxy_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹ : ℂ) • (x + y)) atTop (𝓝 (0 : B)) := by
    simpa only [zero_smul] using h0.smul_const (x + y)
  obtain ⟨Cx, hCx_pos, hCx⟩ := (hquad.comp_tendsto hx_tend).exists_pos
  obtain ⟨Cy, hCy_pos, hCy⟩ := (hquad.comp_tendsto hy_tend).exists_pos
  obtain ⟨Cxy, hCxy_pos, hCxy⟩ := (hquad.comp_tendsto hxy_tend).exists_pos
  obtain ⟨Cy1, hCy1_pos, hCy1⟩ := (hlin.comp_tendsto hy_tend).exists_pos
  rw [Asymptotics.isBigOWith_iff] at hCx hCy hCxy hCy1
  set K : ℝ := M * Cx * ‖x‖ ^ 2 + Cy * ‖y‖ ^ 2 + Cy1 * ‖x‖ * ‖y‖ + Cxy * ‖x + y‖ ^ 2
  have huv_bound : ∀ᶠ n : ℕ in atTop, ‖u n - v n‖ ≤ K * (n : ℝ)⁻¹ ^ 2 := by
    filter_upwards [hCx, hCy, hCxy, hCy1] with n hnx hny hnxy hny1
    dsimp only [Function.comp_def] at hnx hny hnxy hny1
    have hnorm_inv : ‖((n : ℝ)⁻¹ : ℂ)‖ = (n : ℝ)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hy_bdd : ‖exp (((n : ℝ)⁻¹ : ℂ) • y)‖ ≤ M := by
      have h := TauCeti.norm_exp_smul_le h1 y ((n : ℝ)⁻¹ : ℂ)
      rw [hnorm_inv] at h
      refine h.trans (Real.exp_le_exp.mpr ?_)
      have hn1 : (n : ℝ)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · norm_num
        · exact inv_le_one_of_one_le₀ (by exact_mod_cast hn_pos)
      calc ‖y‖ * (n : ℝ)⁻¹ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hn1 (norm_nonneg y)
        _ ≤ ‖x‖ + ‖y‖ := by linarith [norm_nonneg x]
    have hnx' : ‖exp (((n : ℝ)⁻¹ : ℂ) • x) - 1 - ((n : ℝ)⁻¹ : ℂ) • x‖ ≤
        Cx * ‖x‖ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, hnorm_inv] at hnx
      exact hnx.trans_eq (by ring)
    have hny' : ‖exp (((n : ℝ)⁻¹ : ℂ) • y) - 1 - ((n : ℝ)⁻¹ : ℂ) • y‖ ≤
        Cy * ‖y‖ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, hnorm_inv] at hny
      exact hny.trans_eq (by ring)
    have hnxy' : ‖exp (((n : ℝ)⁻¹ : ℂ) • (x + y)) - 1 - ((n : ℝ)⁻¹ : ℂ) • (x + y)‖ ≤
        Cxy * ‖x + y‖ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, hnorm_inv] at hnxy
      exact hnxy.trans_eq (by ring)
    have hny1' : ‖exp (((n : ℝ)⁻¹ : ℂ) • y) - 1‖ ≤ Cy1 * ‖y‖ * (n : ℝ)⁻¹ := by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, hnorm_inv] at hny1
      exact hny1.trans_eq (by ring)
    have hid : u n - v n =
        (exp (((n : ℝ)⁻¹ : ℂ) • x) - 1 - ((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y) +
        (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1 - ((n : ℝ)⁻¹ : ℂ) • y) +
        (((n : ℝ)⁻¹ : ℂ) • x) * (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1) -
        (exp (((n : ℝ)⁻¹ : ℂ) • (x + y)) - 1 - ((n : ℝ)⁻¹ : ℂ) • (x + y)) := by
      dsimp only [u, v]
      rw [smul_add, sub_mul, sub_mul, mul_sub, one_mul, mul_one]
      abel
    have hterm3 : ‖(((n : ℝ)⁻¹ : ℂ) • x) * (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1)‖ ≤
        Cy1 * ‖x‖ * ‖y‖ * (n : ℝ)⁻¹ ^ 2 := by
      calc ‖(((n : ℝ)⁻¹ : ℂ) • x) * (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1)‖
          ≤ ‖((n : ℝ)⁻¹ : ℂ) • x‖ * ‖exp (((n : ℝ)⁻¹ : ℂ) • y) - 1‖ := norm_mul_le _ _
        _ ≤ ((n : ℝ)⁻¹ * ‖x‖) * (Cy1 * ‖y‖ * (n : ℝ)⁻¹) := by
            rw [norm_smul, hnorm_inv]
            exact mul_le_mul le_rfl hny1' (norm_nonneg _) (by positivity)
        _ = Cy1 * ‖x‖ * ‖y‖ * (n : ℝ)⁻¹ ^ 2 := by ring
    calc ‖u n - v n‖
        ≤ ‖(exp (((n : ℝ)⁻¹ : ℂ) • x) - 1 - ((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y) +
            (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1 - ((n : ℝ)⁻¹ : ℂ) • y) +
            (((n : ℝ)⁻¹ : ℂ) • x) * (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1)‖ +
          ‖exp (((n : ℝ)⁻¹ : ℂ) • (x + y)) - 1 - ((n : ℝ)⁻¹ : ℂ) • (x + y)‖ := by
            rw [hid]; exact norm_sub_le _ _
      _ ≤ ‖(exp (((n : ℝ)⁻¹ : ℂ) • x) - 1 - ((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y)‖ +
          ‖exp (((n : ℝ)⁻¹ : ℂ) • y) - 1 - ((n : ℝ)⁻¹ : ℂ) • y‖ +
          ‖(((n : ℝ)⁻¹ : ℂ) • x) * (exp (((n : ℝ)⁻¹ : ℂ) • y) - 1)‖ +
          ‖exp (((n : ℝ)⁻¹ : ℂ) • (x + y)) - 1 - ((n : ℝ)⁻¹ : ℂ) • (x + y)‖ := by
            refine add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl
      _ ≤ (Cx * ‖x‖ ^ 2 * (n : ℝ)⁻¹ ^ 2) * M + Cy * ‖y‖ ^ 2 * (n : ℝ)⁻¹ ^ 2 +
          Cy1 * ‖x‖ * ‖y‖ * (n : ℝ)⁻¹ ^ 2 + Cxy * ‖x + y‖ ^ 2 * (n : ℝ)⁻¹ ^ 2 := by
            gcongr
            exact (norm_mul_le _ _).trans (mul_le_mul hnx' hy_bdd (norm_nonneg _) (by positivity))
      _ = K * (n : ℝ)⁻¹ ^ 2 := by dsimp only [K]; ring
  have hpow_diff : ∀ᶠ n : ℕ in atTop, ‖u n ^ n - exp (x + y)‖ ≤ (M ^ 2 * K) * (n : ℝ)⁻¹ := by
    filter_upwards [eventually_ge_atTop 1, huv_bound] with n hn huv
    rw [← hv_pow n hn, pow_sub_pow_eq_sum]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range n,
        ‖u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖ ≤ M ^ 2 * K * (n : ℝ)⁻¹ ^ 2 := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      have h1_le := hpow_le hk_lt.le (hnorm_u n)
      have h2_le := hpow_le (show n - 1 - k ≤ n by omega) (hnorm_v n)
      calc ‖u n ^ k * (u n - v n) * v n ^ (n - 1 - k)‖
          ≤ ‖u n ^ k‖ * ‖u n - v n‖ * ‖v n ^ (n - 1 - k)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ M * (K * (n : ℝ)⁻¹ ^ 2) * M := by
            refine mul_le_mul (mul_le_mul h1_le huv (norm_nonneg _) (by positivity))
              h2_le (norm_nonneg _) (by positivity)
        _ = M ^ 2 * K * (n : ℝ)⁻¹ ^ 2 := by ring
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hpow_diff ?_
  simpa only [mul_zero] using tendsto_inv_atTop_nhds_zero_nat.const_mul (M ^ 2 * K)

/-- **Lie–Trotter product formula**: in any unital complex Banach algebra `A`,
`lim_{n → ∞} (exp (n⁻¹ • x) * exp (n⁻¹ • y)) ^ n = exp (x + y)`. -/
theorem tendsto_exp_div_mul_exp_div_pow {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] (x y : A) :
    Tendsto
      (fun n : ℕ ↦ (exp (((n : ℝ)⁻¹ : ℂ) • x) * exp (((n : ℝ)⁻¹ : ℂ) • y)) ^ n)
      atTop (𝓝 (exp (x + y))) := by
  let +nondep : NormedAlgebra ℚ A := RestrictScalars.normedAlgebra ℚ ℂ A
  let B := TauCeti.LeftRegularNorm ℂ A
  let +nondep : NormedAlgebra ℚ B := RestrictScalars.normedAlgebra ℚ ℂ B
  let e : A ≃A[ℂ] B := TauCeti.LeftRegularNorm.equiv ℂ A
  have h1 : ‖(1 : B)‖ ≤ 1 := by
    calc ‖(1 : B)‖ = ‖e 1‖ := by rw [map_one]
      _ = ‖ContinuousLinearMap.mul ℂ A 1‖ := TauCeti.LeftRegularNorm.norm_equiv ℂ A 1
      _ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp
  have hB := tendsto_exp_div_mul_exp_div_pow_of_norm_one_le (B := B) h1 (e x) (e y)
  let φ : B →ₐ[ℂ] A := e.symm.toAlgEquiv.toAlgHom
  have hφ_cont : Continuous φ := e.symm.continuous_toFun
  have hmap_exp : ∀ b : B, φ (exp b) = exp (φ b) := fun b ↦ map_exp φ hφ_cont b
  have hmap_smul : ∀ (c : ℂ) (b : B), φ (c • b) = c • φ b := map_smul φ
  have hcancel : ∀ z : A, φ (e z) = z := e.symm_apply_apply
  have hcomp := (hφ_cont.tendsto (exp (e x + e y))).comp hB
  simpa only [Function.comp_def, map_pow, map_mul, hmap_exp, hmap_smul, map_add, hcancel] using
    hcomp

end NormedSpace
