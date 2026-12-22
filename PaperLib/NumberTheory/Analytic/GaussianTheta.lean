/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Gaussian-Weighted Theta Series, Diagonal Quadratic Forms, and Lorentzian Integrals

This module develops the analytic theory of Gaussian-weighted unary theta series, Parseval
integral identities and box lower bounds for diagonal quadratic representation counts, conjugate
principal-branch square-root pairings, and Lorentzian oscillatory-tail integral estimates,
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Analytic.weightedTheta`: unary Gaussian-weighted theta series
  `θ_D(Y; α) = ∑' n : ℤ, exp (-π * (Y ^ (-2) - 2 * i * α) * (D * n) ^ 2)`.
* `PaperLib.NumberTheory.Analytic.weightedDiagQuadCount`: Gaussian-weighted representation count
  `W(ε, D, m; Y)` for diagonal quadratic forms `∑ j, ε j * (D j * x j) ^ 2 = m`.

## Main results

* `PaperLib.NumberTheory.Analytic.summable_exp_neg_mul_int_sq`,
  `PaperLib.NumberTheory.Analytic.tsum_exp_neg_sq_div_le`: bilateral Gaussian summability and
  the explicit upper bound `∑' n : ℤ, exp (-n ^ 2 / c) ≤ 1 + 2 * c` for `0 < c`.
* `PaperLib.NumberTheory.Analytic.weightedTheta_def`,
  `PaperLib.NumberTheory.Analytic.summable_weightedTheta_term`,
  `PaperLib.NumberTheory.Analytic.weightedTheta_continuous`,
  `PaperLib.NumberTheory.Analytic.weightedTheta_periodic`: definitional expansion, summability,
  continuity, and unit periodicity of `weightedTheta`.
* `PaperLib.NumberTheory.Analytic.weightedDiagQuadCount_def`,
  `PaperLib.NumberTheory.Analytic.integral_weightedTheta_prod_eq_weightedDiagQuadCount`,
  `PaperLib.NumberTheory.Analytic.weightedDiagQuadCount_ge_card_mul_exp`: definitional formula,
  Parseval integral identity over `[0, 1]`, and box lower bound (valid for all `B : ℕ`,
  including `B = 0`) for `weightedDiagQuadCount`.
* `PaperLib.NumberTheory.Analytic.cpow_half_lorentzian_pair`,
  `PaperLib.NumberTheory.Analytic.prod_cpow_half_balanced_eq_lorentzian`: conjugate
  principal-branch square-root pairing and balanced-sign product formula.
* `PaperLib.NumberTheory.Analytic.integrable_lorentzian_real`,
  `PaperLib.NumberTheory.Analytic.lorentzian_outer_int_le`,
  `PaperLib.NumberTheory.Analytic.lorentzian_nonzero_h_int_le`,
  `PaperLib.NumberTheory.Analytic.lorentzian_nonzero_h_int_le_of_le_two_pi`: global
  integrability, outer-tail bound, and nonzero-frequency exponential-tail bounds for Lorentzian
  kernels.

## References

* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511470929`.
* Xiao-Hui Yan, Ya-Ting Xu, *A necessary condition for a Romanoff type theorem*,
  arXiv:2610.28237 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NumberTheory.Analytic

/-! ### Gaussian Tail Summability and Upper Bounds -/

/-- The bilateral Gaussian series `∑' n : ℤ, Real.exp (-c * (n : ℝ) ^ 2)` is summable for
every `0 < c`. -/
theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-c) := (Real.exp_pos (-c)).le
  have hr1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one hr0 hr1
  have hnat : Summable (fun k : ℕ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    refine hgeom.of_nonneg_of_le (fun k => (Real.exp_pos _).le) fun k => ?_
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.mpr ?_
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      rcases k with _ | k
      · simp
      · have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        nlinarith
    nlinarith
  exact Summable.of_nat_of_neg hnat (by simpa [Int.cast_neg] using hnat)

/-- Explicit upper bound `∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / c) ≤ 1 + 2 * c` for `0 < c`. -/
theorem tsum_exp_neg_sq_div_le {c : ℝ} (hc : 0 < c) :
    (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / c)) ≤ 1 + 2 * c := by
  have hcinv : 0 < c⁻¹ := inv_pos.mpr hc
  have hsum_eq : (fun n : ℤ => Real.exp (-(n : ℝ) ^ 2 / c)) =
      fun n : ℤ => Real.exp (-c⁻¹ * (n : ℝ) ^ 2) := by
    ext n; ring_nf
  have hsum : Summable (fun n : ℤ => Real.exp (-(n : ℝ) ^ 2 / c)) := by
    rw [hsum_eq]
    exact summable_exp_neg_mul_int_sq hcinv
  have hsplit := tsum_int_eq_zero_add_two_mul_tsum_pnat
    (f := fun n : ℤ => Real.exp (-(n : ℝ) ^ 2 / c)) (fun n => by simp) hsum
  have hpnat : (∑' n : ℕ+, Real.exp (-((n : ℤ) : ℝ) ^ 2 / c)) =
      ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / c) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun k : ℕ => Real.exp (-((k : ℤ) : ℝ) ^ 2 / c))]
    exact tsum_congr fun k => by push_cast; rfl
  have hr0 : 0 ≤ Real.exp (-c⁻¹) := (Real.exp_pos _).le
  have hr1 : Real.exp (-c⁻¹) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcinv)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-c⁻¹)) ^ (k + 1)) :=
    (summable_geometric_of_lt_one hr0 hr1).comp_injective Nat.succ_injective
  have hpos_le : ∑' k : ℕ, Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 / c) ≤
      ∑' k : ℕ, (Real.exp (-c⁻¹)) ^ (k + 1) := by
    refine Summable.tsum_le_tsum (fun k => ?_) ?_ hgeom
    · rw [← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr ?_
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      rw [neg_div, mul_neg]
      gcongr
      simpa [div_eq_mul_inv, mul_comm] using mul_le_mul_of_nonneg_left hsq hcinv.le
    · have hnat : Summable (fun k : ℕ => Real.exp (-(k : ℝ) ^ 2 / c)) :=
        hsum.comp_injective Int.ofNat_injective
      exact (hnat.comp_injective Nat.succ_injective).congr fun k => by
        simp only [Function.comp_apply, Nat.cast_succ]
  have hgeom_val : (∑' k : ℕ, (Real.exp (-c⁻¹)) ^ (k + 1)) = (Real.exp c⁻¹ - 1)⁻¹ := by
    have hpow : (fun k : ℕ => (Real.exp (-c⁻¹)) ^ (k + 1)) =
        fun k : ℕ => Real.exp (-c⁻¹) * (Real.exp (-c⁻¹)) ^ k := by
      ext k; ring
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1, Real.exp_neg]
    have hsub_ne : Real.exp c⁻¹ - 1 ≠ 0 := by
      linarith [Real.add_one_le_exp c⁻¹]
    field_simp [Real.exp_ne_zero, hsub_ne]
  have hexp_ge : c⁻¹ ≤ Real.exp c⁻¹ - 1 := by linarith [Real.add_one_le_exp c⁻¹]
  have hinv_le : (Real.exp c⁻¹ - 1)⁻¹ ≤ c := by
    calc (Real.exp c⁻¹ - 1)⁻¹ ≤ (c⁻¹)⁻¹ := inv_anti₀ hcinv hexp_ge
      _ = c := inv_inv c
  rw [hsplit, nsmul_eq_mul, hpnat]
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, zero_div, Real.exp_zero]
  linarith

/-! ### Unary Gaussian-Weighted Theta Series -/

/-- Unary Gaussian-weighted theta series
`θ_D(Y; α) = ∑' n : ℤ, exp (-π * (Y ^ (-2) - 2 * i * α) * (D * n) ^ 2)`. -/
noncomputable def weightedTheta (D : ℕ) (Y α : ℝ) : ℂ :=
  ∑' n : ℤ, Complex.exp
    (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
      (((D : ℤ) * n : ℤ) : ℂ) ^ 2)

/-- Definitional formula for `PaperLib.NumberTheory.Analytic.weightedTheta`. -/
theorem weightedTheta_def (D : ℕ) (Y α : ℝ) :
    weightedTheta D Y α =
      ∑' n : ℤ, Complex.exp
        (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
          (((D : ℤ) * n : ℤ) : ℂ) ^ 2) := by rfl

private lemma norm_weightedTheta_term (D : ℕ) (Y α : ℝ) (n : ℤ) :
    ‖Complex.exp
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2)‖ =
      Real.exp (-(Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ)) * (n : ℝ) ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have hre :
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2).re =
        -(Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ)) * (n : ℝ) ^ 2 := by
    push_cast
    simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, pow_two]
    ring
  exact hre

/-- Summability of the defining series of `weightedTheta D Y α` when `1 ≤ D` and `0 < Y`. -/
theorem summable_weightedTheta_term {D : ℕ} (hD : 1 ≤ D) {Y : ℝ} (hY : 0 < Y) (α : ℝ) :
    Summable (fun n : ℤ => Complex.exp
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hc : 0 < Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) := by positivity
  refine Summable.of_norm ?_
  simpa only [norm_weightedTheta_term] using summable_exp_neg_mul_int_sq hc

/-- Continuity of `α ↦ weightedTheta D Y α` when `1 ≤ D` and `0 < Y`. -/
@[fun_prop]
theorem weightedTheta_continuous {D : ℕ} (hD : 1 ≤ D) {Y : ℝ} (hY : 0 < Y) :
    Continuous (weightedTheta D Y) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast hD
  have hc : 0 < Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ) := by positivity
  have hcont : ∀ n : ℤ, Continuous (fun α : ℝ => Complex.exp
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2)) := fun n => by
    fun_prop
  have hbound : ∀ (n : ℤ) (α : ℝ), ‖Complex.exp
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2)‖ ≤
      Real.exp (-(Real.pi * (D : ℝ) ^ 2 * Y ^ (-2 : ℤ)) * (n : ℝ) ^ 2) := fun n α =>
    (norm_weightedTheta_term D Y α n).le
  rw [show weightedTheta D Y = fun α : ℝ => ∑' n : ℤ, Complex.exp
      (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2) from funext (weightedTheta_def D Y)]
  exact continuous_tsum hcont (summable_exp_neg_mul_int_sq hc) hbound

/-- Unit periodicity `weightedTheta D Y (α + 1) = weightedTheta D Y α` for all `D : ℕ` and
`Y : ℝ`. -/
theorem weightedTheta_periodic (D : ℕ) (Y : ℝ) : Function.Periodic (weightedTheta D Y) 1 := by
  intro α
  simp only [weightedTheta_def]
  refine tsum_congr fun n => ?_
  have hexp :
      -(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * ((α + 1 : ℝ) : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2 =
      -(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (α : ℂ)) *
        (((D : ℤ) * n : ℤ) : ℂ) ^ 2 +
      (((D : ℤ) * n : ℤ) ^ 2 : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Diagonal Quadratic Forms: Parseval Identity and Box Lower Bound -/

/-- Gaussian-weighted diagonal quadratic representation count `W(ε, D, m; Y)` over `x : ι → ℤ`
summing `exp (-π * Y ^ (-2) * ∑ j, (D j * x j) ^ 2)` where `∑ j, ε j * (D j * x j) ^ 2 = m`. -/
noncomputable def weightedDiagQuadCount {ι : Type*} [Fintype ι] (ε : ι → ℤ) (D : ι → ℕ)
    (m : ℤ) (Y : ℝ) : ℝ :=
  ∑' x : ι → ℤ,
    if (∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) = m then
      Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2)
    else 0

/-- Definitional formula for `PaperLib.NumberTheory.Analytic.weightedDiagQuadCount`. -/
theorem weightedDiagQuadCount_def {ι : Type*} [Fintype ι] (ε : ι → ℤ) (D : ι → ℕ)
    (m : ℤ) (Y : ℝ) :
    weightedDiagQuadCount ε D m Y =
      ∑' x : ι → ℤ,
        if (∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) = m then
          Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2)
        else 0 := by rfl

private lemma fin_hasSum_prod_int (n : ℕ) :
    ∀ (f : Fin n → ℤ → ℂ),
      (∀ k : Fin n, Summable (fun z : ℤ => ‖f k z‖)) →
      Summable (fun x : Fin n → ℤ => ∏ k : Fin n, ‖f k (x k)‖) ∧
        HasSum (fun x : Fin n → ℤ => ∏ k : Fin n, f k (x k))
          (∏ k : Fin n, ∑' z : ℤ, f k z) := by
  induction n with
  | zero =>
    intro f _
    refine ⟨Summable.of_finite, ?_⟩
    simp only [Fin.prod_univ_zero]
    exact hasSum_single (default : Fin 0 → ℤ) fun b hb => (hb (Subsingleton.elim b default)).elim
  | succ n ih =>
    intro f hf
    have htail := ih (fun k => f k.succ) (fun k => hf k.succ)
    have h0_norm : Summable (fun z : ℤ => ‖f 0 z‖) := hf 0
    have hpair_norm : Summable (fun p : ℤ × (Fin n → ℤ) =>
        ‖f 0 p.fst‖ * ∏ k : Fin n, ‖f k.succ (p.snd k)‖) :=
      Summable.mul_of_nonneg h0_norm htail.left (fun _ => norm_nonneg _)
        (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    let g : (Fin n → ℤ) → ℂ := fun y => ∏ k : Fin n, f k.succ (y k)
    have htail_norm : Summable (fun y : Fin n → ℤ => ‖g y‖) :=
      htail.left.congr fun y => (norm_prod _ _).symm
    have hpair_summable : Summable (fun p : ℤ × (Fin n → ℤ) => f 0 p.fst * g p.snd) :=
      summable_mul_of_summable_norm h0_norm htail_norm
    have hpair_eq : (∑' p : ℤ × (Fin n → ℤ), f 0 p.fst * g p.snd) =
        (∑' z : ℤ, f 0 z) * ∏ k : Fin n, ∑' z : ℤ, f k.succ z := by
      rw [← tsum_mul_tsum_of_summable_norm h0_norm htail_norm, htail.right.tsum_eq]
    have hpair_sum : HasSum (fun p : ℤ × (Fin n → ℤ) => f 0 p.fst * g p.snd)
        ((∑' z : ℤ, f 0 z) * ∏ k : Fin n, ∑' z : ℤ, f k.succ z) :=
      hpair_eq ▸ hpair_summable.hasSum
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      { toFun := fun p => Fin.cons p.fst p.snd
        invFun := fun x => (x 0, Fin.tail x)
        left_inv := fun ⟨z, y⟩ => Prod.ext (by simp) (by simp)
        right_inv := fun x => Fin.cons_self_tail x }
    have he_norm : ∀ p : ℤ × (Fin n → ℤ),
        (∏ k : Fin (n + 1), ‖f k (e p k)‖) = ‖f 0 p.fst‖ * ∏ k : Fin n, ‖f k.succ (p.snd k)‖ :=
      fun p => by
        rw [Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]
    have he_val : ∀ p : ℤ × (Fin n → ℤ),
        (∏ k : Fin (n + 1), f k (e p k)) = f 0 p.fst * g p.snd :=
      fun p => by
        rw [Fin.prod_univ_succ]
        simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ, g]
    refine ⟨?_, ?_⟩
    · have hs : Summable ((fun x : Fin (n + 1) → ℤ => ∏ k : Fin (n + 1), ‖f k (x k)‖) ∘ e) :=
        hpair_norm.congr fun p => (he_norm p).symm
      exact e.summable_iff.mp hs
    · have hh : HasSum ((fun x : Fin (n + 1) → ℤ => ∏ k : Fin (n + 1), f k (x k)) ∘ e)
          ((∑' z : ℤ, f 0 z) * ∏ k : Fin n, ∑' z : ℤ, f k.succ z) :=
        hpair_sum.congr_fun fun p => he_val p
      rw [Fin.prod_univ_succ]
      exact e.hasSum_iff.mp hh

private lemma pi_hasSum_prod_int {ι : Type*} [Fintype ι] (f : ι → ℤ → ℂ)
    (hf : ∀ j : ι, Summable (fun z : ℤ => ‖f j z‖)) :
    Summable (fun x : ι → ℤ => ∏ j : ι, ‖f j (x j)‖) ∧
      HasSum (fun x : ι → ℤ => ∏ j : ι, f j (x j)) (∏ j : ι, ∑' z : ℤ, f j z) := by
  let eι : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ePi : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) :=
    { toFun := fun y j => y (eι.symm j)
      invFun := fun x k => x (eι k)
      left_inv := fun y => funext fun k => by dsimp only; rw [eι.symm_apply_apply]
      right_inv := fun x => funext fun j => by dsimp only; rw [eι.apply_symm_apply] }
  have hfin := fin_hasSum_prod_int (Fintype.card ι) (fun k => f (eι k)) (fun k => hf (eι k))
  refine ⟨?_, ?_⟩
  · have hs : Summable ((fun x : ι → ℤ => ∏ j : ι, ‖f j (x j)‖) ∘ ePi) := by
      refine hfin.left.congr fun y => ?_
      dsimp only [Function.comp_apply]
      exact Fintype.prod_equiv eι (fun k => ‖f (eι k) (y k)‖)
        (fun j => ‖f j (ePi y j)‖) fun k => by
          change ‖f (eι k) (y k)‖ = ‖f (eι k) (y (eι.symm (eι k)))‖
          rw [eι.symm_apply_apply]
    exact ePi.summable_iff.mp hs
  · have hprod_eq : (∏ k : Fin (Fintype.card ι), ∑' z : ℤ, f (eι k) z) =
        ∏ j : ι, ∑' z : ℤ, f j z :=
      Fintype.prod_equiv eι _ _ fun _ => rfl
    have hh : HasSum ((fun x : ι → ℤ => ∏ j : ι, f j (x j)) ∘ ePi)
        (∏ j : ι, ∑' z : ℤ, f j z) := by
      rw [← hprod_eq]
      refine hfin.right.congr_fun fun y => ?_
      dsimp only [Function.comp_apply]
      exact (Fintype.prod_equiv eι (fun k => f (eι k) (y k))
        (fun j => f j (ePi y j)) fun k => by
          change f (eι k) (y k) = f (eι k) (y (eι.symm (eι k)))
          rw [eι.symm_apply_apply]).symm
    exact ePi.hasSum_iff.mp hh

private lemma pi_summable_prod_real {ι : Type*} [Fintype ι] (w : ι → ℤ → ℝ)
    (hw_nonneg : ∀ j z, 0 ≤ w j z) (hw : ∀ j : ι, Summable (w j)) :
    Summable (fun x : ι → ℤ => ∏ j : ι, w j (x j)) := by
  have h0 := pi_hasSum_prod_int (fun j z => (w j z : ℂ)) fun j => by
    refine (hw j).congr fun z => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (hw_nonneg j z)]
  refine h0.left.congr fun x => Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (hw_nonneg j (x j))]

private lemma integral_exp_two_pi_I_mul_int (k : ℤ) :
    (∫ α in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (2 * Real.pi * Complex.I * (k : ℂ)) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (2 * Real.pi * Complex.I * (k : ℂ))⁻¹ *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ))) α := fun α _ => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * (k : ℂ)) α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul
          (2 * Real.pi * Complex.I * (k : ℂ))
      have h2 := (Complex.hasDerivAt_exp _).comp α h1
      refine (h2.const_mul (2 * Real.pi * Complex.I * (k : ℂ))⁻¹).congr_deriv ?_
      field_simp [hc]
    have hint : IntervalIntegrable
        (fun α : ℝ => Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (α : ℂ)))
        MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ)) = 1 := by
      have h' : 2 * Real.pi * Complex.I * (k : ℂ) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [Complex.ofReal_one, mul_one]; ring
      rw [h', Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, sub_self]

/-- Parseval integral identity equating the `0..1` integral of a product of unary weighted theta
series twisted by `exp (-2π i m α)` with `weightedDiagQuadCount ε D m Y`. -/
theorem integral_weightedTheta_prod_eq_weightedDiagQuadCount {ι : Type*} [Fintype ι]
    (ε : ι → ℤ) {D : ι → ℕ} (hD : ∀ j, 1 ≤ D j) {Y : ℝ} (hY : 0 < Y) (m : ℤ) :
    (∫ α in (0 : ℝ)..1,
      (∏ j : ι, weightedTheta (D j) Y ((ε j : ℝ) * α)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) =
      (weightedDiagQuadCount ε D m Y : ℂ) := by
  let f : ι → ℝ → ℤ → ℂ := fun j α z =>
    Complex.exp (-(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
      2 * Complex.I * (((ε j : ℝ) * α : ℝ) : ℂ)) * (((D j : ℤ) * z : ℤ) : ℂ) ^ 2)
  let w : ι → ℤ → ℝ := fun j z =>
    Real.exp (-(Real.pi * (D j : ℝ) ^ 2 * Y ^ (-2 : ℤ)) * (z : ℝ) ^ 2)
  have hw_sum : ∀ j : ι, Summable (w j) := fun j => by
    have hDj : (0 : ℝ) < D j := by exact_mod_cast hD j
    exact summable_exp_neg_mul_int_sq (by positivity)
  have hfnorm : ∀ (j : ι) (α : ℝ) (z : ℤ), ‖f j α z‖ = w j z := fun j α z =>
    norm_weightedTheta_term (D j) Y ((ε j : ℝ) * α) z
  let T : (ι → ℤ) → ℝ → ℂ := fun x α =>
    (∏ j : ι, f j α (x j)) * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))
  let W : (ι → ℤ) → ℝ := fun x => ∏ j : ι, w j (x j)
  have hW_sum : Summable W := pi_summable_prod_real w (fun _ _ => (Real.exp_pos _).le) hw_sum
  have hT_hasSum : ∀ α : ℝ, HasSum (fun x : ι → ℤ => T x α)
      ((∏ j : ι, weightedTheta (D j) Y ((ε j : ℝ) * α)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) := fun α => by
    have hp := pi_hasSum_prod_int (fun j z => f j α z) fun j => by
      simpa only [hfnorm] using hw_sum j
    have hprod_eq : (∏ j : ι, ∑' z : ℤ, f j α z) =
        ∏ j : ι, weightedTheta (D j) Y ((ε j : ℝ) * α) :=
      Finset.prod_congr rfl fun j _ => (weightedTheta_def (D j) Y ((ε j : ℝ) * α)).symm
    rw [hprod_eq] at hp
    exact hp.right.mul_right _
  have hT_eq : ∀ (x : ι → ℤ) (α : ℝ),
      T x α = ((Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) *
        ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I *
          (((∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) - m : ℤ) : ℂ) * (α : ℂ)) := fun x α => by
    simp only [T, f]
    rw [← Complex.exp_sum, ← Complex.exp_add, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hsum_split :
        (∑ j : ι, -(Real.pi : ℂ) * (((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
            2 * Complex.I * (((ε j : ℝ) * α : ℝ) : ℂ)) * (((D j : ℤ) * x j : ℤ) : ℂ) ^ 2) =
          (-(Real.pi : ℂ) * ((Y ^ (-2 : ℤ) : ℝ) : ℂ)) *
            (∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℂ) ^ 2) +
          (2 * Real.pi * Complex.I * (α : ℂ)) *
            (∑ j : ι, (ε j : ℂ) * (((D j : ℤ) * x j : ℤ) : ℂ) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast; ring
    rw [hsum_split]
    push_cast
    ring
  have hT_norm : ∀ (x : ι → ℤ) (α : ℝ), ‖T x α‖ = W x := fun x α => by
    simp only [T, norm_mul, norm_prod]
    have hexp_norm : ‖Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      rw [hre, Real.exp_zero]
    rw [hexp_norm, mul_one]
    exact Finset.prod_congr rfl fun j _ => hfnorm j α (x j)
  have htsum_eq : (fun α : ℝ => (∏ j : ι, weightedTheta (D j) Y ((ε j : ℝ) * α)) *
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (α : ℂ))) =
      fun α : ℝ => ∑' x : ι → ℤ, T x α := by
    ext α
    exact (hT_hasSum α).tsum_eq.symm
  rw [htsum_eq, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hswap :
      (∫ α in Set.Ioc (0 : ℝ) 1, ∑' x : ι → ℤ, T x α) =
        ∑' x : ι → ℤ, ∫ α in Set.Ioc (0 : ℝ) 1, T x α := by
    refine MeasureTheory.integral_tsum ?_ ?_
    · intro x
      refine Continuous.aestronglyMeasurable ?_
      refine Continuous.congr (by fun_prop) fun α => (hT_eq x α).symm
    · have hle_ne : (∑' x : ι → ℤ, ∫⁻ α in Set.Ioc (0 : ℝ) 1, ‖T x α‖ₑ) ≠ ⊤ := by
        have hlin : ∀ x : ι → ℤ,
            (∫⁻ α in Set.Ioc (0 : ℝ) 1, ‖T x α‖ₑ) = ENNReal.ofReal (W x) := fun x => by
          simp_rw [← ofReal_norm, hT_norm]
          simp [Real.volume_Ioc]
        simp_rw [hlin]
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => Finset.prod_nonneg fun _ _ =>
          (Real.exp_pos _).le) hW_sum]
        exact ENNReal.ofReal_ne_top
      exact hle_ne
  rw [hswap]
  have hint_x : ∀ x : ι → ℤ,
      (∫ α in Set.Ioc (0 : ℝ) 1, T x α) =
        ((if (∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) = m then
          Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2)
        else 0 : ℝ) : ℂ) := fun x => by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    simp_rw [hT_eq x]
    rw [intervalIntegral.integral_const_mul,
      integral_exp_two_pi_I_mul_int ((∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) - m)]
    simp only [sub_eq_zero]
    split_ifs <;> simp
  simp_rw [hint_x]
  rw [weightedDiagQuadCount_def, Complex.ofReal_tsum]

/-- Box lower bound for `weightedDiagQuadCount`, valid for all finite index types `ι` and all
`B : ℕ` (explicitly including `B = 0`). -/
theorem weightedDiagQuadCount_ge_card_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ι → ℤ) {D : ι → ℕ} (hD : ∀ j, 1 ≤ D j) {Y : ℝ} (hY : 0 < Y) (m : ℤ)
    {B : ℕ} (hBY : (B : ℝ) ≤ Y) :
    Real.exp (-(Fintype.card ι : ℝ) * Real.pi) *
      (((Fintype.piFinset (fun _ : ι => Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
        (fun y : ι → ℤ => (∀ j : ι, ((D j : ℤ) ∣ y j)) ∧
          (∑ j : ι, ε j * (y j) ^ 2) = m)).card : ℝ) ≤
      weightedDiagQuadCount ε D m Y := by
  classical
  let Sbox := (Fintype.piFinset (fun _ : ι => Finset.Icc (-(B : ℤ)) (B : ℤ))).filter
    (fun y : ι → ℤ => (∀ j : ι, ((D j : ℤ) ∣ y j)) ∧ (∑ j : ι, ε j * (y j) ^ 2) = m)
  let φ : (ι → ℤ) → (ι → ℤ) := fun y j => y j / (D j : ℤ)
  have hφ_inj : Set.InjOn φ (Sbox : Set (ι → ℤ)) := by
    intro y₁ hy₁ y₂ hy₂ hEq
    have hdiv₁ : ∀ j : ι, (D j : ℤ) ∣ y₁ j := ((Finset.mem_filter.mp hy₁).right).left
    have hdiv₂ : ∀ j : ι, (D j : ℤ) ∣ y₂ j := ((Finset.mem_filter.mp hy₂).right).left
    ext j
    have hj := congr_fun hEq j
    dsimp [φ] at hj
    calc y₁ j = (D j : ℤ) * (y₁ j / (D j : ℤ)) := (Int.mul_ediv_cancel' (hdiv₁ j)).symm
      _ = (D j : ℤ) * (y₂ j / (D j : ℤ)) := by rw [hj]
      _ = y₂ j := Int.mul_ediv_cancel' (hdiv₂ j)
  let Tbox : Finset (ι → ℤ) := Sbox.image φ
  have hcard : Tbox.card = Sbox.card := Finset.card_image_of_injOn hφ_inj
  let summand : (ι → ℤ) → ℝ := fun x =>
    if (∑ j : ι, ε j * ((D j : ℤ) * x j) ^ 2) = m then
      Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2)
    else 0
  have hnonneg : ∀ x : ι → ℤ, 0 ≤ summand x := fun x => by
    dsimp [summand]
    split_ifs
    · exact (Real.exp_pos _).le
    · exact le_rfl
  let w : ι → ℤ → ℝ := fun j z =>
    Real.exp (-(Real.pi * (D j : ℝ) ^ 2 * Y ^ (-2 : ℤ)) * (z : ℝ) ^ 2)
  have hw_sum : ∀ j : ι, Summable (w j) := fun j => by
    have hDj : (0 : ℝ) < D j := by exact_mod_cast hD j
    exact summable_exp_neg_mul_int_sq (by positivity)
  have hW_sum : Summable (fun x : ι → ℤ => ∏ j : ι, w j (x j)) :=
    pi_summable_prod_real w (fun _ _ => (Real.exp_pos _).le) hw_sum
  have hsum_bd : Summable summand := by
    refine hW_sum.of_nonneg_of_le hnonneg fun x => ?_
    dsimp [summand]
    split_ifs
    · have hexp_prod : (∏ j : ι, w j (x j)) =
          Real.exp (-Real.pi * (Y ^ (-2 : ℤ)) * ∑ j : ι, (((D j : ℤ) * x j : ℤ) : ℝ) ^ 2) := by
        simp only [w, ← Real.exp_sum]
        congr 1
        push_cast
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      exact hexp_prod.ge
    · exact Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hterm_ge : ∀ x ∈ Tbox, Real.exp (-(Fintype.card ι : ℝ) * Real.pi) ≤ summand x := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_filter.mp hy with ⟨hy_box, hy_div, hy_eq⟩
    have hy_mul : ∀ j : ι, (D j : ℤ) * φ y j = y j := fun j =>
      Int.mul_ediv_cancel' (hy_div j)
    have hQ : (∑ j : ι, ε j * ((D j : ℤ) * φ y j) ^ 2) = m := by
      simp_rw [hy_mul]
      exact hy_eq
    dsimp [summand]
    simp only [hQ, ↓reduceIte]
    refine Real.exp_le_exp.mpr ?_
    have hsq_le : ∀ j : ι, (((D j : ℤ) * φ y j : ℤ) : ℝ) ^ 2 ≤ Y ^ 2 := fun j => by
      rw [hy_mul j]
      have hj_mem : y j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) :=
        (Fintype.mem_piFinset.mp hy_box) j
      have hj_bounds := Finset.mem_Icc.mp hj_mem
      have hj_abs : |(y j : ℝ)| ≤ Y := by
        refine (abs_le.mpr ⟨?_, ?_⟩).trans hBY
        · exact_mod_cast hj_bounds.left
        · exact_mod_cast hj_bounds.right
      nlinarith [abs_nonneg (y j : ℝ), sq_abs (y j : ℝ)]
    have hsum_le : (∑ j : ι, (((D j : ℤ) * φ y j : ℤ) : ℝ) ^ 2) ≤
        (Fintype.card ι : ℝ) * Y ^ 2 := by
      calc (∑ j : ι, (((D j : ℤ) * φ y j : ℤ) : ℝ) ^ 2)
          ≤ ∑ _j : ι, Y ^ 2 := Finset.sum_le_sum fun j _ => hsq_le j
        _ = (Fintype.card ι : ℝ) * Y ^ 2 := by simp
    have hY_neg2_pos : 0 ≤ Real.pi * Y ^ (-2 : ℤ) := by positivity
    calc -(Fintype.card ι : ℝ) * Real.pi
        = -Real.pi * Y ^ (-2 : ℤ) * ((Fintype.card ι : ℝ) * Y ^ 2) := by
          have hYne : Y ≠ 0 := hY.ne'
          field_simp [hYne]
      _ ≤ -Real.pi * Y ^ (-2 : ℤ) * ∑ j : ι, (((D j : ℤ) * φ y j : ℤ) : ℝ) ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left hsum_le hY_neg2_pos
          linarith
  calc Real.exp (-(Fintype.card ι : ℝ) * Real.pi) * (Sbox.card : ℝ)
      = ∑ _x ∈ Tbox, Real.exp (-(Fintype.card ι : ℝ) * Real.pi) := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]
    _ ≤ ∑ x ∈ Tbox, summand x := Finset.sum_le_sum hterm_ge
    _ ≤ ∑' x : ι → ℤ, summand x := hsum_bd.sum_le_tsum Tbox fun x _ => hnonneg x

/-! ### Conjugate Square-Root Pairing and Lorentzian Integrals -/

private lemma re_zpow_sub_two_I_mul (Y c : ℝ) :
    (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (c : ℂ)).re = Y ^ (-2 : ℤ) := by
  have h1 : 2 * Complex.I * (c : ℂ) = ((2 * c : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.sub_re, Complex.ofReal_re, h1, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
    sub_zero]

/-- Conjugate principal-branch square-root pairing:
`((Y ^ (-2) - 2 i β) ^ (1/2)) * ((Y ^ (-2) + 2 i β) ^ (1/2)) = √(Y ^ (-4) + 4 β ^ 2)`. -/
theorem cpow_half_lorentzian_pair {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ)) *
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) + 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      ((Real.sqrt (Y ^ (-4 : ℤ) + 4 * β ^ 2) : ℝ) : ℂ) := by
  let z₁ : ℂ := ((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ)
  let z₂ : ℂ := ((Y ^ (-2 : ℤ) : ℝ) : ℂ) + 2 * Complex.I * (β : ℂ)
  have hre₁ : 0 < z₁.re := by
    dsimp only [z₁]
    rw [re_zpow_sub_two_I_mul]
    positivity
  have hre₂ : 0 < z₂.re := by
    have hz₂ : z₂ = ((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * ((-β : ℝ) : ℂ) := by
      dsimp only [z₂]; push_cast; ring
    rw [hz₂, re_zpow_sub_two_I_mul]
    positivity
  have harg₁ : |z₁.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₁)
  have harg₂ : |z₂.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre₂)
  have harg_mem : z₁.arg + z₂.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rcases abs_lt.mp harg₁ with ⟨h1l, h1r⟩
    rcases abs_lt.mp harg₂ with ⟨h2l, h2r⟩
    exact ⟨by linarith, by linarith⟩
  have hcpow_mul := Complex.mul_cpow harg_mem (1 / 2 : ℂ)
  have hprod : z₁ * z₂ = ((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ) := by
    have hzpow : (Y ^ (-2 : ℤ)) ^ 2 = Y ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    dsimp only [z₁, z₂]
    calc (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ)) *
          (((Y ^ (-2 : ℤ) : ℝ) : ℂ) + 2 * Complex.I * (β : ℂ))
        = ((Y ^ (-2 : ℤ) : ℝ) : ℂ) ^ 2 + 4 * (β : ℂ) ^ 2 := by
          linear_combination -4 * (β : ℂ) ^ 2 * Complex.I_sq
      _ = (((Y ^ (-2 : ℤ)) ^ 2 + 4 * β ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = ((Y ^ (-4 : ℤ) + 4 * β ^ 2 : ℝ) : ℂ) := by rw [hzpow]
  change z₁ ^ (1 / 2 : ℂ) * z₂ ^ (1 / 2 : ℂ) = _
  rw [← hcpow_mul, hprod]
  have hr : 0 ≤ Y ^ (-4 : ℤ) + 4 * β ^ 2 := by positivity
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hr,
    Real.sqrt_eq_rpow]

/-- Balanced-sign product of conjugate square roots equals a power of `√(Y ^ (-4) + 4 β ^ 2)`. -/
theorem prod_cpow_half_balanced_eq_lorentzian {ι : Type*} [Fintype ι]
    {ε : ι → ℤ} (hunit : ∀ j, ε j = 1 ∨ ε j = -1)
    (hbal : (Finset.univ.filter fun j => ε j = 1).card =
      (Finset.univ.filter fun j => ε j = -1).card)
    {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    (∏ j : ι,
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ))) =
      (((Real.sqrt (Y ^ (-4 : ℤ) + 4 * β ^ 2)) ^
        (Finset.univ.filter fun j => ε j = 1).card : ℝ) : ℂ) := by
  classical
  let P := Finset.univ.filter fun j : ι => ε j = 1
  let N := Finset.univ.filter fun j : ι => ε j = -1
  have hpart : P ∪ N = Finset.univ := by
    ext j
    simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => hunit j⟩
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_left]
    intro j hjP hjN
    have h1 : ε j = 1 := (Finset.mem_filter.mp hjP).right
    have h2 : ε j = -1 := (Finset.mem_filter.mp hjN).right
    omega
  nth_rw 1 [← hpart]
  rw [Finset.prod_union hdisj]
  have hP : ∏ j ∈ P,
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ)) ^ P.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have h1 : ε j = 1 := (Finset.mem_filter.mp hj).right
    simp [h1]
  have hN : ∏ j ∈ N,
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε j : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      ((((Y ^ (-2 : ℤ) : ℝ) : ℂ) + 2 * Complex.I * (β : ℂ)) ^ (1 / 2 : ℂ)) ^ N.card := by
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have h2 : ε j = -1 := (Finset.mem_filter.mp hj).right
    simp [h2, sub_eq_add_neg, mul_neg, neg_mul]
  rw [hP, hN, ← hbal, ← mul_pow, cpow_half_lorentzian_pair hY β]
  push_cast
  rfl

/-- Global integrability of the Lorentzian kernel `β ↦ (Y ^ (-4) + 4 β ^ 2)⁻¹` on `ℝ`. -/
theorem integrable_lorentzian_real {Y : ℝ} (hY : 0 < Y) :
    MeasureTheory.Integrable (fun β : ℝ => (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹)
      MeasureTheory.volume := by
  let a : ℝ := Y ^ (-2 : ℤ) / 2
  have ha : a ≠ 0 := by positivity
  have hc : Y ^ (-4 : ℤ) = 4 * a ^ 2 := by
    have hzpow : (Y ^ (-2 : ℤ)) ^ 2 = Y ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]
      norm_num
    dsimp [a]
    linarith [hzpow]
  have heq : (fun β : ℝ => (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) =
      fun β : ℝ => (Y ^ (-4 : ℤ))⁻¹ * (1 + (a⁻¹ * β) ^ 2)⁻¹ := by
    ext β
    rw [hc]
    have hpos : 0 < 4 * a ^ 2 := by positivity
    field_simp [ha]
  rw [heq]
  exact (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha)).const_mul _

/-- Outer-tail bound for the Lorentzian kernel: for `0 < A ≤ B` and `0 < Y`,
`∫ β in A..B, (Y ^ (-4) + 4 β ^ 2)⁻¹ ≤ 1 / (4 * A)`. -/
theorem lorentzian_outer_int_le {Y A B : ℝ} (hY : 0 < Y) (hA : 0 < A) (hAB : A ≤ B) :
    (∫ β in A..B, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤ 1 / (4 * A) := by
  have hY4 : 0 < Y ^ (-4 : ℤ) := by positivity
  have hmono : ∀ β ∈ Set.Icc A B,
      (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ ≤ (1 / 4 : ℝ) * β ^ (-2 : ℤ) := fun β hβ => by
    have hβpos : 0 < β := lt_of_lt_of_le hA hβ.left
    have h4β : 0 < 4 * β ^ 2 := by positivity
    calc (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹
        ≤ (4 * β ^ 2)⁻¹ := inv_anti₀ h4β (by linarith)
      _ = (1 / 4 : ℝ) * β ^ (-2 : ℤ) := by
          have hz : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by rw [zpow_neg]; norm_num
          rw [hz, mul_inv]; ring
  have hint1 : IntervalIntegrable (fun β : ℝ => (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹)
      MeasureTheory.volume A B :=
    (integrable_lorentzian_real hY).intervalIntegrable
  have hint2 : IntervalIntegrable (fun β : ℝ => (1 / 4 : ℝ) * β ^ (-2 : ℤ))
      MeasureTheory.volume A B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hAB]
    refine ContinuousOn.mul continuousOn_const ?_
    refine ContinuousOn.zpow₀ continuousOn_id (-2) fun β hβ => ?_
    left; exact (lt_of_lt_of_le hA hβ.left).ne'
  have hderiv : ∀ β ∈ Set.uIcc A B,
      HasDerivAt (fun t : ℝ => -(4 * t)⁻¹) ((1 / 4 : ℝ) * β ^ (-2 : ℤ)) β := fun β hβ => by
    rw [Set.uIcc_of_le hAB] at hβ
    have hβne : β ≠ 0 := (lt_of_lt_of_le hA hβ.left).ne'
    have h := (hasDerivAt_inv hβne).const_mul (-(1 / 4 : ℝ))
    convert h using 1
    · ext t; ring
    · have hz : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by rw [zpow_neg]; norm_num
      rw [hz]; ring
  have hle_int := intervalIntegral.integral_mono_on hAB hint1 hint2 hmono
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint2] at hle_int
  have hBpos : 0 < B := lt_of_lt_of_le hA hAB
  have hsub : -(4 * B)⁻¹ - -(4 * A)⁻¹ ≤ 1 / (4 * A) := by
    have hB_inv_nonneg : 0 ≤ (4 * B)⁻¹ := by positivity
    linarith [(one_div (4 * A)).symm]
  exact hle_int.trans hsub

private lemma norm_cexp_neg_pi_div_lorentz {Y q : ℝ} (hY : 0 < Y) (hq : 0 < q)
    (εk : ℤ) {Dk : ℕ} (hDk : 1 ≤ Dk) (hk : ℤ) (β : ℝ) :
    ‖Complex.exp (-(Real.pi : ℂ) * (hk : ℂ) ^ 2 /
      ((q : ℂ) ^ 2 * (Dk : ℂ) ^ 2 *
        (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (εk : ℂ) * (β : ℂ))))‖ =
      Real.exp (-(Real.pi * (hk : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
        (q ^ 2 * (Dk : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * (εk : ℝ) ^ 2 * β ^ 2)))) := by
  rw [Complex.norm_exp]
  congr 1
  let z : ℂ := ((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (εk : ℂ) * (β : ℂ)
  have hDk_pos : (0 : ℝ) < Dk := by exact_mod_cast hDk
  have hz_norm : Complex.normSq z = Y ^ (-4 : ℤ) + 4 * (εk : ℝ) ^ 2 * β ^ 2 := by
    have hzpow : (Y ^ (-2 : ℤ)) ^ 2 = Y ^ (-4 : ℤ) := by
      rw [← zpow_natCast, ← zpow_mul]; norm_num
    simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.intCast_re, Complex.intCast_im]
    rw [← hzpow]
    ring
  have hz_re : z.re = Y ^ (-2 : ℤ) := by
    dsimp only [z]
    rw [mul_assoc (2 * Complex.I),
      show (εk : ℂ) * (β : ℂ) = (((εk : ℝ) * β : ℝ) : ℂ) by push_cast; rfl,
      re_zpow_sub_two_I_mul]
  have hz_ne : z ≠ 0 := by
    rw [← Complex.normSq_pos, hz_norm]
    positivity
  have hz_inv_re : z⁻¹.re = Y ^ (-2 : ℤ) / (Y ^ (-4 : ℤ) + 4 * (εk : ℝ) ^ 2 * β ^ 2) := by
    rw [Complex.inv_re, hz_norm, hz_re]
  have hfac :
      (-(Real.pi : ℂ) * (hk : ℂ) ^ 2 / ((q : ℂ) ^ 2 * (Dk : ℂ) ^ 2 * z)) =
        (((-(Real.pi * (hk : ℝ) ^ 2 / (q ^ 2 * (Dk : ℝ) ^ 2)) : ℝ) : ℂ) * z⁻¹) := by
    push_cast
    field_simp [hq.ne', hDk_pos.ne', hz_ne]
  rw [hfac, Complex.re_ofReal_mul, hz_inv_re]
  field_simp [hq.ne', hDk_pos.ne']

/-- Nonzero-frequency Lorentzian exponential-tail integral bound on an interval `[a, b]`
satisfying `Y ^ (-4) + 4 β ^ 2 ≤ C / (q ^ 2 * Y ^ 2)`. -/
theorem lorentzian_nonzero_h_int_le {ι : Type*} [Fintype ι] {Y C : ℝ} (hY : 0 < Y)
    (hC : 0 < C) {q : ℝ} (hq : 0 < q) (ε : ι → ℤ) (hε : ∀ k, |ε k| ≤ 1)
    {D : ι → ℕ} (hD : ∀ k, 1 ≤ D k) {h : ι → ℤ} (hh : h ≠ 0) {a b : ℝ} (hab : a ≤ b)
    (hwin : ∀ β ∈ Set.Icc a b, Y ^ (-4 : ℤ) + 4 * β ^ 2 ≤ C / (q ^ 2 * Y ^ 2)) :
    (∫ β in a..b, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
      ∏ k : ι, ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
        ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
          (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖) ≤
      (b - a) * q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
        ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
  classical
  rcases Function.ne_iff.mp hh with ⟨k₀, hk₀⟩
  have hk₀_sq : (1 : ℝ) ≤ (h k₀ : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ |(h k₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
    nlinarith [sq_abs (h k₀ : ℝ)]
  have hD_one : ∀ k : ι, (1 : ℝ) ≤ (D k : ℝ) ^ 2 := fun k => by
    have h1 : (1 : ℝ) ≤ (D k : ℝ) := by exact_mod_cast hD k
    nlinarith
  have hDk₀_le : (D k₀ : ℝ) ^ 2 ≤ (∏ k : ι, (D k : ℝ)) ^ 2 := by
    rw [← Finset.prod_pow]
    calc (D k₀ : ℝ) ^ 2
        = ∏ k : ι, (if k = k₀ then (D k₀ : ℝ) ^ 2 else 1) := by
          simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ ≤ ∏ k : ι, (D k : ℝ) ^ 2 := by
          refine Finset.prod_le_prod₀ (fun k _ => by split_ifs <;> positivity) fun k _ => ?_
          split_ifs with hk
          · subst hk; exact le_rfl
          · exact hD_one k
  let E : ι → ℝ → ℝ := fun k β =>
    Real.pi * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
      (q ^ 2 * (D k : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * (ε k : ℝ) ^ 2 * β ^ 2))
  have hpoint : ∀ β ∈ Set.Icc a b,
      (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
        ∏ k : ι, ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
          ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
            (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖ ≤
        q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
          ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
    intro β hβ
    have hL_pos : 0 < Y ^ (-4 : ℤ) + 4 * β ^ 2 := by positivity
    have hL_le : Y ^ (-4 : ℤ) + 4 * β ^ 2 ≤ C / (q ^ 2 * Y ^ 2) := hwin β hβ
    have hε_sq : ∀ k : ι, (ε k : ℝ) ^ 2 ≤ 1 := fun k => by
      have h1 : |(ε k : ℝ)| ≤ 1 := by exact_mod_cast hε k
      rw [← sq_abs (ε k : ℝ)]
      nlinarith [abs_nonneg (ε k : ℝ)]
    have hE_nonneg : ∀ k : ι, 0 ≤ E k β := fun k => by
      have hDk : (0 : ℝ) < D k := by exact_mod_cast hD k
      dsimp [E]; positivity
    have hEk_half_le : ∀ k : ι,
        Real.exp (-E k β / 2) ≤ Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) :=
      fun k => by
        refine Real.exp_le_exp.mpr ?_
        have hDk : (0 : ℝ) < D k := by exact_mod_cast hD k
        have hdenom_pos : 0 < Y ^ (-4 : ℤ) + 4 * (ε k : ℝ) ^ 2 * β ^ 2 := by positivity
        have hdenom_le : Y ^ (-4 : ℤ) + 4 * (ε k : ℝ) ^ 2 * β ^ 2 ≤ C / (q ^ 2 * Y ^ 2) := by
          have h1 := hε_sq k
          nlinarith [sq_nonneg β]
        have hstep : Real.pi * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            (2 * (q ^ 2 * (D k : ℝ) ^ 2 * (C / (q ^ 2 * Y ^ 2)))) ≤ E k β / 2 := by
          dsimp [E]
          rw [div_div, mul_comm _ 2]
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
        have hEq_simp : Real.pi * (h k : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
            (2 * (q ^ 2 * (D k : ℝ) ^ 2 * (C / (q ^ 2 * Y ^ 2)))) =
            (Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2 := by
          have hzpow : Y ^ (-2 : ℤ) = (Y ^ 2)⁻¹ := by rw [zpow_neg]; norm_num
          rw [hzpow]
          field_simp [hq.ne', hDk.ne', hC.ne', hY.ne']
        rw [hEq_simp] at hstep
        have hneg1 : -E k β / 2 = -(E k β / 2) := by ring
        have hneg2 : -(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2 =
            -((Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by ring
        linarith
    have hEk0_bound : (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * Real.exp (-E k₀ β / 2) ≤
        q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 := by
      have hDk0 : (0 : ℝ) < D k₀ := by exact_mod_cast hD k₀
      have hdenom0_pos : 0 < Y ^ (-4 : ℤ) + 4 * (ε k₀ : ℝ) ^ 2 * β ^ 2 := by positivity
      have hdenom0_le : Y ^ (-4 : ℤ) + 4 * (ε k₀ : ℝ) ^ 2 * β ^ 2 ≤ Y ^ (-4 : ℤ) + 4 * β ^ 2 := by
        have h1 := hε_sq k₀
        nlinarith [sq_nonneg β]
      have hx_pos : 0 < E k₀ β / 2 := by
        dsimp [E]; positivity
      have hexp_inv : Real.exp (-E k₀ β / 2) ≤ (E k₀ β / 2)⁻¹ := by
        rw [show -E k₀ β / 2 = -(E k₀ β / 2) by ring, Real.exp_neg]
        exact inv_anti₀ hx_pos (by linarith [Real.add_one_le_exp (E k₀ β / 2)])
      have hE0_lower : Real.pi * (h k₀ : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          (2 * (q ^ 2 * (D k₀ : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * β ^ 2))) ≤ E k₀ β / 2 := by
        dsimp [E]
        rw [div_div, mul_comm _ 2]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
      have hx0_pos : 0 < Real.pi * (h k₀ : ℝ) ^ 2 * Y ^ (-2 : ℤ) /
          (2 * (q ^ 2 * (D k₀ : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * β ^ 2))) := by
        positivity
      have hinv0 : (E k₀ β / 2)⁻¹ ≤
          2 * (q ^ 2 * (D k₀ : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * β ^ 2)) /
            (Real.pi * (h k₀ : ℝ) ^ 2 * Y ^ (-2 : ℤ)) := by
        simpa [one_div, inv_div] using inv_anti₀ hx0_pos hE0_lower
      have hpi_gt_two : 2 ≤ Real.pi := by linarith [Real.pi_gt_three]
      have hpi_h_ge : 2 ≤ Real.pi * (h k₀ : ℝ) ^ 2 := by
        calc (2 : ℝ) = 2 * 1 := (mul_one 2).symm
          _ ≤ Real.pi * (h k₀ : ℝ) ^ 2 := by gcongr
      calc (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * Real.exp (-E k₀ β / 2)
          ≤ (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
            (2 * (q ^ 2 * (D k₀ : ℝ) ^ 2 * (Y ^ (-4 : ℤ) + 4 * β ^ 2)) /
              (Real.pi * (h k₀ : ℝ) ^ 2 * Y ^ (-2 : ℤ))) := by
            gcongr; exact hexp_inv.trans hinv0
        _ = (2 / (Real.pi * (h k₀ : ℝ) ^ 2)) * (q ^ 2 * (D k₀ : ℝ) ^ 2 * Y ^ 2) := by
            have hzpow : Y ^ (-2 : ℤ) = (Y ^ 2)⁻¹ := by rw [zpow_neg]; norm_num
            rw [hzpow]
            field_simp [hL_pos.ne', hDk0.ne', hY.ne', Real.pi_ne_zero]
        _ ≤ 1 * (q ^ 2 * (D k₀ : ℝ) ^ 2 * Y ^ 2) := by
            have hfrac : 2 / (Real.pi * (h k₀ : ℝ) ^ 2) ≤ 1 := by
              rw [div_le_one (by positivity)]
              exact hpi_h_ge
            gcongr
        _ ≤ q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 := by
            rw [one_mul]
            gcongr
    have hprod_split : (∏ k : ι, Real.exp (-E k β)) =
        (∏ k : ι, Real.exp (-E k β / 2)) * (∏ k : ι, Real.exp (-E k β / 2)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Real.exp_add]
      congr 1; ring
    have hfirst_half : (∏ k : ι, Real.exp (-E k β / 2)) ≤ Real.exp (-E k₀ β / 2) := by
      calc (∏ k : ι, Real.exp (-E k β / 2))
          ≤ ∏ k : ι, (if k = k₀ then Real.exp (-E k₀ β / 2) else 1) := by
            refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
            split_ifs with hk
            · subst hk; exact le_rfl
            · exact Real.exp_le_one_iff.mpr (by linarith [hE_nonneg k])
        _ = Real.exp (-E k₀ β / 2) := by
            simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsecond_half : (∏ k : ι, Real.exp (-E k β / 2)) ≤
        ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) :=
      Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => hEk_half_le k
    simp_rw [norm_cexp_neg_pi_div_lorentz hY hq _ (hD _) _ β]
    change (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * ∏ k : ι, Real.exp (-E k β) ≤ _
    calc (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * ∏ k : ι, Real.exp (-E k β)
        = ((Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * ∏ k : ι, Real.exp (-E k β / 2)) *
            ∏ k : ι, Real.exp (-E k β / 2) := by rw [hprod_split, mul_assoc]
      _ ≤ ((Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ * Real.exp (-E k₀ β / 2)) *
            ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
            gcongr
      _ ≤ (q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2) *
            ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
            gcongr
      _ = q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
            ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
            ring
  have hint_lhs : IntervalIntegrable (fun β : ℝ => (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
      ∏ k : ι, ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
        ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
          (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖)
      MeasureTheory.volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    have hcont_k : ∀ k : ι, Continuous (fun β : ℝ => ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
        ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
          (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖) := fun k => by
      refine Continuous.norm (Continuous.cexp (Continuous.div continuous_const (by fun_prop) ?_))
      intro β
      have hre : 0 < (((Y ^ (-2 : ℤ) : ℝ) : ℂ) -
          2 * Complex.I * (ε k : ℂ) * (β : ℂ)).re := by
        rw [mul_assoc (2 * Complex.I),
          show (ε k : ℂ) * (β : ℂ) = (((ε k : ℝ) * β : ℝ) : ℂ) by push_cast; rfl,
          re_zpow_sub_two_I_mul]
        positivity
      have hz_ne : (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ)) ≠ 0 := by
        intro h0; rw [h0] at hre; simp at hre
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hq.ne'))
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hD k))))) hz_ne
    have hcont_inv : Continuous (fun β : ℝ => (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) fun β => by positivity
    fun_prop
  have hint_rhs : IntervalIntegrable (fun _ : ℝ =>
      q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
        ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2))
      MeasureTheory.volume a b := intervalIntegrable_const
  calc (∫ β in a..b, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
        ∏ k : ι, ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
          ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
            (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖)
      ≤ ∫ _β in a..b, q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
          ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) :=
        intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpoint
    _ = (b - a) * q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
          ∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring

/-- Specialized Lorentzian exponential-tail bound when `C ≤ 2 * Real.pi`, replacing
`Real.pi / (2 * C)` by `1 / 4`. -/
theorem lorentzian_nonzero_h_int_le_of_le_two_pi {ι : Type*} [Fintype ι] {Y C : ℝ} (hY : 0 < Y)
    (hC : 0 < C) (hCpi : C ≤ 2 * Real.pi) {q : ℝ} (hq : 0 < q) (ε : ι → ℤ)
    (hε : ∀ k, |ε k| ≤ 1) {D : ι → ℕ} (hD : ∀ k, 1 ≤ D k) {h : ι → ℤ} (hh : h ≠ 0)
    {a b : ℝ} (hab : a ≤ b)
    (hwin : ∀ β ∈ Set.Icc a b, Y ^ (-4 : ℤ) + 4 * β ^ 2 ≤ C / (q ^ 2 * Y ^ 2)) :
    (∫ β in a..b, (Y ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
      ∏ k : ι, ‖Complex.exp (-(Real.pi : ℂ) * (h k : ℂ) ^ 2 /
        ((q : ℂ) ^ 2 * (D k : ℂ) ^ 2 *
          (((Y ^ (-2 : ℤ) : ℝ) : ℂ) - 2 * Complex.I * (ε k : ℂ) * (β : ℂ))))‖) ≤
      (b - a) * q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 *
        ∏ k : ι, Real.exp (-(h k : ℝ) ^ 2 / (4 * (D k : ℝ) ^ 2)) := by
  have h1 := lorentzian_nonzero_h_int_le hY hC hq ε hε hD hh hab hwin
  have hpi_ge : 1 / 4 ≤ Real.pi / (2 * C) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hprod_le : (∏ k : ι, Real.exp (-(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2)) ≤
      ∏ k : ι, Real.exp (-(h k : ℝ) ^ 2 / (4 * (D k : ℝ) ^ 2)) := by
    refine Finset.prod_le_prod₀ (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
    refine Real.exp_le_exp.mpr ?_
    have hDk : (0 : ℝ) < D k := by exact_mod_cast hD k
    have hsq : 0 ≤ (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2 := by positivity
    have hmul : (1 / 4 : ℝ) * ((h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) ≤
        (Real.pi / (2 * C)) * ((h k : ℝ) ^ 2 / (D k : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hpi_ge hsq
    linarith [show -(Real.pi / (2 * C)) * (h k : ℝ) ^ 2 / (D k : ℝ) ^ 2 =
        -((Real.pi / (2 * C)) * ((h k : ℝ) ^ 2 / (D k : ℝ) ^ 2)) from by ring,
      show -(h k : ℝ) ^ 2 / (4 * (D k : ℝ) ^ 2) =
        -((1 / 4 : ℝ) * ((h k : ℝ) ^ 2 / (D k : ℝ) ^ 2)) from by ring]
  have hpref : 0 ≤ (b - a) * q ^ 2 * (∏ k : ι, (D k : ℝ)) ^ 2 * Y ^ 2 := by
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    positivity
  exact h1.trans (mul_le_mul_of_nonneg_left hprod_le hpref)

/-! ### Unconditional Non-Vacuity Examples -/

example : Function.Periodic (weightedTheta 2 1) 1 := weightedTheta_periodic 2 1

example : (∑' n : ℤ, Real.exp (-(n : ℝ) ^ 2 / 1)) ≤ 1 + 2 * 1 :=
  tsum_exp_neg_sq_div_le one_pos

example :
    (∫ α in (0 : ℝ)..1,
      (∏ j : Fin 2, weightedTheta 1 1 ((if j = 0 then (1 : ℝ) else -1) * α)) *
        Complex.exp (-2 * Real.pi * Complex.I * (0 : ℂ) * (α : ℂ))) =
      (weightedDiagQuadCount (fun j : Fin 2 => if j = 0 then 1 else -1)
        (fun _ => 1) 0 1 : ℂ) := by
  simpa using integral_weightedTheta_prod_eq_weightedDiagQuadCount
    (fun j : Fin 2 => if j = 0 then 1 else -1) (fun _ => le_rfl) one_pos 0

example : 0 ≤ weightedDiagQuadCount (fun j : Fin 2 => if j = 0 then 1 else -1)
    (fun _ : Fin 2 => 1) 0 1 := by
  have h := weightedDiagQuadCount_ge_card_mul_exp
    (fun j : Fin 2 => if j = 0 then (1 : ℤ) else -1)
    (fun _ : Fin 2 => le_rfl) one_pos 0 (B := 0) (by norm_num)
  have hnonneg : 0 ≤ Real.exp (-(Fintype.card (Fin 2) : ℝ) * Real.pi) *
      (((Fintype.piFinset (fun _ : Fin 2 => Finset.Icc (-(0 : ℤ)) (0 : ℤ))).filter
        (fun y : Fin 2 → ℤ => (∀ j : Fin 2, (((fun _ : Fin 2 => (1 : ℕ)) j : ℤ) ∣ y j)) ∧
          (∑ j : Fin 2, (if j = 0 then (1 : ℤ) else -1) * (y j) ^ 2) = 0)).card : ℝ) := by
    positivity
  exact hnonneg.trans h

example (β : ℝ) :
    (∏ j : Fin 2,
      ((((1 : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) -
        2 * Complex.I * ((if j = 0 then (1 : ℤ) else -1 : ℤ) : ℂ) * (β : ℂ)) ^ (1 / 2 : ℂ)) =
      (((Real.sqrt ((1 : ℝ) ^ (-4 : ℤ) + 4 * β ^ 2)) ^ 1 : ℝ) : ℂ) := by
  have hunit : ∀ j : Fin 2, (if j = 0 then (1 : ℤ) else -1) = 1 ∨
      (if j = 0 then (1 : ℤ) else -1) = -1 := fun j => by fin_cases j <;> simp
  have hbal : (Finset.univ.filter fun j : Fin 2 => (if j = 0 then (1 : ℤ) else -1) = 1).card =
      (Finset.univ.filter fun j : Fin 2 => (if j = 0 then (1 : ℤ) else -1) = -1).card := by
    decide
  have hcard1 :
      (Finset.univ.filter fun j : Fin 2 => (if j = 0 then (1 : ℤ) else -1) = 1).card = 1 := by
    decide
  have h := prod_cpow_half_balanced_eq_lorentzian hunit hbal one_pos β
  rw [hcard1] at h
  exact h

example : (∫ β in (1 : ℝ)..2, ((1 : ℝ) ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹) ≤ 1 / (4 * 1) :=
  lorentzian_outer_int_le one_pos one_pos (by norm_num)

example :
    (∫ β in (-1 / 2 : ℝ)..(1 / 2 : ℝ), ((1 : ℝ) ^ (-4 : ℤ) + 4 * β ^ 2)⁻¹ *
      ∏ k : Fin 1, ‖Complex.exp (-(Real.pi : ℂ) * ((fun _ : Fin 1 => (1 : ℤ)) k : ℂ) ^ 2 /
        ((1 : ℂ) ^ 2 * ((fun _ : Fin 1 => (1 : ℕ)) k : ℂ) ^ 2 *
          ((((1 : ℝ) ^ (-2 : ℤ) : ℝ) : ℂ) -
            2 * Complex.I * ((fun _ : Fin 1 => (1 : ℤ)) k : ℂ) * (β : ℂ))))‖) ≤
      (1 / 2 - (-1 / 2)) * 1 ^ 2 * (∏ _k : Fin 1, (1 : ℝ)) ^ 2 * 1 ^ 2 *
        ∏ _k : Fin 1, Real.exp (-(1 : ℝ) ^ 2 / (4 * (1 : ℝ) ^ 2)) := by
  have hh : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 := fun h0 => by
    have hval := congr_fun h0 0
    simp at hval
  have hres := lorentzian_nonzero_h_int_le_of_le_two_pi (ι := Fin 1) one_pos (C := 2)
    (by norm_num) (by linarith [Real.pi_gt_three]) (q := 1) one_pos (fun _ => 1)
    (fun _ => by norm_num) (D := fun _ => 1) (fun _ => le_rfl) hh
    (a := -1 / 2) (b := 1 / 2) (by norm_num) fun β hβ => by
      have hβ_abs : β ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        have ha : |β| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hβ.left], by linarith [hβ.right]⟩
        nlinarith [sq_abs β, abs_nonneg β]
      norm_num at *
      linarith
  simpa using hres

end PaperLib.NumberTheory.Analytic
