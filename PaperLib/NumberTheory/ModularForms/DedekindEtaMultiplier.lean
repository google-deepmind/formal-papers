/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.NumberTheory.DedekindSum

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import PaperLib.NumberTheory.ModularForms.IsekiFunctionalEquation

/-!
# Dedekind's Eta-Multiplier System on $\mathrm{SL}_2(\mathbb{Z})$

This module defines the explicit Dedekind $\eta$-multiplier $\epsilon(\gamma)$ in terms of
`TauCeti.dedekindSum` and proves Dedekind's transformation law for $\eta(\tau)$ under
$\mathrm{SL}_2(\mathbb{Z})$ via `ModularForm.iseki_functional_equation` and
`ModularForm.tsum_log_one_sub_exp_inv_eq`. All results are proved under standard Lean axioms.

## Main definitions

* `ModularForm.dedekindEtaMultiplier`: explicit Dedekind $\eta$-multiplier $\epsilon(\gamma)$ on
  $\mathrm{SL}_2(\mathbb{Z})$ in terms of `TauCeti.dedekindSum`.

## Main results

* `ModularForm.dedekindEtaMultiplier_def`, `ModularForm.dedekindEtaMultiplier_of_pos`,
  `ModularForm.dedekindEtaMultiplier_of_zero`, `ModularForm.dedekindEtaMultiplier_of_neg`,
  `ModularForm.dedekindEtaMultiplier_one`, `ModularForm.dedekindEtaMultiplier_T`,
  `ModularForm.dedekindEtaMultiplier_S`: case characterizations and generator evaluations of
  $\epsilon(\gamma)$ on $\mathrm{SL}_2(\mathbb{Z})$.
* `ModularForm.eta_SL_smul_of_pos`, `ModularForm.eta_SL_smul_of_nonneg`,
  `ModularForm.eta_SL_smul_dedekind`, `ModularForm.eta_SL_smul_S_I_nonvacuous`: Dedekind's
  $\eta$-transformation law on $\mathrm{SL}_2(\mathbb{Z})$ and non-vacuity witness at
  $(\gamma, \tau) = (S, i)$.

## References

* T. M. Apostol, *Modular Functions and Dirichlet Series in Number Theory*, 2nd ed., Springer,
  New York, 1990, Chapter 3, Theorem 3.4, doi:10.1007/978-1-4612-0999-7.
* R. A. Rankin, *Modular Forms and Functions*, Cambridge University Press, Cambridge, 1977,
  doi:10.1017/cbo9780511566035.
* T. Miyake, *Modular Forms*, Springer, Berlin, 1989, doi:10.1007/3-540-29593-3.
* Maher Me'meh, Ali Saraeb, *A generalization of Iseki Formula and the transformation of $θ_1(z,
  τ)$*, arXiv:2209.01131 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Real Filter Set Finset
open UpperHalfPlane hiding I
open scoped Topology MatrixGroups

namespace ModularForm

section DedekindEtaMultiplier

/-- The explicit Dedekind $\eta$-multiplier $\epsilon(\gamma) \in \mathbb{C}$ for
$\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, defined in
terms of the classical Dedekind sum $s(-d, c) \in \mathbb{Q}$. -/
@[expose]
noncomputable def dedekindEtaMultiplier (γ : SL(2, ℤ)) : ℂ :=
  if γ 1 0 = 0 then
    exp (Real.pi * I * (((γ 0 1 * γ 1 1 : ℤ) : ℚ) / 12 + ((γ 1 1 : ℤ) : ℚ) / 4))
  else if 0 < γ 1 0 then
    exp (Real.pi * I * (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((γ 1 0 : ℤ) : ℚ)) +
      TauCeti.dedekindSum (-γ 1 1) (γ 1 0)))
  else -I * exp (Real.pi * I * ((((-γ 0 0 - γ 1 1 : ℤ) : ℚ) / (12 * ((-γ 1 0 : ℤ) : ℚ))) +
      TauCeti.dedekindSum (γ 1 1) (-γ 1 0)))

/-- Definitional unfolding of `ModularForm.dedekindEtaMultiplier`. -/
theorem dedekindEtaMultiplier_def (γ : SL(2, ℤ)) : dedekindEtaMultiplier γ = if γ 1 0 = 0 then
    exp (Real.pi * I * (((γ 0 1 * γ 1 1 : ℤ) : ℚ) / 12 + ((γ 1 1 : ℤ) : ℚ) / 4))
  else if 0 < γ 1 0 then
    exp (Real.pi * I * (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((γ 1 0 : ℤ) : ℚ)) +
      TauCeti.dedekindSum (-γ 1 1) (γ 1 0)))
  else -I * exp (Real.pi * I * ((((-γ 0 0 - γ 1 1 : ℤ) : ℚ) / (12 * ((-γ 1 0 : ℤ) : ℚ))) +
      TauCeti.dedekindSum (γ 1 1) (-γ 1 0))) := rfl

/-- Explicit evaluation of `ModularForm.dedekindEtaMultiplier` when $c = \gamma_{1,0} > 0$. -/
theorem dedekindEtaMultiplier_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) :
    dedekindEtaMultiplier γ = exp (Real.pi * I *
      (((γ 0 0 + γ 1 1 : ℤ) : ℚ) / (12 * ((γ 1 0 : ℤ) : ℚ)) +
        TauCeti.dedekindSum (-γ 1 1) (γ 1 0))) := by
  rw [dedekindEtaMultiplier_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc.ne',
    ite_eq_left_iff.mpr fun h ↦ absurd hc h]

/-- Explicit evaluation of `ModularForm.dedekindEtaMultiplier` when $c = \gamma_{1,0} = 0$. -/
theorem dedekindEtaMultiplier_of_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) :
    dedekindEtaMultiplier γ = exp (Real.pi * I *
      (((γ 0 1 * γ 1 1 : ℤ) : ℚ) / 12 + ((γ 1 1 : ℤ) : ℚ) / 4)) := by
  rw [dedekindEtaMultiplier_def, ite_eq_left_iff.mpr fun h ↦ absurd hc h]

/-- Explicit evaluation of `ModularForm.dedekindEtaMultiplier` when $c = \gamma_{1,0} < 0$,
relating $\epsilon(\gamma)$ to $\epsilon(-\gamma)$. -/
theorem dedekindEtaMultiplier_of_neg {γ : SL(2, ℤ)} (hc : γ 1 0 < 0) :
    dedekindEtaMultiplier γ = -I * dedekindEtaMultiplier (-γ) := by
  rw [dedekindEtaMultiplier_def, ite_eq_right_iff.mpr fun h ↦ absurd h hc.ne,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hc.le),
    dedekindEtaMultiplier_of_pos (by simp [hc])]; simp [sub_eq_add_neg]

/-- Evaluation of `ModularForm.dedekindEtaMultiplier` at $I \in \mathrm{SL}_2(\mathbb{Z})$. -/
@[simp] theorem dedekindEtaMultiplier_one : dedekindEtaMultiplier 1 = exp (Real.pi * I / 4) := by
  rw [dedekindEtaMultiplier_of_zero (by simp)]; congr 1; simp; ring

/-- Evaluation of `ModularForm.dedekindEtaMultiplier` at
$T = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$. -/
@[simp] theorem dedekindEtaMultiplier_T :
    dedekindEtaMultiplier ModularGroup.T = exp (Real.pi * I / 3) := by
  rw [dedekindEtaMultiplier_of_zero (by simp [ModularGroup.T])]
  simp only [ModularGroup.T, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Int.cast_one]; congr 1; push_cast; ring

/-- Evaluation of `ModularForm.dedekindEtaMultiplier` at
$S = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$. -/
@[simp] theorem dedekindEtaMultiplier_S : dedekindEtaMultiplier ModularGroup.S = 1 := by
  rw [dedekindEtaMultiplier_of_pos (by simp [ModularGroup.S])]; simp

private lemma re_inv_pos_of_re_pos {w : ℂ} (hw : 0 < w.re) : 0 < w⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hw (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hw)

private lemma neg_two_pi_mul_neg {x : ℝ} (hx : 0 < x) : -2 * Real.pi * x < 0 := by
  have : 0 < 2 * Real.pi * x := by positivity
  linarith

private lemma exp_add_int_two_pi_I (z : ℂ) (k : ℤ) :
    Complex.exp (z + (k : ℂ) * (2 * Real.pi * Complex.I)) = Complex.exp z := by
  rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma coprime_not_dvd_mul_nat_add_one {c : ℕ} {x : ℤ} (hcop : IsCoprime (c : ℤ) x)
    {r : ℕ} (hr : r < c - 1) : ¬ ((c : ℤ) ∣ -x * ((r : ℤ) + 1)) := by
  rintro ⟨q, hq⟩
  obtain ⟨q', hq'⟩ := hcop.dvd_of_dvd_mul_right (⟨-q, by linarith⟩ : (c : ℤ) ∣ ((r : ℤ) + 1) * x)
  have : (0 : ℤ) ≤ r := Nat.cast_nonneg r; have : (r : ℤ) + 1 < (c : ℤ) := by omega
  have : 1 ≤ q' := by nlinarith
  have : (c : ℤ) ≤ (c : ℤ) * q' := by nlinarith
  omega

private lemma norm_nat_add_one (k : ℕ) : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
  rw [(show ((k : ℂ) + 1) = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl),
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma norm_exp_neg_two_pi_mul_lt_one {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.exp (-2 * Real.pi * (a : ℂ) * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff,
    (show (-2 * (Real.pi : ℂ) * (a : ℂ) * w).re = -2 * Real.pi * a * w.re by simp [mul_assoc])]
  simpa [mul_assoc] using neg_two_pi_mul_neg (mul_pos ha hw)

private lemma norm_exp_neg_two_pi_nat_mul_lt_one (n : ℕ) {w : ℂ} (hw : 0 < w.re) :
    ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * w)‖ < 1 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    norm_exp_neg_two_pi_mul_lt_one (by positivity : (0 : ℝ) < n + 1) hw

private lemma norm_log_one_sub_le_div {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z)‖ ≤ ‖z‖ / (1 - ‖z‖) := by
  have hgeom := (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left ‖z‖
  have hterm : ∀ m : ℕ, ‖z ^ (m + 1) / ((m : ℂ) + 1)‖ ≤ ‖z‖ * ‖z‖ ^ m := fun m ↦ by
    rw [norm_div, norm_pow, pow_succ', norm_nat_add_one]
    exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsum := hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  rw [← norm_neg, ← (Complex.hasSum_taylorSeries_neg_log' hz).tsum_eq, div_eq_mul_inv,
    ← tsum_geometric_of_lt_one (norm_nonneg z) hz, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hterm hgeom)

private lemma exp_tsum_log_one_sub_eq_tprod {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ < 1)
    (hs : Summable fun n ↦ ‖z n‖) :
    Complex.exp (∑' n : ℕ, Complex.log (1 - z n)) = ∏' n : ℕ, (1 - z n) := by
  have hlog : Summable fun n ↦ Complex.log (1 - z n) := by
    refine .of_norm_bounded_eventually (hs.mul_left (3 / 2)) ?_; rw [Nat.cofinite_eq_atTop]
    filter_upwards [hs.tendsto_atTop_zero.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    simpa [sub_eq_add_neg] using
      Complex.norm_log_one_add_half_le_self (by simpa using hn.le : ‖-z n‖ ≤ 1 / 2)
  have hne : ∀ n, 1 - z n ≠ 0 := fun n h ↦ by
    have : ‖z n‖ = 1 := by simp [← sub_eq_zero.mp h]
    linarith [hz n]
  refine (HasProd.tprod_eq ?_).symm; rw [HasProd]
  convert (Complex.continuous_exp.tendsto _).comp hlog.hasSum using 1
  ext s; simp [Complex.exp_sum, Complex.exp_log (hne _)]

private lemma summable_norm_exp_neg_two_pi_mul {z : ℂ} (hz : 0 < z.re) :
    Summable fun n : ℕ ↦ ‖Complex.exp (-2 * Real.pi * ((n : ℂ) + 1) * z)‖ := by
  have hr : Real.exp (-2 * Real.pi * z.re) < 1 := by
    rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hz
  refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hr).mul_left
    (Real.exp (-2 * Real.pi * z.re))).congr fun n ↦ ?_
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1
  rw [(show (-2 * (Real.pi : ℂ) * ((n : ℂ) + 1) * z).re =
    -2 * Real.pi * ((n : ℝ) + 1) * z.re by simp [mul_assoc])]; ring

private lemma norm_exp_shift_eq (a b : ℝ) (w : ℂ) (n : ℕ) :
    ‖exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b))‖ =
      Real.exp (-2 * Real.pi * a * w.re) * Real.exp (-2 * Real.pi * w.re) ^ n := by
  rw [Complex.norm_exp, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; simp [mul_assoc]; ring

private lemma summable_log_one_sub_exp_shift {a b : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) :
    Summable fun n : ℕ ↦ log (1 - exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * b))) := by
  let r : ℝ := Real.exp (-2 * Real.pi * a * w.re); let rw_r : ℝ := Real.exp (-2 * Real.pi * w.re)
  have hr_lt : r < 1 := by
    rw [Real.exp_lt_one_iff]; simpa [mul_assoc] using neg_two_pi_mul_neg (mul_pos ha hw)
  have hrw : rw_r < 1 := by rw [Real.exp_lt_one_iff]; exact neg_two_pi_mul_neg hw
  refine (((summable_geometric_of_lt_one (Real.exp_pos _).le hrw).mul_left
    (r * (1 - r)⁻¹)).congr fun n ↦ by ring :
    Summable fun n : ℕ ↦ r * rw_r ^ n / (1 - r)).of_norm_bounded fun n ↦ ?_
  have h1 : rw_r ^ n ≤ 1 := pow_le_one₀ (Real.exp_pos _).le hrw.le
  refine (norm_log_one_sub_le_div
    (by rw [norm_exp_shift_eq]; nlinarith [Real.exp_pos (-2 * Real.pi * a * w.re)])).trans ?_
  rw [norm_exp_shift_eq]; exact div_le_div_of_nonneg_left (by positivity) (by linarith)
    (by nlinarith [Real.exp_pos (-2 * Real.pi * a * w.re)])

private lemma eta_eq_exp_tsum_log (τ : ℍ) : η (τ : ℂ) = exp (Real.pi * I * (τ : ℂ) / 12 +
    ∑' n : ℕ, log (1 - exp (2 * Real.pi * I * ((n : ℂ) + 1) * (τ : ℂ)))) := by
  have hre : 0 < (-I * (τ : ℂ)).re := by simp [τ.im_pos]
  have hz : ∀ n : ℕ, ‖exp (2 * Real.pi * I * ((n : ℂ) + 1) * (τ : ℂ))‖ < 1 := fun n ↦ by
    rw [show 2 * (Real.pi : ℂ) * I * ((n : ℂ) + 1) * (τ : ℂ) =
      -2 * Real.pi * ((n : ℂ) + 1) * (-I * (τ : ℂ)) by ring]
    simpa [Nat.cast_add, Nat.cast_one] using
      norm_exp_neg_two_pi_mul_lt_one (by positivity : (0 : ℝ) < n + 1) hre
  have hs : Summable fun n : ℕ ↦ ‖exp (2 * Real.pi * I * ((n : ℂ) + 1) * (τ : ℂ))‖ :=
    (summable_norm_exp_neg_two_pi_mul hre).congr fun n ↦ by congr 2; ring
  rw [eta, Function.Periodic.qParam, Complex.exp_add, exp_tsum_log_one_sub_eq_tprod hz hs]
  exact congrArg₂ (· * ·) (by congr 1; push_cast; ring) (tprod_congr fun n ↦ by rw [eta_q_eq_cexp])

private lemma tsum_nat_split_mod {c : ℕ} (hc : 0 < c) {f : ℕ → ℂ} (hf : Summable f) :
    (∑' n : ℕ, f n) = ∑ r ∈ range c, ∑' k : ℕ, f (k * c + r) := by
  let e : ℕ × Fin c ≃ ℕ :=
    { toFun := fun p ↦ p.1 * c + p.2.val, invFun := fun n ↦ (n / c, ⟨n % c, Nat.mod_lt n hc⟩)
      left_inv := fun ⟨k, r⟩ ↦ Prod.ext
        (by dsimp only; rw [Nat.add_comm, Nat.add_mul_div_right _ _ hc, Nat.div_eq_of_lt r.isLt,
          zero_add]) (Fin.ext (by dsimp only; simp [Nat.add_mod, Nat.mod_eq_of_lt r.isLt]))
      right_inv := fun n ↦ by dsimp only; exact Nat.div_add_mod' n c }
  have hsum_prod := e.summable_iff.mpr hf
  have hsum_r : ∀ r : Fin c, Summable fun k : ℕ ↦ f (e (k, r)) := fun r ↦
    hf.comp_injective fun _ _ h ↦ mul_right_cancel₀ hc.ne' (Nat.add_right_cancel h)
  rw [← e.tsum_eq f]; change ∑' p : ℕ × Fin c, (f ∘ e) p = _
  rw [hsum_prod.tsum_prod' fun k ↦ hsum_prod.prod_factor k]; simp only [tsum_fintype,
    Function.comp_apply, Summable.tsum_finsetSum (s := Finset.univ)
      (f := fun r : Fin c ↦ fun k : ℕ ↦ f (e (k, r))) (fun r _ ↦ hsum_r r)]
  exact (Finset.sum_fin_eq_sum_range _).trans
    (Finset.sum_congr rfl fun r hr ↦ by simp [e, mem_range.mp hr])

private lemma isekiLambdaThree_one_sub (α β : ℝ) (w : ℂ) :
    isekiLambdaThree (1 - α) (1 - β) w = isekiLambdaThree α β w := by
  rw [isekiLambdaThree_def, isekiLambdaThree_def]; congr 1; refine tsum_congr fun n ↦ ?_
  rw [(show -2 * (Real.pi : ℂ) * (((n : ℂ) + ((1 - α : ℝ) : ℂ)) * w - I * ((1 - β : ℝ) : ℂ)) =
      -2 * Real.pi * (((n : ℂ) + 1 - α) * w + I * β) + (1 : ℤ) * (2 * Real.pi * I) by
      push_cast; ring), exp_add_int_two_pi_I,
    (show -2 * (Real.pi : ℂ) * (((n : ℂ) + 1 - ((1 - α : ℝ) : ℂ)) * w + I * ((1 - β : ℝ) : ℂ)) =
      -2 * Real.pi * (((n : ℂ) + α) * w - I * β) + (-1 : ℤ) * (2 * Real.pi * I) by
      push_cast; ring), exp_add_int_two_pi_I, add_comm]

private lemma fract_neg_int_mul_div_mem_Ioo {c : ℕ} {d : ℤ} (hcop : IsCoprime (c : ℤ) d)
    {r : ℕ} (hr : r ∈ range (c - 1)) : 0 < Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) ∧
      Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) < 1 := by
  refine ⟨lt_iff_le_and_ne.mpr ⟨Int.fract_nonneg _, fun h0 ↦ ?_⟩, Int.fract_lt_one _⟩
  have h0' := h0.symm; rw [Int.fract_eq_iff] at h0'; obtain ⟨m, hm⟩ := h0'.2.2
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := mem_range.mp hr; omega)
  have hZ : -(d * ((r : ℤ) + 1)) = m * (c : ℤ) := by
    exact_mod_cast (by have := congrArg (· * (c : ℝ)) hm; field_simp [hc0] at this; linarith :
      -((d : ℝ) * ((r : ℝ) + 1)) = (m : ℝ) * (c : ℝ))
  exact coprime_not_dvd_mul_nat_add_one hcop (mem_range.mp hr) ⟨m, by linarith⟩

private lemma tsum_log_one_sub_exp_shift_add_int (a b : ℝ) (k : ℤ) (w : ℂ) :
    (∑' n : ℕ, log (1 - exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * ((b + (k : ℝ) : ℝ) : ℂ))))) =
      ∑' n : ℕ, log (1 - exp (-2 * Real.pi * (((n : ℂ) + a) * w + I * (b : ℂ)))) := by
  refine tsum_congr fun n ↦ ?_; congr 2
  rw [(show -2 * (Real.pi : ℂ) * (((n : ℂ) + a) * w + I * ((b + (k : ℝ) : ℝ) : ℂ)) =
      -2 * Real.pi * (((n : ℂ) + a) * w + I * b) + (-k : ℤ) * (2 * Real.pi * I) by
      push_cast; ring), exp_add_int_two_pi_I]

private lemma twice_tsum_log_one_sub_exp_mod_eq {c : ℕ} (hc : 0 < c) {d : ℤ} {w : ℂ}
    (hw : 0 < w.re) : 2 * (∑' n : ℕ, log (1 - exp (-2 * Real.pi * ((n : ℂ) + 1) *
        (w / (c : ℂ) + I * (d : ℂ) / (c : ℂ))))) =
      2 * (∑' k : ℕ, log (1 - exp (-2 * Real.pi * ((k : ℂ) + 1) * w))) -
        ∑ r ∈ range (c - 1), isekiLambdaThree (((r : ℝ) + 1) / (c : ℝ))
          (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))) w := by
  have hc0 : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  let w' : ℂ := w / (c : ℂ) + I * (d : ℂ) / (c : ℂ)
  have hw' : 0 < w'.re := by dsimp [w']; simp [div_pos hw (Nat.cast_pos.mpr hc)]
  have hsum_all : Summable fun n : ℕ ↦ log (1 - exp (-2 * Real.pi * ((n : ℂ) + 1) * w')) :=
    (summable_log_one_sub_exp_shift (b := 0) zero_lt_one hw').congr fun n ↦ by
      congr 3; push_cast; ring
  let logS : ℝ → ℝ → ℂ := fun a b ↦
    ∑' k : ℕ, log (1 - exp (-2 * Real.pi * (((k : ℂ) + a) * w + I * b)))
  let g : ℕ → ℂ := fun r ↦ logS (((r : ℝ) + 1) / (c : ℝ)) ((d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))
  have hinner : ∀ r : ℕ, (∑' k : ℕ,
      log (1 - exp (-2 * Real.pi * (((k * c + r : ℕ) : ℂ) + 1) * w'))) = g r := fun r ↦
    tsum_congr fun k ↦ by
      congr 2; rw [(show -2 * (Real.pi : ℂ) * (((k * c + r : ℕ) : ℂ) + 1) * w' = -2 * Real.pi *
          (((k : ℂ) + (((r : ℝ) + 1) / (c : ℝ) : ℝ)) * w + I * ((d : ℝ) * ((r : ℝ) + 1) /
            (c : ℝ) : ℝ)) + (-(k : ℤ) * d : ℤ) * (2 * Real.pi * I) by
        dsimp [w']; push_cast; field_simp [hc0]; ring), exp_add_int_two_pi_I]
  change 2 * (∑' n : ℕ, log (1 - exp (-2 * Real.pi * ((n : ℂ) + 1) * w'))) = _
  rw [tsum_nat_split_mod hc hsum_all]; simp_rw [hinner]
  have hrange : range c = insert (c - 1) (range (c - 1)) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
      Finset.insert_Ico_right_eq_Ico_add_one (by omega)]; congr 1; omega
  have hg_last : g (c - 1) = ∑' k : ℕ, log (1 - exp (-2 * Real.pi * ((k : ℂ) + 1) * w)) := by
    have hcr : ((c - 1 : ℕ) : ℝ) + 1 = (c : ℝ) := by exact_mod_cast Nat.sub_add_cancel hc
    dsimp [g, logS]; rw [hcr, div_self hcR, mul_div_cancel_right₀ _ hcR,
      (show (d : ℝ) = 0 + (d : ℝ) by ring), tsum_log_one_sub_exp_shift_add_int]
    exact tsum_congr fun k ↦ by congr 3; push_cast; ring
  rw [hrange, Finset.sum_insert Finset.notMem_range_self, hg_last, two_mul, add_add_add_comm,
    ← two_mul, sub_eq_add_neg]; congr 1; conv_lhs => arg 2; rw [← Finset.sum_range_reflect]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_lt : r < c - 1 := mem_range.mp hr
  set α : ℝ := ((r : ℝ) + 1) / (c : ℝ); set β : ℝ := Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))
  let m0 : ℤ := ⌊-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)⌋
  have hfl : -(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ) = (m0 : ℝ) + β := (Int.floor_add_fract _).symm
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have h1α_pos : 0 < 1 - α := by
    dsimp [α]; rw [sub_pos, div_lt_one (Nat.cast_pos.mpr hc)]; exact_mod_cast (by omega : r + 1 < c)
  have hs1' := (summable_log_one_sub_exp_shift (b := -β) hα_pos hw).congr fun k ↦ show
    log (1 - exp (-2 * Real.pi * (((k : ℂ) + α) * w + I * ((-β : ℝ) : ℂ)))) =
      log (1 - exp (-2 * Real.pi * (((k : ℂ) + α) * w - I * β))) by congr 3; push_cast; ring
  have hs2' := (summable_log_one_sub_exp_shift (b := β) h1α_pos hw).congr fun k ↦ show
    log (1 - exp (-2 * Real.pi * (((k : ℂ) + ((1 - α : ℝ) : ℂ)) * w + I * β))) =
      log (1 - exp (-2 * Real.pi * (((k : ℂ) + 1 - α) * w + I * β))) by congr 3; push_cast; ring
  have hrefl : (((c - 1 - 1 - r : ℕ) : ℝ) + 1) / (c : ℝ) = 1 - α := by
    have hcast' : ((c - 1 - 1 - r + 1 : ℕ) : ℝ) = ((c - (r + 1) : ℕ) : ℝ) :=
      congrArg Nat.cast (by omega)
    rw [Nat.cast_sub (by omega : r + 1 ≤ c), Nat.cast_add, Nat.cast_one,
      Nat.cast_add, Nat.cast_one] at hcast'
    dsimp [α]; rw [hcast']; field_simp [hcR]
  have hg1 : g r = ∑' k : ℕ, log (1 - exp (-2 * Real.pi * (((k : ℂ) + α) * w - I * β))) := by
    dsimp only [g, logS]; rw [mul_div_assoc]
    rw [show (d : ℝ) * (((r : ℝ) + 1) / (c : ℝ)) = -β + ((-m0 : ℤ) : ℝ) by
      push_cast; field_simp [hcR] at hfl ⊢; linarith, tsum_log_one_sub_exp_shift_add_int]
    exact tsum_congr fun k ↦ by
      congr 3; rw [show (α : ℂ) = (((r : ℝ) + 1) / (c : ℝ) : ℝ) by rfl]; push_cast; ring
  have hg2 : g (c - 1 - 1 - r) =
      ∑' k : ℕ, log (1 - exp (-2 * Real.pi * (((k : ℂ) + 1 - α) * w + I * β))) := by
    dsimp [g, logS]; rw [hrefl, mul_div_assoc, hrefl]
    rw [show (d : ℝ) * (1 - α) = β + ((d + m0 : ℤ) : ℝ) by
      dsimp [α]; push_cast; field_simp [hcR] at hfl ⊢; linarith, tsum_log_one_sub_exp_shift_add_int]
    exact tsum_congr fun k ↦ by congr 3; push_cast; ring
  rw [isekiLambdaThree_def, neg_neg]; change g r + g (c - 1 - 1 - r) = _
  rw [hg1, hg2, ← hs1'.tsum_add hs2']

private lemma residue_perm_mod_sub_one {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) :
    ∃ φ : ℕ → ℕ, Set.BijOn φ (Finset.range (c - 1)) (Finset.range (c - 1)) ∧ (∀ r ∈ range (c - 1),
        ((φ r : ℝ) + 1) / (c : ℝ) = Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))) ∧
      (∀ r ∈ range (c - 1),
        Int.fract (-((-a : ℤ) : ℝ) * ((φ r : ℝ) + 1) / (c : ℝ)) = 1 - ((r : ℝ) + 1) / (c : ℝ)) := by
  have hcZ : (0 : ℤ) < (c : ℤ) := Nat.cast_pos.mpr hc
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'; obtain ⟨q0, hq0⟩ := had.symm.dvd
  have hcop_d : IsCoprime (c : ℤ) d := ⟨-q0, a, by linear_combination hq0⟩
  have hcop_a : IsCoprime (c : ℤ) a := ⟨-q0, d, by linear_combination hq0⟩
  let step : ℤ → ℕ → ℕ := fun x r ↦ ((-x * ((r : ℤ) + 1)) % (c : ℤ)).toNat - 1
  have hstep : ∀ {x : ℤ}, IsCoprime (c : ℤ) x → ∀ r ∈ range (c - 1),
      step x r ∈ range (c - 1) ∧ ((step x r : ℤ) + 1) = (-x * ((r : ℤ) + 1)) % (c : ℤ) := by
    intro x hcop r hr; set u : ℤ := -x * ((r : ℤ) + 1)
    have hnn := Int.emod_nonneg u hcZ.ne'; have hlt := Int.emod_lt_of_pos u hcZ
    have hne : u % (c : ℤ) ≠ 0 := fun h0 ↦
      coprime_not_dvd_mul_nat_add_one hcop (mem_range.mp hr) (Int.dvd_of_emod_eq_zero h0)
    have hto : ((u % (c : ℤ)).toNat : ℤ) = u % (c : ℤ) := Int.toNat_of_nonneg hnn
    change ((u % (c : ℤ)).toNat - 1) ∈ range (c - 1) ∧
      (((u % (c : ℤ)).toNat - 1 : ℕ) : ℤ) + 1 = u % (c : ℤ)
    rw [Finset.mem_range]; omega
  have hfract_mod : ∀ {u k : ℤ}, 0 ≤ k → k < (c : ℤ) → u ≡ k [ZMOD (c : ℤ)] →
      Int.fract ((u : ℝ) / (c : ℝ)) = (k : ℝ) / (c : ℝ) := by
    intro u k hk0 hkc hcongr; obtain ⟨q, hq⟩ := hcongr.symm.dvd
    have hR : (u : ℝ) / (c : ℝ) = (k : ℝ) / (c : ℝ) + (q : ℝ) := by
      have := congrArg (Int.cast : ℤ → ℝ) hq; push_cast at this ⊢; field_simp [hcR]; linarith
    rw [hR, Int.fract_add_intCast, Int.fract_eq_self]
    exact ⟨div_nonneg (by exact_mod_cast hk0) (Nat.cast_nonneg _),
      by rw [div_lt_one (Nat.cast_pos.mpr hc)]; exact_mod_cast hkc⟩
  have hinv : ∀ {x y : ℤ}, IsCoprime (c : ℤ) x → y * x ≡ 1 [ZMOD (c : ℤ)] →
      ∀ r ∈ range (c - 1), step y (step x r) = r := by
    intro x y hcop hyx r hr; have hr_lt := mem_range.mp hr
    have hcongr : -y * ((step x r : ℤ) + 1) ≡ (r : ℤ) + 1 [ZMOD (c : ℤ)] := by
      rw [(hstep hcop r hr).2]; refine (Int.ModEq.mul_left (-y) (Int.mod_modEq _ _)).trans ?_
      simpa [mul_assoc, neg_mul, mul_neg, neg_neg] using Int.ModEq.mul_right ((r : ℤ) + 1) hyx
    have hto : (((-y * ((step x r : ℤ) + 1)) % (c : ℤ)).toNat : ℤ) = (r : ℤ) + 1 := by
      rw [hcongr.eq.trans (Int.emod_eq_of_lt (by omega) (by omega)), Int.toNat_of_nonneg (by omega)]
    dsimp [step] at hto ⊢; omega
  refine ⟨step d, Set.BijOn.mk (fun r hr ↦ (hstep hcop_d r hr).1)
    (fun r1 hr1 r2 hr2 h12 ↦ by rw [← hinv hcop_d had r1 hr1, ← hinv hcop_d had r2 hr2, h12])
    (fun j hj ↦ ⟨step a j, (hstep hcop_a j hj).1,
      hinv hcop_a (by simpa [mul_comm] using had) j hj⟩), fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · let u : ℤ := -d * ((r : ℤ) + 1)
    have hcast : ((step d r : ℝ) + 1) / (c : ℝ) = ((u % (c : ℤ) : ℤ) : ℝ) / (c : ℝ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℝ) / (c : ℝ)) (hstep hcop_d r hr).2
      push_cast at this; exact this
    rw [hcast, show -(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ) = (u : ℝ) / (c : ℝ) by
        dsimp [u]; push_cast; rfl,
      hfract_mod (Int.emod_nonneg u hcZ.ne') (Int.emod_lt_of_pos u hcZ) (Int.mod_modEq u _).symm]
  · have hr_lt := mem_range.mp hr
    have hcongr : -(-a) * ((step d r : ℤ) + 1) ≡ (c : ℤ) - ((r : ℤ) + 1) [ZMOD (c : ℤ)] := by
      rw [(hstep hcop_d r hr).2]
      refine (Int.ModEq.mul_left (-(-a)) (Int.mod_modEq _ _)).trans ?_
      have h1 : -(-a) * (-d * ((r : ℤ) + 1)) ≡ -(a * d) * ((r : ℤ) + 1) [ZMOD (c : ℤ)] := by
        simp [mul_assoc, neg_mul, mul_neg, neg_neg]
      exact h1.trans ((Int.ModEq.mul_right ((r : ℤ) + 1) (Int.ModEq.neg had)).trans
        (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩))
    have hres := hfract_mod (by omega) (by omega) hcongr
    push_cast at hres ⊢; rw [hres]; field_simp [hcR]

private lemma sum_range_shift_zero {α : Type*} [AddCommMonoid α] {c : ℕ} (hc : 0 < c) (f : ℕ → α) :
    (∑ k ∈ range c, f k) = f 0 + ∑ r ∈ range (c - 1), f (r + 1) := by
  have hrange : range c = insert 0 ((range (c - 1)).image (fun k : ℕ ↦ k + 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · rcases k with _ | k; · exact Or.inl rfl
      exact Or.inr ⟨k, by omega, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩); · exact hc
      omega
  rw [hrange, sum_insert (by simp), sum_image fun _ _ _ _ h ↦ Nat.add_right_cancel h]

private lemma sum_range_sub_one_bernoulliTwo_div {c : ℕ} (hc : 0 < c) :
    (∑ r ∈ range (c - 1), bernoulliFun 2 (((r : ℝ) + 1) / (c : ℝ))) =
      1 / (6 * (c : ℝ)) - 1 / 6 := by
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  have hs1 : ∀ m : ℕ, (∑ k ∈ range m, (k : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m ↦ by
    induction m with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hs2 : ∀ m : ℕ, (∑ k ∈ range m, (k : ℝ) ^ 2) =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := fun m ↦ by
    induction m with | zero => simp | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have hsum_all : (∑ k ∈ range c, bernoulliFun 2 ((k : ℝ) / (c : ℝ))) = 1 / (6 * (c : ℝ)) := by
    simp_rw [bernoulliFun_two, sum_add_distrib, sum_sub_distrib, div_pow, ← sum_div, sum_const,
      card_range, nsmul_eq_mul]; rw [hs1 c, hs2 c]; field_simp [hcR]; ring
  rw [sum_range_shift_zero hc] at hsum_all
  have hb0 : bernoulliFun 2 ((0 : ℕ) / (c : ℝ)) = 1 / 6 := by simp [bernoulliFun_two]
  have hshift : (∑ r ∈ range (c - 1), bernoulliFun 2 (((r + 1 : ℕ) : ℝ) / (c : ℝ))) =
      ∑ r ∈ range (c - 1), bernoulliFun 2 (((r : ℝ) + 1) / (c : ℝ)) := by simp
  linarith

private lemma sum_range_sub_one_g0Three {c : ℕ} (hc : 0 < c) {a d : ℤ}
    (had : a * d ≡ 1 [ZMOD (c : ℤ)]) (z : ℂ) :
    (∑ r ∈ range (c - 1), isekiG0Three (((r : ℝ) + 1) / (c : ℝ))
      (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ))) z) =
      (Real.pi : ℂ) / 6 * (z - z⁻¹) - (Real.pi : ℂ) / (6 * (c : ℂ)) * (z - z⁻¹) +
        2 * (Real.pi : ℂ) * Complex.I * (TauCeti.dedekindSum (-d) (c : ℤ) : ℂ) := by
  obtain ⟨φ, hφ_bij, hφ_eq, _⟩ := residue_perm_mod_sub_one hc had
  have hB2_α := sum_range_sub_one_bernoulliTwo_div hc
  have hB2_β :
      (∑ r ∈ range (c - 1), bernoulliFun 2 (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)))) =
        1 / (6 * (c : ℝ)) - 1 / 6 :=
    (sum_congr rfl fun r hr ↦ congrArg (bernoulliFun 2) (hφ_eq r hr).symm).trans
      ((Finset.sum_bij (fun r _ ↦ (φ r : ℕ)) hφ_bij.1 hφ_bij.2.1
        (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ_bij.2.2 hb; exact ⟨a, ha, rfl⟩)
        (fun _ _ ↦ rfl)).trans hB2_α)
  have hded_sum : (∑ r ∈ range (c - 1), bernoulliFun 1 (((r : ℝ) + 1) / (c : ℝ)) *
        bernoulliFun 1 (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)))) =
      (TauCeti.dedekindSum (-d) (c : ℤ) : ℝ) := by
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    have hcop_nd : IsCoprime (-d) (c : ℤ) := by
      obtain ⟨q, hq⟩ := had.symm.dvd
      exact ⟨-a, -q, by linear_combination hq⟩
    rw [hcop_nd.dedekindSum_eq, Rat.cast_sum]
    have hsum_Ioo : (∑ r ∈ Finset.Ioo (0 : ℤ) (c : ℤ),
        (((r : ℚ) / (c : ℤ) * (Int.fract (((-d * r : ℤ) : ℚ) / (c : ℤ)) - 1 / 2) : ℚ) : ℝ)) =
        ∑ r ∈ range (c - 1), (((r : ℝ) + 1) / (c : ℝ)) *
          (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) - 1 / 2) := by
      symm
      refine Finset.sum_bij (fun r _ ↦ (r : ℤ) + 1) ?_ ?_ ?_ ?_
      · intro r hr
        rw [Finset.mem_range] at hr
        rw [Finset.mem_Ioo]
        omega
      · intro r₁ _ r₂ _ h
        omega
      · intro k hk
        rw [Finset.mem_Ioo] at hk
        refine ⟨(k - 1).toNat, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _
        rw [Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_fract]
        push_cast
        ring
    have hsum_zero : (∑ r ∈ range (c - 1),
        (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) - 1 / 2)) = 0 := by
      have h1 : (∑ r ∈ range (c - 1),
          (Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c : ℝ)) - 1 / 2)) =
          ∑ r ∈ range (c - 1), (((r : ℝ) + 1) / (c : ℝ) - 1 / 2) :=
        (sum_congr rfl fun r hr ↦ by rw [hφ_eq r hr]).trans
          (Finset.sum_bij (fun r _ ↦ (φ r : ℕ)) hφ_bij.1 hφ_bij.2.1
            (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ_bij.2.2 hb; exact ⟨a, ha, rfl⟩)
            (fun _ _ ↦ rfl))
      rw [h1]
      have hrefl : ∑ r ∈ range (c - 1),
          ((((c - 1 - 1 - r : ℕ) : ℝ) + 1) / (c : ℝ) - 1 / 2) =
          ∑ r ∈ range (c - 1), (((r : ℝ) + 1) / (c : ℝ) - 1 / 2) :=
        Finset.sum_range_reflect (fun r ↦ ((r : ℝ) + 1) / (c : ℝ) - 1 / 2) (c - 1)
      have hpair : ∑ r ∈ range (c - 1),
          (((((c - 1 - 1 - r : ℕ) : ℝ) + 1) / (c : ℝ) - 1 / 2) +
            (((r : ℝ) + 1) / (c : ℝ) - 1 / 2)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr_lt : r < c - 1 := Finset.mem_range.mp hr
        have hcast : ((c - 1 - 1 - r : ℕ) : ℝ) + 1 = (c : ℝ) - ((r : ℝ) + 1) := by
          have hsub : c - 1 - 1 - r + 1 = c - (r + 1) := by omega
          have hsubR : ((c - 1 - 1 - r + 1 : ℕ) : ℝ) = ((c - (r + 1) : ℕ) : ℝ) :=
            congrArg Nat.cast hsub
          rw [Nat.cast_sub (by omega : r + 1 ≤ c)] at hsubR
          push_cast at hsubR ⊢
          linarith
        rw [hcast]
        field_simp [hcR]
        ring
      rw [Finset.sum_add_distrib, hrefl, ← two_mul] at hpair
      linarith
    rw [hsum_Ioo]
    simp_rw [bernoulliFun_one, sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_zero, mul_zero, sub_zero]
  simp_rw [isekiG0Three_def]; rw [sum_add_distrib, sum_sub_distrib]
  simp_rw [mul_assoc, ← mul_sum, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rw [hB2_α, hB2_β, hded_sum]; push_cast; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Dedekind's $\eta$-multiplier transformation law for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with
$c = \gamma_{1,0} > 0$:
$\eta(\gamma \cdot \tau) = \epsilon(\gamma)\,(-i(c\tau + d))^{1/2}\,\eta(\tau)$. -/
theorem eta_SL_smul_of_pos {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (τ : ℍ) : η ((γ • τ : ℍ) : ℂ) =
      dedekindEtaMultiplier γ * (-I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * η τ := by
  -- Step 1: Set `z = -I * (c₀ * τ + d)` with `Re(z) > 0` and express `-I * τ`, `-I * (γ • τ)`.
  let a : ℤ := γ 0 0; let b : ℤ := γ 0 1; let c0 : ℕ := (γ 1 0).natAbs; let d : ℤ := γ 1 1
  have hc0_pos : 0 < c0 := Int.natAbs_pos.mpr hc.ne'
  have hc_eq : (γ 1 0 : ℤ) = (c0 : ℤ) := (Int.natAbs_of_nonneg hc.le).symm
  have hc0C : (c0 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_pos.ne'
  have hdet : a * d - b * (c0 : ℤ) = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two] at this; dsimp [a, b, d]; rw [← hc_eq]; exact this
  have had : a * d ≡ 1 [ZMOD (c0 : ℤ)] := Int.modEq_iff_dvd.mpr ⟨-b, by linarith⟩
  have hcop : IsCoprime (c0 : ℤ) d := ⟨-b, a, by linear_combination hdet⟩
  let z : ℂ := -I * UpperHalfPlane.denom γ τ
  have hz_eq : z = -I * ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    change -I * ((((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ)) = _
    simp [hc_eq, d]
  have hz_re : 0 < z.re := by rw [hz_eq]; simp [mul_pos (Nat.cast_pos.mpr hc0_pos) τ.im_pos]
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz_re
  have hτ_eq : -I * (τ : ℂ) = z / (c0 : ℂ) + I * (d : ℂ) / (c0 : ℂ) := by
    rw [hz_eq]; field_simp [hc0C]; ring
  have hden_ne : (c0 : ℂ) * (τ : ℂ) + (d : ℂ) ≠ 0 := fun h ↦ hz0 (by rw [hz_eq, h, mul_zero])
  have hz_inv : z⁻¹ = I / ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
    rw [hz_eq, mul_inv, inv_neg, inv_I, neg_neg, div_eq_mul_inv]
  have hγτ_eq : -I * ((γ • τ : ℍ) : ℂ) = z⁻¹ / (c0 : ℂ) + I * ((-a : ℤ) : ℂ) / (c0 : ℂ) := by
    have hact : ((γ • τ : ℍ) : ℂ) =
        ((a : ℂ) * (τ : ℂ) + (b : ℂ)) / ((c0 : ℂ) * (τ : ℂ) + (d : ℂ)) := by
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]; simp [a, b, d, hc_eq]
    rw [hact, hz_inv]; push_cast
    rw [← add_div, eq_div_iff hc0C, ← mul_div_assoc, div_mul_eq_mul_div, div_eq_iff hden_ne,
      add_mul, div_mul_cancel₀ _ hden_ne]
    linear_combination I * (by exact_mod_cast hdet : (a : ℂ) * d - b * c0 = 1)
  -- Step 2: Split the logarithmic sums `L τ` and `L (γ • τ)` mod `c₀` and pair via Iseki's eq.
  let L : ℍ → ℂ := fun σ ↦ ∑' n : ℕ, log (1 - exp (2 * Real.pi * I * ((n : ℂ) + 1) * (σ : ℂ)))
  have hL_rew : ∀ σ : ℍ, L σ =
      ∑' n : ℕ, log (1 - exp (-2 * Real.pi * ((n : ℂ) + 1) * (-I * (σ : ℂ)))) :=
    fun σ ↦ tsum_congr fun n ↦ by congr 3; ring
  have h2L1 := twice_tsum_log_one_sub_exp_mod_eq hc0_pos (d := d) hz_re
  have h2L2 := twice_tsum_log_one_sub_exp_mod_eq hc0_pos (d := -a) (re_inv_pos_of_re_pos hz_re)
  rw [← hτ_eq, ← hL_rew τ] at h2L1; rw [← hγτ_eq, ← hL_rew (γ • τ)] at h2L2
  obtain ⟨φ, hφ_bij, hφ_eq1, hφ_eq2⟩ := residue_perm_mod_sub_one hc0_pos had
  let αr : ℕ → ℝ := fun r ↦ ((r : ℝ) + 1) / (c0 : ℝ)
  let βr : ℕ → ℝ := fun r ↦ Int.fract (-(d : ℝ) * ((r : ℝ) + 1) / (c0 : ℝ))
  have hsum_lam : (∑ r ∈ range (c0 - 1), isekiLambdaThree (αr r) (βr r) z) -
      (∑ j ∈ range (c0 - 1), isekiLambdaThree (αr j)
        (Int.fract (-((-a : ℤ) : ℝ) * ((j : ℝ) + 1) / (c0 : ℝ))) z⁻¹) =
      ∑ r ∈ range (c0 - 1), isekiG0Three (αr r) (βr r) z := by
    conv_lhs => arg 2; rw [← Finset.sum_bij (fun r _ ↦ φ r) hφ_bij.1 hφ_bij.2.1
      (fun b hb ↦ by obtain ⟨a, ha, rfl⟩ := hφ_bij.2.2 hb; exact ⟨a, ha, rfl⟩) (fun _ _ ↦ rfl)]
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hr_lt := mem_range.mp hr; obtain ⟨hβ_pos, hβ_lt⟩ := fract_neg_int_mul_div_mem_Ioo hcop hr
    dsimp [αr, βr]; rw [hφ_eq2 r hr, hφ_eq1 r hr]
    have hswap := isekiLambdaThree_one_sub (1 - βr r) (αr r) z⁻¹; rw [sub_sub_cancel] at hswap
    rw [hswap, iseki_functional_equation (by positivity)
      (by rw [div_lt_one (Nat.cast_pos.mpr hc0_pos)]; exact_mod_cast (by omega : r + 1 < c0))
      hβ_pos hβ_lt hz_re, add_sub_cancel_left]
  -- Step 3: Evaluate `2 * L (γ • τ) - 2 * L τ` and combine with the `(π i / 12)(γ • τ - τ)` term.
  have h2L_diff : 2 * L (γ • τ) - 2 * L τ = log z - (Real.pi : ℂ) / (6 * (c0 : ℂ)) * (z - z⁻¹) +
      2 * (Real.pi : ℂ) * I * (TauCeti.dedekindSum (-d) (c0 : ℤ) : ℂ) := by
    rw [h2L2, h2L1]; have hbd := tsum_log_one_sub_exp_inv_eq hz_re; simp_rw [div_eq_mul_inv] at hbd
    have hsum_g0 := sum_range_sub_one_g0Three hc0_pos had z
    linear_combination 2 * hbd + hsum_lam + hsum_g0
  have h2q_diff : 2 * (Real.pi * I * ((γ • τ : ℍ) : ℂ) / 12 - Real.pi * I * (τ : ℂ) / 12) =
      (Real.pi : ℂ) / (6 * (c0 : ℂ)) * (z - z⁻¹) +
        Real.pi * I * ((a + d : ℤ) : ℂ) / (6 * (c0 : ℂ)) := by
    have h1 : ((γ • τ : ℍ) : ℂ) = I * (z⁻¹ / (c0 : ℂ) + I * ((-a : ℤ) : ℂ) / (c0 : ℂ)) := by
      linear_combination I * hγτ_eq + ((γ • τ : ℍ) : ℂ) * Complex.I_sq
    have h2 : (τ : ℂ) = I * (z / (c0 : ℂ) + I * (d : ℂ) / (c0 : ℂ)) := by
      linear_combination I * hτ_eq + (τ : ℂ) * Complex.I_sq
    rw [show 2 * (Real.pi * I * ((γ • τ : ℍ) : ℂ) / 12 - Real.pi * I * (τ : ℂ) / 12) =
      Real.pi * I * (((γ • τ : ℍ) : ℂ) - (τ : ℂ)) / 6 by ring, h1, h2]
    push_cast; field_simp [hc0C]
    calc
      I ^ 2 * (1 + -(I * z * ↑a) - z * (z + I * ↑d))
        = (-1) * (1 - I * z * ↑a - z ^ 2 - I * z * ↑d) := by rw [Complex.I_sq]; ring
      _ = z ^ 2 - 1 + I * z * (↑a + ↑d) := by ring
  have hexp_eq := congrArg Complex.exp (show
      (Real.pi * I * ((γ • τ : ℍ) : ℂ) / 12 + L (γ • τ)) - (Real.pi * I * (τ : ℂ) / 12 + L τ) =
      (1 / 2 : ℂ) * log z + Real.pi * I *
        (((a + d : ℤ) : ℚ) / (12 * ((c0 : ℤ) : ℚ)) + TauCeti.dedekindSum (-d) (c0 : ℤ)) by
    push_cast at h2q_diff ⊢; linear_combination (1 / 2 : ℂ) * (h2L_diff + h2q_diff))
  rw [Complex.exp_sub, ← eta_eq_exp_tsum_log (γ • τ), ← eta_eq_exp_tsum_log τ,
    mul_comm (1 / 2 : ℂ) (log z), Complex.exp_add, ← Complex.cpow_def_of_ne_zero hz0,
    (show (c0 : ℤ) = γ 1 0 from hc_eq.symm), ← dedekindEtaMultiplier_of_pos hc] at hexp_eq
  rw [← div_mul_cancel₀ (η ((γ • τ : ℍ) : ℂ)) (eta_ne_zero τ.coe_im_pos), hexp_eq]; ring

private lemma eta_SL_smul_of_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (τ : ℍ) : η ((γ • τ : ℍ) : ℂ) =
      dedekindEtaMultiplier γ * (-I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * η τ := by
  have hdet : γ 0 0 * γ 1 1 = 1 := by
    have := γ.det_coe; rw [Matrix.det_fin_two, hc] at this; linarith
  have hden : UpperHalfPlane.denom γ τ = ((γ 1 1 : ℤ) : ℂ) := by
    change (((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = ((γ 1 1 : ℤ) : ℂ)
    rw [hc]; simp
  have hcases := Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet
  have hγτ : ((γ • τ : ℍ) : ℂ) = (τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, hc]
    rcases hcases with ⟨ha, hd⟩ | ⟨ha, hd⟩ <;> simp [ha, hd, div_neg, add_comm]
  have hcpow : (-I * ((γ 1 1 : ℤ) : ℂ)) ^ (1 / 2 : ℂ) =
      exp (-Real.pi * I * ((γ 1 1 : ℤ) : ℂ) / 4) := by
    rcases hcases with ⟨_, hd⟩ | ⟨_, hd⟩ <;> simp only [hd, Int.cast_neg, Int.cast_one, mul_one,
      mul_neg_one, neg_neg]
    · rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero), Complex.log, norm_neg,
        Complex.norm_I, Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_neg_I]
      congr 1; push_cast; ring
    · rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log, Complex.norm_I,
        Real.log_one, Complex.ofReal_zero, zero_add, Complex.arg_I]; congr 1; push_cast; ring
  have hts : (∑' n : ℕ, log (1 - exp (2 * Real.pi * I * ((n : ℂ) + 1) *
      ((τ : ℂ) + ((γ 0 1 * γ 1 1 : ℤ) : ℂ))))) =
      ∑' n : ℕ, log (1 - exp (2 * Real.pi * I * ((n : ℂ) + 1) * (τ : ℂ))) :=
    tsum_congr fun n ↦ by
      congr 2; rw [(show 2 * (Real.pi : ℂ) * I * ((n : ℂ) + 1) * ((τ : ℂ) + ((γ 0 1 *
        γ 1 1 : ℤ) : ℂ)) = 2 * Real.pi * I * ((n : ℂ) + 1) * (τ : ℂ) +
          (((n + 1 : ℕ) : ℤ) * (γ 0 1 * γ 1 1) : ℤ) * (2 * Real.pi * I) by push_cast; ring),
        exp_add_int_two_pi_I]
  rw [eta_eq_exp_tsum_log (γ • τ), eta_eq_exp_tsum_log τ, hγτ,
    dedekindEtaMultiplier_of_zero hc, hden, hcpow, ← Complex.exp_add, ← Complex.exp_add, hts]
  congr 1; push_cast; ring

/-- Dedekind's $\eta$-multiplier transformation law for $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with
$c = \gamma_{1,0} \ge 0$:
$\eta(\gamma \cdot \tau) = \epsilon(\gamma)\,(-i(c\tau + d))^{1/2}\,\eta(\tau)$. -/
theorem eta_SL_smul_of_nonneg {γ : SL(2, ℤ)} (hc : 0 ≤ γ 1 0) (τ : ℍ) : η ((γ • τ : ℍ) : ℂ) =
      dedekindEtaMultiplier γ * (-I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * η τ :=
  (eq_or_lt_of_le hc).elim (fun h ↦ eta_SL_smul_of_zero h.symm τ) (fun h ↦ eta_SL_smul_of_pos h τ)

/-- Full Dedekind $\eta$-multiplier transformation law for every
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$ and $\tau \in \mathbb{H}$, accounting for the principal
square-root branch cut when $c = \gamma_{1,0} < 0$ and $\mathrm{Re}(c\tau + d) > 0$. -/
theorem eta_SL_smul_dedekind (γ : SL(2, ℤ)) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) = dedekindEtaMultiplier γ *
        (if 0 ≤ γ 1 0 ∨ (UpperHalfPlane.denom γ τ).re ≤ 0 then 1 else -1) *
        (-I * UpperHalfPlane.denom γ τ) ^ (1 / 2 : ℂ) * η τ := by
  by_cases hc : 0 ≤ γ 1 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hc) h, mul_one, eta_SL_smul_of_nonneg hc τ]
  · -- Step 1: For `c < 0`, pass to `-γ` via `(-γ) • τ = γ • τ` and `w = I * denom γ τ`.
    push Not at hc; have hc_neg : 0 < (-γ) 1 0 := by simp [hc]
    have hsmul : ((-γ) • τ : ℍ) = γ • τ := UpperHalfPlane.ext (by simp)
    let w : ℂ := I * UpperHalfPlane.denom γ τ
    have hw_neg : -I * UpperHalfPlane.denom γ τ = -w := by dsimp [w]; ring
    have hw_re : 0 < w.re := by
      change 0 < (I * ((((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ))).re
      simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_sub,
        Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
        add_zero, UpperHalfPlane.coe_im, neg_pos]
      exact mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hc) τ.im_pos
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hw_im : w.im = (UpperHalfPlane.denom γ τ).re := by dsimp [w]; simp
    have hmain : η ((γ • τ : ℍ) : ℂ) = dedekindEtaMultiplier (-γ) * w ^ (1 / 2 : ℂ) * η τ := by
      have h0 := eta_SL_smul_of_pos hc_neg τ
      rw [hsmul] at h0
      convert h0 using 4
      change I * ((((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ)) =
        -I * (((((-γ) 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + ((((-γ) 1 1 : ℤ) : ℝ) : ℂ))
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,
        Complex.ofReal_neg]; ring
    -- Step 2: Track the principal square-root branch cut `(-w)^(1/2) = ±i * w^(1/2)` by `Re(cτ+d)`.
    have hcpow_of_arg : ∀ s : ℝ, (-w).arg = w.arg + s * Real.pi →
        (-w) ^ (1 / 2 : ℂ) = exp (s * Real.pi * I / 2) * w ^ (1 / 2 : ℂ) := fun s hs ↦ by
      rw [Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr hw0), Complex.cpow_def_of_ne_zero hw0,
        Complex.log, Complex.log, norm_neg, hs, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hw_neg, dedekindEtaMultiplier_of_neg hc]; by_cases hre : (UpperHalfPlane.denom γ τ).re ≤ 0
    · have harg : (-w).arg = w.arg + 1 * Real.pi := by
        rcases lt_or_eq_of_le (hw_im.trans_le hre) with hlt | heq0
        · simpa using Complex.arg_neg_eq_arg_add_pi_of_im_neg hlt
        · rw [show (-w : ℂ) = ((-w.re : ℝ) : ℂ) from Complex.ext (by simp) (by simp [heq0]),
            Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hw_re)]
          rw [show w = (w.re : ℂ) from Complex.ext rfl (by simp [heq0]),
            Complex.arg_ofReal_of_nonneg hw_re.le]; ring
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr hre) h, mul_one, hcpow_of_arg 1 harg,
        show ((1 : ℝ) : ℂ) * Real.pi * I / 2 = (Real.pi : ℂ) / 2 * I by push_cast; ring,
        Complex.exp_pi_div_two_mul_I, hmain]
      linear_combination (dedekindEtaMultiplier (-γ) * w ^ (1 / 2 : ℂ) * η τ) * Complex.I_sq
    · push Not at hre
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨not_le.mpr hc, not_le.mpr hre⟩),
        hcpow_of_arg (-1)
          (by linarith [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (hw_im ▸ hre)]),
        show ((-1 : ℝ) : ℂ) * Real.pi * I / 2 = -((Real.pi : ℂ) / 2 * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I, hmain]
      linear_combination (dedekindEtaMultiplier (-γ) * w ^ (1 / 2 : ℂ) * η τ) * Complex.I_sq

/-- Non-vacuity witness instantiating `ModularForm.eta_SL_smul_of_pos` at $\gamma = S$ and
$\tau = i \in \mathbb{H}$, with $\eta(i) \neq 0$. -/
theorem eta_SL_smul_S_I_nonvacuous :
    η ((ModularGroup.S • UpperHalfPlane.I : ℍ) : ℂ) = dedekindEtaMultiplier ModularGroup.S *
        (-I * UpperHalfPlane.denom ModularGroup.S UpperHalfPlane.I) ^ (1 / 2 : ℂ) *
        η UpperHalfPlane.I ∧ η UpperHalfPlane.I ≠ 0 :=
  ⟨eta_SL_smul_of_pos (by simp [ModularGroup.S]) UpperHalfPlane.I, eta_ne_zero
      UpperHalfPlane.I.coe_im_pos⟩

end DedekindEtaMultiplier

end ModularForm
