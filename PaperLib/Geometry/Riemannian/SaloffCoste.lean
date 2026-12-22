/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SaloffCoste.DistanceCutoff
public import PaperLib.Geometry.Riemannian.SaloffCoste.LocalPoincare
public import PaperLib.Geometry.Riemannian.SaloffCoste.WeakSobolev
public import PaperLib.Geometry.Riemannian.SaloffCoste.LocalSobolev

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Saloff-Coste Local Sobolev Inequality on Riemannian Geodesic Balls

Combines quantitative Bishop–Gromov volume doubling and local `(1, 1)`-Poincaré inequalities from
`PaperLib.Geometry.Riemannian.SaloffCoste.LocalPoincare` with the Vitali–Hedberg–Maz'ya
machinery from `PaperLib.Geometry.Riemannian.SaloffCoste.WeakSobolev` and
`PaperLib.Geometry.Riemannian.SaloffCoste.LocalSobolev` to prove Saloff-Coste's strong
`(1, ν / (ν - 1))` and `L²`-to-`L^{2ν / (ν - 2)}` local Sobolev inequalities on geodesic balls
of complete boundaryless smooth Riemannian `n`-manifolds (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`), where `ν = 4` if `n = 2` and `ν = n` if `n ≥ 3`.

Re-exports all four `PaperLib.Geometry.Riemannian.SaloffCoste.*` submodules (`DistanceCutoff`,
`LocalPoincare`, `WeakSobolev`, `LocalSobolev`).

## Main declarations

* `saloffCosteDim`: effective Sobolev dimension `ν(n) = if n = 2 then 4 else n`.
* `saloffCosteExpConst`: explicit dimension-only exponential constant `C_n = 27 * saloffCosteDim n`.
* `strongSobolevOneConst_le_exp_saloffCosteExpConst`,
  `saloffCosteConst_le_exp_saloffCosteExpConst`: exponential upper bounds on the abstract Sobolev
  constants in terms of `saloffCosteExpConst n * (1 + √κ · R)`.
* `strong_sobolev_one_ball`: Saloff-Coste strong `(1, ν / (ν - 1))` local Sobolev inequality on a
  geodesic ball `B(o, R)`.
* `saloffCoste_sobolev_ball`: Saloff-Coste local `L²` Sobolev inequality on a geodesic ball
  `B(o, R)`.
* `saloffCoste_sobolev_ball_three_le`, `saloffCoste_sobolev_ball_two`: explicit specializations for
  `n ≥ 3` (exponent `2n / (n - 2)`) and `n = 2` (exponent `4`).
* `saloffCoste_sobolev_ball_euclideanSpace_fin2_witness`,
  `saloffCoste_sobolev_ball_euclideanSpace_fin3_witness`: concrete `[Nontrivial]` non-vacuity
  witnesses on `EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 3)`.

## References

* Jie He, Youde Wang, Guodong Wei, *Gradient estimate for solutions of the equation $\Delta_p
  v+av^{q}=0$ on a complete Riemannian manifold*, arXiv:2304.08238 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace TauCeti.Manifold

/-! ### 1. Effective Sobolev dimension and dimensional exponential constant -/

section Constants

/-- Effective Saloff-Coste Sobolev dimension: `4` in dimension `n = 2` and `n` for `n ≠ 2`. -/
def saloffCosteDim (n : ℕ) : ℕ :=
  if n = 2 then 4 else n

theorem saloffCosteDim_def (n : ℕ) : saloffCosteDim n = if n = 2 then 4 else n := rfl

@[simp]
theorem saloffCosteDim_two : saloffCosteDim 2 = 4 := rfl

theorem saloffCosteDim_of_three_le {n : ℕ} (hn : 3 ≤ n) : saloffCosteDim n = n := by
  rw [saloffCosteDim_def]; split_ifs <;> omega

theorem three_le_saloffCosteDim {n : ℕ} (hn : 2 ≤ n) : 3 ≤ saloffCosteDim n := by
  rw [saloffCosteDim_def]; split_ifs <;> omega

theorem le_saloffCosteDim (n : ℕ) : n ≤ saloffCosteDim n := by
  rw [saloffCosteDim_def]; split_ifs <;> omega

/-- Explicit positive dimensional constant `C_n = 27 * saloffCosteDim n` controlling the
exponential prefactor `exp (C_n * (1 + √κ · R))` in Saloff-Coste's local Sobolev inequality. -/
def saloffCosteExpConst (n : ℕ) : ℝ :=
  27 * (saloffCosteDim n : ℝ)

theorem saloffCosteExpConst_def (n : ℕ) :
    saloffCosteExpConst n = 27 * (saloffCosteDim n : ℝ) := rfl

theorem saloffCosteExpConst_pos {n : ℕ} (hn : 2 ≤ n) : 0 < saloffCosteExpConst n := by
  rw [saloffCosteExpConst_def]
  have h3 : (3 : ℝ) ≤ (saloffCosteDim n : ℝ) := by exact_mod_cast three_le_saloffCosteDim hn
  linarith

private theorem two_pow_le_exp_nat (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ zero_le_two h2e k
    _ = Real.exp (k : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]

private theorem one_le_doubling_const {n : ℕ} (hn : 2 ≤ n) (κ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    1 ≤ (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R)) :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (Real.one_le_exp (mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (by exact_mod_cast (show 1 ≤ n by omega))) (Real.sqrt_nonneg κ)) (by linarith)))

private theorem strongSobolevOneConst_le_pow_exp {n : ℕ} (hn : 2 ≤ n) {κ R : ℝ}
    (hR : 0 ≤ R) :
    let d : ℕ := saloffCosteDim n
    let ν : ℝ := (d : ℝ)
    let E : ℝ := Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
    let C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_P : ℝ := (2 : ℝ) ^ (n + 1) * E
    strongSobolevOneConst ν C_D C_rel C_P ≤ (2 : ℝ) ^ (9 * d + 11) * E ^ 13 := by
  intro d ν E C_D C_rel C_P
  have hnd : n ≤ d := le_saloffCosteDim n
  have harg_nn : 0 ≤ ((n : ℝ) - 1) * Real.sqrt κ * R := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 :=
      sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
    exact mul_nonneg (mul_nonneg hn1 (Real.sqrt_nonneg κ)) hR
  have hE1 : 1 ≤ E := Real.one_le_exp harg_nn
  have hE_sq : Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R)) = E ^ 2 := by
    dsimp only [E]
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have h2ν : (2 : ℝ) ^ ν = (2 : ℝ) ^ d := Real.rpow_natCast 2 d
  have h2d_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ one_le_two
  have hCD_ge1 : 1 ≤ C_D := one_le_doubling_const hn κ hR
  have hCP_ge1 : 1 ≤ C_P :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hE1
  have hCD_le : C_D ≤ (2 : ℝ) ^ d * E ^ 2 := by
    dsimp only [C_D]; rw [hE_sq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hnd) (sq_nonneg E)
  have hCrel_eq : C_rel = (2 : ℝ) ^ d * E ^ 2 := by dsimp only [C_rel]; rw [h2ν, hE_sq]
  have hCP_le : C_P ≤ (2 : ℝ) ^ (d + 1) * E :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.add_le_add_right hnd 1))
      (zero_le_one.trans hE1)
  have h2d1 : (2 : ℝ) ^ d + 1 ≤ 2 * (2 : ℝ) ^ d := by linarith
  have hCD1 : C_D + 1 ≤ 2 * C_D := by linarith
  have hCP1 : C_P + 1 ≤ 2 * C_P := by linarith
  have hweak : weakSobolevConst ν C_D C_rel C_P ≤ (2 : ℝ) ^ (9 * d + 5) * E ^ 13 := by
    rw [weakSobolevConst_def]
    calc 2 * ((2 : ℝ) ^ ν + 1) * (C_D + 1) * C_D ^ 4 * C_rel * (2 : ℝ) ^ ν * (C_P + 1)
        ≤ 2 * (2 * (2 : ℝ) ^ d) * (2 * C_D) * C_D ^ 4 * C_rel * (2 : ℝ) ^ d * (2 * C_P) := by
          rw [h2ν]; gcongr
      _ = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ d) ^ 2 * C_D ^ 5 * C_rel * C_P := by ring
      _ ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ d) ^ 2 * ((2 : ℝ) ^ d * E ^ 2) ^ 5 *
            ((2 : ℝ) ^ d * E ^ 2) * ((2 : ℝ) ^ (d + 1) * E) := by
          rw [hCrel_eq]; gcongr
      _ = (2 : ℝ) ^ (9 * d + 5) * E ^ 13 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
          have h2 : (2 : ℝ) ^ 4 * (2 : ℝ) ^ (d * 2) * (2 : ℝ) ^ (d * 5) * (2 : ℝ) ^ d *
              (2 : ℝ) ^ (d + 1) = (2 : ℝ) ^ (9 * d + 5) := by
            simp only [← pow_add]; congr 1; omega
          have hE : (E ^ (2 * 5)) * E ^ 2 * E = E ^ 13 := by ring
          calc (2 : ℝ) ^ 4 * (2 : ℝ) ^ (d * 2) * ((2 : ℝ) ^ (d * 5) * E ^ (2 * 5)) *
                ((2 : ℝ) ^ d * E ^ 2) * ((2 : ℝ) ^ (d + 1) * E)
              = ((2 : ℝ) ^ 4 * (2 : ℝ) ^ (d * 2) * (2 : ℝ) ^ (d * 5) * (2 : ℝ) ^ d *
                  (2 : ℝ) ^ (d + 1)) * (E ^ (2 * 5) * E ^ 2 * E) := by ring
            _ = (2 : ℝ) ^ (9 * d + 5) * E ^ 13 := by rw [h2, hE]
  rw [strongSobolevOneConst_def]
  calc 64 * weakSobolevConst ν C_D C_rel C_P
      ≤ (2 : ℝ) ^ 6 * ((2 : ℝ) ^ (9 * d + 5) * E ^ 13) := by
        rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num]
        exact mul_le_mul_of_nonneg_left hweak (by norm_num)
    _ = (2 : ℝ) ^ (9 * d + 11) * E ^ 13 := by rw [← mul_assoc, ← pow_add]; congr 2; omega

/-- Upper bound on the strong `(1, ν / (ν - 1))` Sobolev constant in terms of
`exp (saloffCosteExpConst n * (1 + √κ · R))`. -/
theorem strongSobolevOneConst_le_exp_saloffCosteExpConst {n : ℕ} (hn : 2 ≤ n) {κ R : ℝ}
    (hR : 0 ≤ R) :
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_P : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
    strongSobolevOneConst ν C_D C_rel C_P ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) := by
  intro ν C_D C_rel C_P
  set d : ℕ := saloffCosteDim n
  set E : ℝ := Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast three_le_saloffCosteDim hn
  have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_saloffCosteDim n
  have hs_nn : 0 ≤ Real.sqrt κ * R := mul_nonneg (Real.sqrt_nonneg κ) hR
  calc strongSobolevOneConst ν C_D C_rel C_P
      ≤ (2 : ℝ) ^ (9 * d + 11) * E ^ 13 := strongSobolevOneConst_le_pow_exp (κ := κ) hn hR
    _ ≤ Real.exp ((9 * d + 11 : ℕ) : ℝ) *
          Real.exp (13 * (((n : ℝ) - 1) * Real.sqrt κ * R)) := by
        rw [show E ^ 13 = Real.exp (13 * (((n : ℝ) - 1) * Real.sqrt κ * R)) by
          dsimp only [E]; rw [← Real.exp_natCast_mul]; push_cast; rfl]
        exact mul_le_mul_of_nonneg_right (two_pow_le_exp_nat (9 * d + 11)) (Real.exp_pos _).le
    _ = Real.exp (((9 * d + 11 : ℕ) : ℝ) + 13 * (((n : ℝ) - 1) * Real.sqrt κ * R)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [saloffCosteExpConst_def]
        push_cast
        nlinarith

/-- Upper bound on the `L²` Saloff-Coste Sobolev constant in terms of
`exp (saloffCosteExpConst n * (1 + √κ · R))`. -/
theorem saloffCosteConst_le_exp_saloffCosteExpConst {n : ℕ} (hn : 2 ≤ n) {κ R : ℝ}
    (hR : 0 ≤ R) :
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    let C_P : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
    saloffCosteConst ν C_D C_rel C_P ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) := by
  intro ν C_D C_rel C_P
  set d : ℕ := saloffCosteDim n
  set E : ℝ := Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
  have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast three_le_saloffCosteDim hn
  have hnd : (n : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_saloffCosteDim n
  have hs_nn : 0 ≤ Real.sqrt κ * R := mul_nonneg (Real.sqrt_nonneg κ) hR
  have hγ_le : 2 * (ν - 1) / (ν - 2) ≤ 4 := by
    rw [div_le_iff₀ (by linarith : 0 < ν - 2)]; linarith
  have hγ_nn : 0 ≤ 2 * (ν - 1) / (ν - 2) := div_nonneg (by linarith) (by linarith)
  have hC1_nn : 0 ≤ strongSobolevOneConst ν C_D C_rel C_P :=
    (strongSobolevOneConst_pos (one_le_doubling_const hn κ hR)
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two ν) (Real.exp_pos _))
      (mul_pos (pow_pos zero_lt_two _) (Real.exp_pos _))).le
  have hC1_le := strongSobolevOneConst_le_pow_exp (κ := κ) hn hR
  rw [saloffCosteConst_def]
  calc 2 * (2 * (ν - 1) / (ν - 2)) ^ 2 * (strongSobolevOneConst ν C_D C_rel C_P) ^ 2
      ≤ 2 * (4 : ℝ) ^ 2 * ((2 : ℝ) ^ (9 * d + 11) * E ^ 13) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ (18 * d + 27) * E ^ 26 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, show 2 * (4 : ℝ) ^ 2 = (2 : ℝ) ^ 5 by norm_num,
          ← mul_assoc, ← pow_add]
        congr 2; omega
    _ ≤ Real.exp ((18 * d + 27 : ℕ) : ℝ) *
          Real.exp (26 * (((n : ℝ) - 1) * Real.sqrt κ * R)) := by
        rw [show E ^ 26 = Real.exp (26 * (((n : ℝ) - 1) * Real.sqrt κ * R)) by
          dsimp only [E]; rw [← Real.exp_natCast_mul]; push_cast; rfl]
        exact mul_le_mul_of_nonneg_right (two_pow_le_exp_nat (18 * d + 27)) (Real.exp_pos _).le
    _ = Real.exp (((18 * d + 27 : ℕ) : ℝ) + 26 * (((n : ℝ) - 1) * Real.sqrt κ * R)) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [saloffCosteExpConst_def]
        push_cast
        nlinarith

end Constants

/-! ### 2. Saloff-Coste local Sobolev inequalities on Riemannian geodesic balls -/

section RiemannianSaloffCoste

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private theorem riemannianVolume_doubling_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {R : ℝ} (y : M) {r : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    let n := Module.finrank ℝ E
    let C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    TauCeti.riemannianVolume I M (Metric.ball y (2 * r)) ≤
      ENNReal.ofReal C_D * TauCeti.riemannianVolume I M (Metric.ball y r) := by
  intro n C_D
  have h :=
    riemannianVolume_ball_doubling_neg_ennreal hdim hκ hRic y hr (by linarith : r ≤ 2 * r)
  refine h.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  rw [mul_div_cancel_right₀ (2 : ℝ) hr.ne']
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg zero_le_two _)
  have hn1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * Real.sqrt κ :=
    mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))) (Real.sqrt_nonneg κ)
  nlinarith

private theorem riemannianVolume_rel_decay_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {o x : M} {R r : ℝ} (hx : x ∈ Metric.ball o R) (hr : 0 < r) (hrR : r ≤ R) :
    let n := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
    TauCeti.riemannianVolume I M (Metric.ball o R) ≤
      ENNReal.ofReal (C_rel * (R / r) ^ ν) * TauCeti.riemannianVolume I M (Metric.ball x r) := by
  intro n ν C_rel
  have hsub : Metric.ball o R ⊆ Metric.ball x (2 * R) := fun y hy ↦ by
    rw [mem_ball] at hy ⊢
    linarith [dist_triangle y o x, mem_ball'.mp hx]
  have h1 := (measure_mono hsub).trans
    (riemannianVolume_ball_doubling_neg_ennreal hdim hκ hRic x hr (by linarith : r ≤ 2 * R))
  refine h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have h1Rr : 1 ≤ R / r := (one_le_div hr).mpr hrR
  have hpow2 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ ν := by
    dsimp only [ν]; rw [Real.rpow_natCast]
    exact pow_le_pow_right₀ one_le_two (le_saloffCosteDim n)
  have hpowR : (R / r) ^ n ≤ (R / r) ^ ν := by
    dsimp only [ν]; rw [Real.rpow_natCast]
    exact pow_le_pow_right₀ h1Rr (le_saloffCosteDim n)
  calc (2 * R / r) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
      = ((2 : ℝ) ^ n * (R / r) ^ n) *
          Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R)) := by rw [mul_div_assoc, mul_pow]
    _ ≤ ((2 : ℝ) ^ ν * (R / r) ^ ν) *
          Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R)) := by gcongr
    _ = C_rel * (R / r) ^ ν := by dsimp only [C_rel]; ring

private theorem lintegral_poincare_comp_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    {R : ℝ} {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (y : M) {r : ℝ} (hr : 0 < r)
    (hrR : r ≤ R / 2) :
    let n := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let C_P : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
    ∫⁻ z in Metric.ball y r, ENNReal.ofReal |φ (f z) -
        (μ.real (Metric.ball y r))⁻¹ * ∫ w in Metric.ball y r, φ (f w) ∂μ| ∂μ ≤
      ENNReal.ofReal (C_P * r) *
        ∫⁻ z in Metric.ball y (2 * r),
          ENNReal.ofReal (|deriv φ (f z)| * ‖mgradient I f z‖) ∂μ := by
  intro n μ C_P
  have hcomp : ContMDiff I 𝓘(ℝ) 1 (φ ∘ f) := hφ.contMDiff.comp hf
  have hP := lintegral_abs_sub_avg_ball_le hdim hκ hRic hcomp y hr
  have hgrad_eq : ∀ z : M,
      ‖mgradient I (φ ∘ f) z‖ = |deriv φ (f z)| * ‖mgradient I f z‖ := fun z ↦ by
    rw [mgradient_comp_deriv (hφ.differentiable one_ne_zero (f z))
      (hf.mdifferentiable one_ne_zero z), norm_smul, Real.norm_eq_abs]
  simp only [Function.comp_apply, hgrad_eq] at hP
  refine hP.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  have h2r : 2 * ((n : ℝ) - 1) * Real.sqrt κ * r ≤ ((n : ℝ) - 1) * Real.sqrt κ * R := by
    have hn1 : (0 : ℝ) ≤ ((n : ℝ) - 1) * Real.sqrt κ :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))) (Real.sqrt_nonneg κ)
    nlinarith
  calc (2 : ℝ) ^ (n + 1) * r * Real.exp (2 * ((n : ℝ) - 1) * Real.sqrt κ * r)
      ≤ (2 : ℝ) ^ (n + 1) * r * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2r) (by positivity)
    _ = C_P * r := by dsimp only [C_P]; ring

/-- **Saloff-Coste strong `(1, ν / (ν - 1))` local Sobolev inequality on geodesic balls.**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`), with `ν = saloffCosteDim n` (`ν = 4` if `n = 2`, `ν = n` if `n ≥ 3`), for every
geodesic ball `B(o, R)` (`R > 0`) of volume `V = Vol(B(o, R))` and every `C¹` function `f` with
`tsupport f ⊆ B(o, R)`:
`(∫_{B(o, R)} |f|^(ν / (ν - 1)))^((ν - 1) / ν) ≤
  exp(saloffCosteExpConst n * (1 + √κ · R)) * V^(-(1 / ν)) *
    (R * ∫_{B(o, R)} ‖∇f‖ + ∫_{B(o, R)} |f|)`. -/
theorem strong_sobolev_one_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    let n := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ (ν / (ν - 1)) ∂μ) ^ ((ν - 1) / ν) ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(1 / ν)) *
        (R * ∫ x in Metric.ball o R, ‖mgradient I f x‖ ∂μ +
          ∫ x in Metric.ball o R, |f x| ∂μ) := by
  intro n ν μ V
  have : ProperSpace M := properSpace_of_completeSpace I
  set C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
  set C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
  set C_P : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
  have hν : 2 < ν := by
    have h3 : 3 ≤ saloffCosteDim n := three_le_saloffCosteDim hdim
    dsimp only [ν]; exact_mod_cast (show 2 < saloffCosteDim n by omega)
  have hu_bdd : ∃ M₀ : ℝ, ∀ x ∈ Metric.ball o R, |f x| ≤ M₀ := by
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall o R).exists_isMaxOn
      ⟨o, mem_closedBall_self hR.le⟩ hf.continuous.abs.continuousOn
    exact ⟨|f x₀|, fun x hx ↦ hx₀ (ball_subset_closedBall hx)⟩
  have hsob := strong_sobolev_one_of_poincare (X := M) (μ := μ) (o := o) (R := R) (ν := ν)
    (C_D := C_D) (C_rel := C_rel) (C_P := C_P) hR hν (one_le_doubling_const hdim κ hR.le)
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two ν) (Real.exp_pos _))
    (mul_pos (pow_pos zero_lt_two _) (Real.exp_pos _))
    (Metric.measure_ball_pos μ o hR) measure_ball_lt_top
    (fun y _ r hr _ ↦ ⟨Metric.measure_ball_pos μ y hr, measure_ball_lt_top⟩)
    (fun y _ r hr hrR ↦ riemannianVolume_doubling_ball hdim hκ hRic y hr hrR)
    (fun x hx r hr hrR ↦ riemannianVolume_rel_decay_ball hdim hκ hRic hx hr hrR)
    hf.continuous (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)) hu_bdd
    (fun _ ↦ norm_nonneg _)
    (fun x hx ↦ by rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), norm_zero])
    (((continuous_norm_mgradient hf).continuousOn.integrableOn_compact
      (isCompact_closedBall o R)).mono_set ball_subset_closedBall)
    (fun φ hφ _ y _ r hr hrR ↦ lintegral_poincare_comp_ball hdim hκ hRic hf φ hφ y hr hrR)
  have hconst := strongSobolevOneConst_le_exp_saloffCosteExpConst (κ := κ) hdim hR.le
  have hV_nn : 0 ≤ V ^ (-(1 / ν)) := Real.rpow_nonneg measureReal_nonneg _
  have hrhs_nn : 0 ≤ R * ∫ x in Metric.ball o R, ‖mgradient I f x‖ ∂μ +
      ∫ x in Metric.ball o R, |f x| ∂μ := add_nonneg
    (mul_nonneg hR.le
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ norm_nonneg _))
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ abs_nonneg _)
  exact hsob.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hV_nn) hrhs_nn)

/-- **Saloff-Coste local `L²` Sobolev inequality on geodesic balls.**
On a complete boundaryless smooth Riemannian `n`-manifold (`n ≥ 2`) with `Ric ≥ -(n - 1) κ g`
(`κ ≥ 0`), with `ν = saloffCosteDim n` (`ν = 4` if `n = 2`, `ν = n` if `n ≥ 3`), for every
geodesic ball `B(o, R)` (`R > 0`) of volume `V = Vol(B(o, R))` and every `C¹` function `f` with
`tsupport f ⊆ B(o, R)`:
`(∫_{B(o, R)} |f|^(2ν / (ν - 2)))^((ν - 2) / ν) ≤
  exp(saloffCosteExpConst n * (1 + √κ · R)) * V^(-(2 / ν)) * R² *
    (∫_{B(o, R)} ‖∇f‖² + R^(-2) * ∫_{B(o, R)} f²)`. -/
theorem saloffCoste_sobolev_ball (hdim : 2 ≤ Module.finrank ℝ E) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    let n := Module.finrank ℝ E
    let ν : ℝ := (saloffCosteDim n : ℝ)
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ (2 * ν / (ν - 2)) ∂μ) ^ ((ν - 2) / ν) ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(2 / ν)) * R ^ 2 *
        (∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ) := by
  intro n ν μ V
  have : ProperSpace M := properSpace_of_completeSpace I
  set C_D : ℝ := (2 : ℝ) ^ n * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
  set C_rel : ℝ := (2 : ℝ) ^ ν * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * (2 * R))
  set C_P : ℝ := (2 : ℝ) ^ (n + 1) * Real.exp (((n : ℝ) - 1) * Real.sqrt κ * R)
  have hν : 2 < ν := by
    have h3 : 3 ≤ saloffCosteDim n := three_le_saloffCosteDim hdim
    dsimp only [ν]; exact_mod_cast (show 2 < saloffCosteDim n by omega)
  have hu_bdd : ∃ M₀ : ℝ, ∀ x ∈ Metric.ball o R, |f x| ≤ M₀ := by
    obtain ⟨x₀, -, hx₀⟩ := (isCompact_closedBall o R).exists_isMaxOn
      ⟨o, mem_closedBall_self hR.le⟩ hf.continuous.abs.continuousOn
    exact ⟨|f x₀|, fun x hx ↦ hx₀ (ball_subset_closedBall hx)⟩
  have hsob := saloffCoste_sobolev_abstract (X := M) (μ := μ) (o := o) (R := R) (ν := ν)
    (C_D := C_D) (C_rel := C_rel) (C_P := C_P) hR hν (one_le_doubling_const hdim κ hR.le)
    (mul_pos (Real.rpow_pos_of_pos zero_lt_two ν) (Real.exp_pos _))
    (mul_pos (pow_pos zero_lt_two _) (Real.exp_pos _))
    (Metric.measure_ball_pos μ o hR) measure_ball_lt_top
    (fun y _ r hr _ ↦ ⟨Metric.measure_ball_pos μ y hr, measure_ball_lt_top⟩)
    (fun y _ r hr hrR ↦ riemannianVolume_doubling_ball hdim hκ hRic y hr hrR)
    (fun x hx r hr hrR ↦ riemannianVolume_rel_decay_ball hdim hκ hRic hx hr hrR)
    hf.continuous (fun x hx ↦ image_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h)) hu_bdd
    (fun _ ↦ norm_nonneg _)
    (fun x hx ↦ by rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hsupp h), norm_zero])
    (continuous_norm_mgradient hf).aestronglyMeasurable
    ((((continuous_norm_mgradient hf).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall o R)).mono_set ball_subset_closedBall)
    (fun φ hφ _ y _ r hr hrR ↦ lintegral_poincare_comp_ball hdim hκ hRic hf φ hφ y hr hrR)
  have hconst := saloffCosteConst_le_exp_saloffCosteExpConst (κ := κ) hdim hR.le
  have hV_nn : 0 ≤ V ^ (-(2 / ν)) := Real.rpow_nonneg measureReal_nonneg _
  have hrhs_nn : 0 ≤ ∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
      R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ := add_nonneg
    (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
    (mul_nonneg (Real.rpow_nonneg hR.le _)
      (setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _))
  exact hsob.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hV_nn) (sq_nonneg R)) hrhs_nn)

/-- **Saloff-Coste local `L²` Sobolev inequality in dimension `n ≥ 3`** with the sharp Sobolev
exponent `2n / (n - 2)` and volume weight `V^(-(2 / n))`. -/
theorem saloffCoste_sobolev_ball_three_le (hdim : 3 ≤ Module.finrank ℝ E) {κ : ℝ}
    (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    let n := Module.finrank ℝ E
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) ∂μ) ^
        (((n : ℝ) - 2) / (n : ℝ)) ≤
      Real.exp (saloffCosteExpConst n * (1 + Real.sqrt κ * R)) * V ^ (-(2 / (n : ℝ))) * R ^ 2 *
        (∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ) := by
  have h := saloffCoste_sobolev_ball (by omega : 2 ≤ Module.finrank ℝ E) hκ hRic o hR hf hsupp
  simpa only [saloffCosteDim_of_three_le hdim] using h

/-- **Saloff-Coste local `L²` Sobolev inequality in dimension `n = 2`** with effective Sobolev
dimension `ν = 4`, exponent `4`, and volume weight `V^(-(1 / 2))`. -/
theorem saloffCoste_sobolev_ball_two (hdim : Module.finrank ℝ E = 2) {κ : ℝ} (hκ : 0 ≤ κ)
    (hRic : ∀ (x : M) (w : TangentSpace I x),
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection I M).ricciTensor x w w)
    (o : M) {R : ℝ} (hR : 0 < R) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hsupp : tsupport f ⊆ Metric.ball o R) :
    let μ := TauCeti.riemannianVolume I M
    let V := μ.real (Metric.ball o R)
    (∫ x in Metric.ball o R, |f x| ^ 4 ∂μ) ^ ((1 : ℝ) / 2) ≤
      Real.exp (saloffCosteExpConst 2 * (1 + Real.sqrt κ * R)) * V ^ (-(1 / 2 : ℝ)) * R ^ 2 *
        (∫ x in Metric.ball o R, ‖mgradient I f x‖ ^ 2 ∂μ +
          R ^ (-2 : ℝ) * ∫ x in Metric.ball o R, f x ^ 2 ∂μ) := by
  have h := saloffCoste_sobolev_ball (by omega : 2 ≤ Module.finrank ℝ E) hκ hRic o hR hf hsupp
  have hpow4 : ∀ x : M, |f x| ^ ((2 : ℝ) * 4 / (4 - 2)) = |f x| ^ (4 : ℕ) := fun x ↦ by
    rw [show (2 : ℝ) * 4 / (4 - 2) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simpa only [hdim, saloffCosteDim_two, Nat.cast_ofNat, hpow4,
    show (4 - 2 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num,
    show (2 : ℝ) / 4 = (1 : ℝ) / 2 by norm_num] using h

end RiemannianSaloffCoste

/-! ### 3. Concrete `[Nontrivial]` non-vacuity witnesses on Euclidean spaces -/

section Witness

/-- Concrete `[Nontrivial]` non-vacuity witness for `saloffCoste_sobolev_ball_two` on
`EuclideanSpace ℝ (Fin 2)` with `κ = 0`, `o = 0`, `R = 1`, and a nontrivial smooth bump `f`
satisfying `f 0 = 1`. -/
theorem saloffCoste_sobolev_ball_euclideanSpace_fin2_witness :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2))
        (fun x : EuclideanSpace ℝ (Fin 2) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) (n := ∞)
    let μ :=
      TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    let V := μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 f ∧
      tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∧
      f 0 = 1 ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, |f x| ^ 4 ∂μ) ^
          ((1 : ℝ) / 2) ≤
        Real.exp (saloffCosteExpConst 2) * V ^ (-(1 / 2 : ℝ)) *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1,
              ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f x‖ ^ 2 ∂μ +
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f x ^ 2 ∂μ) := by
  intro _ μ V
  obtain ⟨f, hsmooth, -, -, hone, hsupp, -⟩ :=
    exists_smooth_radial_bump_ball (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
      (0 : EuclideanSpace ℝ (Fin 2)) (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
  have hf1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ) 1 f :=
    hsmooth.of_le (by simp)
  have hRic : ∀ (x : EuclideanSpace ℝ (Fin 2))
      (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) x),
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) - 1) * (0 : ℝ)) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          (EuclideanSpace ℝ (Fin 2))).ricciTensor x w w := fun x w ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hsob := saloffCoste_sobolev_ball_two (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)))
    (M := EuclideanSpace ℝ (Fin 2)) (by simp) le_rfl hRic 0 zero_lt_one hf1 hsupp
  simp only [Real.sqrt_zero, add_zero, mul_one, one_pow, Real.one_rpow, one_mul] at hsob
  exact ⟨f, hf1, hsupp, hone 0 (mem_closedBall_self (by norm_num)), hsob⟩

/-- Concrete `[Nontrivial]` non-vacuity witness for `saloffCoste_sobolev_ball_three_le` on
`EuclideanSpace ℝ (Fin 3)` with `κ = 0`, `o = 0`, `R = 1`, exponent `6`, and a nontrivial smooth
bump `f` satisfying `f 0 = 1`. -/
theorem saloffCoste_sobolev_ball_euclideanSpace_fin3_witness :
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)
    let μ :=
      TauCeti.riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
    let V := μ.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 1 f ∧
      tsupport f ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      f 0 = 1 ∧
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, |f x| ^ 6 ∂μ) ^
          ((1 : ℝ) / 3) ≤
        Real.exp (saloffCosteExpConst 3) * V ^ (-(2 / 3 : ℝ)) *
          (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1,
              ‖mgradient 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x‖ ^ 2 ∂μ +
            ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1, f x ^ 2 ∂μ) := by
  intro _ μ V
  obtain ⟨f, hsmooth, -, -, hone, hsupp, -⟩ :=
    exists_smooth_radial_bump_ball (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (0 : EuclideanSpace ℝ (Fin 3)) (r₁ := 1 / 2) (r₂ := 1) (by norm_num)
  have hf1 : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ) 1 f :=
    hsmooth.of_le (by simp)
  have hRic : ∀ (x : EuclideanSpace ℝ (Fin 3))
      (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x),
      -(((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) * (0 : ℝ)) * ‖w‖ ^ 2 ≤
        (leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).ricciTensor x w w := fun x w ↦ by
    rw [ricciTensor_leviCivitaConnection_model_space x]; simp
  have hsob := saloffCoste_sobolev_ball_three_le (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
    (M := EuclideanSpace ℝ (Fin 3)) (by simp) le_rfl hRic 0 zero_lt_one hf1 hsupp
  have hpow6 : ∀ x : EuclideanSpace ℝ (Fin 3),
      |f x| ^ ((2 : ℝ) * 3 / (3 - 2)) = |f x| ^ (6 : ℕ) := fun x ↦ by
    rw [show (2 : ℝ) * 3 / (3 - 2) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp only [finrank_euclideanSpace_fin, Nat.cast_ofNat, hpow6,
    show (3 - 2 : ℝ) / 3 = (1 : ℝ) / 3 by norm_num,
    Real.sqrt_zero, add_zero, mul_one, one_pow, Real.one_rpow, one_mul] at hsob
  exact ⟨f, hf1, hsupp, hone 0 (mem_closedBall_self (by norm_num)), hsob⟩

end Witness

end TauCeti.Manifold
