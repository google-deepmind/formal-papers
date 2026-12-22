/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnalyticBesov.ZeroCapacity
public import PaperLib.Analysis.Complex.HardySpace.Beurling
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz

/-!
# Finite-Blaschke Model Spaces and the Compressed Backward Shift

Develops boundary finite Blaschke inner multipliers on `UnitAddCircle`, the unilateral backward
shift `TauCeti.hardyBackwardShift` on `TauCeti.HardySpace`, finite-Blaschke model spaces
$K_B = (B H^2)^\perp$, generalized Szegő reproducing kernels for derivatives on the open unit
disc, the rational characterization and Jordan basis of $K_{B^n}$ for repeated distinct poles,
and the determinant and invertibility of the compressed backward shift $S^*|_{K_{B^n}}$.

## Main declarations

- `TauCeti.blaschkeBoundaryMultiplier`,
  `TauCeti.blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra`,
  `TauCeti.isInnerMultiplier_blaschkeBoundaryMultiplier`,
  `TauCeti.diskFunction_toeplitz_blaschkeBoundaryMultiplier`,
  `TauCeti.fourierCoeff_ofContinuous_eq_intervalIntegral`,
  `TauCeti.fourierCoeff_blaschkeBoundaryMultiplier_eq_intervalIntegral`: boundary $L^\infty$
  finite Blaschke inner multipliers and interval-integral Fourier coefficient formulas.
- `TauCeti.hardyBackwardShift`, `TauCeti.hardyBackwardShift_hardyBasis_zero`,
  `TauCeti.hardyBackwardShift_hardyBasis_succ`, `TauCeti.hardyBasis_repr_hardyBackwardShift`,
  `TauCeti.diskFunction_hardyBackwardShift`, `TauCeti.modelSpace`,
  `TauCeti.hardyBackwardShift_mem_modelSpace`, `TauCeti.modelBackwardShift`: backward shift and
  finite-Blaschke model space $K_B = (B H^2)^\perp$.
- `TauCeti.HardySpace.genSzegoKernel`, `TauCeti.HardySpace.hardyBasis_repr_genSzegoKernel`,
  `TauCeti.HardySpace.diskFunction_genSzegoKernel`, `TauCeti.HardySpace.inner_genSzegoKernel`,
  `TauCeti.hardyBackwardShift_genSzegoKernel_zero`,
  `TauCeti.hardyBackwardShift_genSzegoKernel_succ`: generalized Szegő kernels and Jordan chain
  relations under $S^*$.
- `TauCeti.repeatTuple`, `TauCeti.repeatTuple_mem_ball`, `TauCeti.finiteBlaschkeProd_repeatTuple`,
  `TauCeti.modelSpaceRepeatTupleBasis`, `TauCeti.finrank_modelSpace_repeatTuple`,
  `TauCeti.mem_modelSpace_repeatTuple_iff_exists_poly`,
  `TauCeti.det_modelBackwardShift_repeatTuple`,
  `TauCeti.norm_det_modelBackwardShift_repeatTuple`,
  `TauCeti.isUnit_modelBackwardShift_repeatTuple`, `TauCeti.modelBackwardShiftEquiv`:
  rational characterization, Jordan basis, dimension, determinant, and invertibility for
  $K_{B^n}$ with distinct poles.

## References

* Rana Badreddine, *Traveling waves & finite gap potentials for the Calogero-Sutherland
  Derivative nonlinear Schr\"odinger equation*, arXiv:2307.01592 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal Polynomial

namespace TauCeti

/-! ### Private Helpers -/

private abbrev μT : Measure UnitAddCircle := AddCircle.haarAddCircle (T := 1)

private abbrev L2T := Lp ℂ 2 μT

private abbrev toC (t : UnitAddCircle) : ℂ := (AddCircle.toCircle t : ℂ)

private lemma cont_toC : Continuous toC := continuous_subtypeVal.comp AddCircle.continuous_toCircle

private lemma toC_mem_sphere (t : UnitAddCircle) : toC t ∈ sphere (0 : ℂ) 1 :=
  mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)

private lemma toC_mem_closedBall (t : UnitAddCircle) : toC t ∈ closedBall (0 : ℂ) 1 :=
  sphere_subset_closedBall (toC_mem_sphere t)

private def radSeq (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)

private lemma radSeq_pos (n : ℕ) : 0 < radSeq n := by
  have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  dsimp only [radSeq]; linarith

private lemma radSeq_lt_one (n : ℕ) : radSeq n < 1 := sub_lt_self 1 (by positivity)

private lemma tendsto_radSeq : Tendsto radSeq atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).congr
      fun n ↦ by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  change Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-! ### Section 1: Boundary Finite Blaschke Inner Multipliers -/

section BlaschkeBoundaryMultiplier

private lemma memLp_blaschkeBoundary {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    MemLp (fun t : UnitAddCircle ↦ Complex.finiteBlaschkeProd σ (toC t)) ∞ μT :=
  memLp_top_of_bound
    ((Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ).continuousOn.comp_continuous
      cont_toC toC_mem_closedBall).aestronglyMeasurable 1
    (Eventually.of_forall fun t ↦ (Complex.norm_finiteBlaschkeProd_eq_one hσ (toC_mem_sphere t)).le)

/-- The boundary $L^\infty(\mathbb{T})$ inner multiplier associated to a finite Blaschke product
with zeros `σ : Fin q → ℂ` in `Metric.ball (0 : ℂ) 1`. -/
def blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_blaschkeBoundary σ hσ).toLp
    (fun t : UnitAddCircle ↦ Complex.finiteBlaschkeProd σ (AddCircle.toCircle t : ℂ))

/-- Almost-everywhere boundary formula for `TauCeti.blaschkeBoundaryMultiplier`. -/
theorem ae_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ t : UnitAddCircle ∂AddCircle.haarAddCircle,
      blaschkeBoundaryMultiplier σ hσ t =
        Complex.finiteBlaschkeProd σ (AddCircle.toCircle t : ℂ) :=
  (memLp_blaschkeBoundary σ hσ).coeFn_toLp

private lemma blaschkeBoundaryMultiplier_spec {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeBoundaryMultiplier σ hσ ∈ hardyMultiplierAlgebra ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        (toeplitz (blaschkeBoundaryMultiplier σ hσ) (hardyBasis 0)).diskFunction z =
          Complex.finiteBlaschkeProd σ z := by
  refine mem_hardyMultiplierAlgebra_and_diskFunction_eq_of_tendsto_ae (M := 1)
    (Complex.differentiableOn_finiteBlaschkeProd_ball hσ)
    (fun z hz ↦ Complex.norm_finiteBlaschkeProd_le_one hσ (ball_subset_closedBall hz))
    radSeq_pos radSeq_lt_one tendsto_radSeq ?_
  filter_upwards [ae_blaschkeBoundaryMultiplier σ hσ] with t ht
  rw [ht]
  exact ((Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ (toC t)
    (toC_mem_closedBall t)).continuousAt.tendsto).comp (by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp tendsto_radSeq).mul_const (toC t))

/-- Every boundary finite Blaschke multiplier lies in the analytic multiplier algebra
$H^\infty(\mathbb{T})$. -/
theorem blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    blaschkeBoundaryMultiplier σ hσ ∈ hardyMultiplierAlgebra :=
  (blaschkeBoundaryMultiplier_spec σ hσ).1

/-- Every boundary finite Blaschke multiplier is an inner multiplier on `UnitAddCircle`. -/
theorem isInnerMultiplier_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    IsInnerMultiplier (blaschkeBoundaryMultiplier σ hσ) :=
  isInnerMultiplier_iff.mpr
    ⟨blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ,
      (ae_blaschkeBoundaryMultiplier σ hσ).mono fun t ht ↦ by
        rw [ht]; exact Complex.norm_finiteBlaschkeProd_eq_one hσ (toC_mem_sphere t)⟩

/-- The disk function of `toeplitz (blaschkeBoundaryMultiplier σ hσ) f` multiplies `f.diskFunction`
by `Complex.finiteBlaschkeProd σ`. -/
theorem diskFunction_toeplitz_blaschkeBoundaryMultiplier {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (toeplitz (blaschkeBoundaryMultiplier σ hσ) f).diskFunction z =
      Complex.finiteBlaschkeProd σ z * f.diskFunction z := by
  rw [diskFunction_toeplitz_apply (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ) f hz,
    (blaschkeBoundaryMultiplier_spec σ hσ).2 z (mem_ball_zero_iff.mpr hz)]

/-- Fourier coefficient formula as a $[0, 2\pi]$ interval integral for any function evaluated on
the unit circle via `AddCircle.toCircle`. -/
theorem fourierCoeff_ofContinuous_eq_intervalIntegral (g : ℂ → ℂ) (k : ℤ) :
    AddCircle.fourierCoeff (fun t : UnitAddCircle ↦ g (AddCircle.toCircle t : ℂ)) k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          g (Complex.exp (Complex.I * θ)) * Complex.exp (-Complex.I * (k : ℂ) * θ) := by
  let F : ℂ → ℂ := fun z ↦ g z * z ^ (-k)
  have hfn : (fun t : UnitAddCircle ↦
      AddCircle.fourier (T := 1) (-k) t • g (AddCircle.toCircle t : ℂ)) =
      fun t : UnitAddCircle ↦ F ((1 : ℝ) * (AddCircle.toCircle t : ℂ) + 0) := by
    funext t
    dsimp only [F]
    rw [Complex.ofReal_one, one_mul, add_zero, smul_eq_mul, AddCircle.fourier_apply,
      AddCircle.toCircle_zsmul, Circle.coe_zpow, mul_comm]
  rw [AddCircle.fourierCoeff, hfn, AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) F 0 1,
    Real.circleAverage_def, Complex.real_smul]
  push_cast
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  dsimp only [F]
  rw [circleMap, zero_add, Complex.ofReal_one, one_mul, mul_comm (θ : ℂ) Complex.I,
    ← Complex.exp_intCast_mul]
  congr 2; push_cast; ring

/-- Interval-integral formula for the Fourier coefficients of
`TauCeti.blaschkeBoundaryMultiplier`. -/
theorem fourierCoeff_blaschkeBoundaryMultiplier_eq_intervalIntegral {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (k : ℤ) :
    AddCircle.fourierCoeff (blaschkeBoundaryMultiplier σ hσ : UnitAddCircle → ℂ) k =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.finiteBlaschkeProd σ (Complex.exp (Complex.I * θ)) *
            Complex.exp (-Complex.I * (k : ℂ) * θ) := by
  rw [AddCircle.fourierCoeff_congr_ae (ae_blaschkeBoundaryMultiplier σ hσ)]
  exact fourierCoeff_ofContinuous_eq_intervalIntegral (Complex.finiteBlaschkeProd σ) k

end BlaschkeBoundaryMultiplier

/-! ### Section 2: Backward Shift and Finite-Blaschke Model Space -/

section BackwardShiftAndModelSpace

/-- The unilateral backward shift $S^* = (\mathrm{hardyShift})^\dagger$ on
`TauCeti.HardySpace`. -/
def hardyBackwardShift : HardySpace →L[ℂ] HardySpace :=
  ContinuousLinearMap.adjoint hardyShift

/-- Definitional unfolding of `TauCeti.hardyBackwardShift`. -/
theorem hardyBackwardShift_def :
    hardyBackwardShift = ContinuousLinearMap.adjoint hardyShift :=
  (rfl)

/-- The backward shift shifts the Hardy basis coordinates down by one. -/
@[simp]
theorem hardyBasis_repr_hardyBackwardShift (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (hardyBackwardShift f) k = hardyBasis.repr f (k + 1) := by
  rw [HilbertBasis.repr_apply_apply, hardyBackwardShift_def,
    ContinuousLinearMap.adjoint_inner_right, hardyShift_hardyBasis,
    ← HilbertBasis.repr_apply_apply]

/-- The backward shift annihilates the constant Hardy basis vector $e_0$. -/
@[simp]
theorem hardyBackwardShift_hardyBasis_zero : hardyBackwardShift (hardyBasis 0) = 0 := by
  apply hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_hardyBackwardShift, HilbertBasis.repr_self, lp.single_apply,
    Pi.single_eq_of_ne (Nat.succ_ne_zero k), map_zero, FunLike.coe_zero, Pi.zero_apply]

/-- The backward shift lowers the Hardy basis index $e_{k+1} \mapsto e_k$. -/
@[simp]
theorem hardyBackwardShift_hardyBasis_succ (k : ℕ) :
    hardyBackwardShift (hardyBasis (k + 1)) = hardyBasis k := by
  apply hardyBasis.repr.injective
  ext j
  rw [hardyBasis_repr_hardyBackwardShift, HilbertBasis.repr_self, HilbertBasis.repr_self,
    lp.single_apply, lp.single_apply]
  by_cases h : j = k
  · subst h; simp
  · rw [Pi.single_eq_of_ne (by omega), Pi.single_eq_of_ne h]

/-- Difference-quotient disk function identity for the backward shift on the open unit disc:
$z (S^* f)(z) = f(z) - f(0)$. -/
theorem diskFunction_hardyBackwardShift (f : HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    z * (hardyBackwardShift f).diskFunction z = f.diskFunction z - f.diskFunction 0 := by
  have hsplit := (f.summable_norm_fourierCoeff_mul_pow hz).of_norm.tsum_eq_zero_add
  rw [← HardySpace.diskFunction_def, pow_zero, mul_one, Nat.cast_zero,
    ← HardySpace.diskFunction_apply_zero] at hsplit
  rw [hsplit, add_sub_cancel_left, HardySpace.diskFunction_def, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [← hardyBasis_repr, hardyBasis_repr_hardyBackwardShift, hardyBasis_repr, pow_succ']; ring

/-- The finite-Blaschke model space $K_B = (B H^2)^\perp \subseteq H^2(\mathbb{T})$. -/
def modelSpace {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    Submodule ℂ HardySpace :=
  (LinearMap.range (toeplitz (blaschkeBoundaryMultiplier σ hσ)).toLinearMap)ᗮ

/-- Definitional unfolding of `TauCeti.modelSpace`. -/
theorem modelSpace_def {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    modelSpace σ hσ =
      (LinearMap.range (toeplitz (blaschkeBoundaryMultiplier σ hσ)).toLinearMap)ᗮ :=
  (rfl)

/-- Every finite-Blaschke model space $K_B$ is invariant under `TauCeti.hardyBackwardShift`. -/
theorem hardyBackwardShift_mem_modelSpace {q : ℕ} {σ : Fin q → ℂ}
    {hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1} {f : HardySpace} (hf : f ∈ modelSpace σ hσ) :
    hardyBackwardShift f ∈ modelSpace σ hσ := by
  rw [modelSpace_def, Submodule.mem_orthogonal] at hf ⊢
  rintro _ ⟨h, rfl⟩
  have hcomm : Commute (toeplitz (blaschkeBoundaryMultiplier σ hσ)) hardyShift := by
    rw [hardyShift_def]
    exact (commute_toeplitz_fourierLp_one_iff _).mpr
      (blaschkeBoundaryMultiplier_mem_hardyMultiplierAlgebra σ hσ)
  have hS : hardyShift (toeplitz (blaschkeBoundaryMultiplier σ hσ) h) =
      toeplitz (blaschkeBoundaryMultiplier σ hσ) (hardyShift h) := by
    have := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T h) hcomm.eq
    simpa only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply] using this.symm
  rw [hardyBackwardShift_def, ContinuousLinearMap.adjoint_inner_right]
  change ⟪hardyShift (toeplitz (blaschkeBoundaryMultiplier σ hσ) h), f⟫_ℂ = 0
  rw [hS]
  exact hf _ ⟨hardyShift h, rfl⟩

/-- The compressed backward shift $S^*|_{K_B} : K_B \to K_B$ on a finite-Blaschke model space. -/
def modelBackwardShift {q : ℕ} (σ : Fin q → ℂ) (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) :
    modelSpace σ hσ →L[ℂ] modelSpace σ hσ :=
  (hardyBackwardShift.comp (modelSpace σ hσ).subtypeL).codRestrict (modelSpace σ hσ)
    fun x ↦ hardyBackwardShift_mem_modelSpace x.property

/-- Coercing `modelBackwardShift σ hσ x` to `HardySpace` applies `hardyBackwardShift`. -/
@[simp]
theorem coe_modelBackwardShift {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (x : modelSpace σ hσ) :
    (modelBackwardShift σ hσ x : HardySpace) = hardyBackwardShift (x : HardySpace) :=
  (rfl)

end BackwardShiftAndModelSpace

/-! ### Section 3: Generalized Szegő Kernels and Jordan Chain Relations -/

section GenSzegoKernel

private def genSzegoSeq (w : Metric.ball (0 : ℂ) 1) (r k : ℕ) : ℂ :=
  if k < r then 0 else (Nat.choose k r : ℂ) * (starRingEnd ℂ (w : ℂ)) ^ (k - r)

private lemma nat_choose_le_pow (n r : ℕ) : n.choose r ≤ n ^ r :=
  calc n.choose r ≤ n.choose r * r.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos r)
    _ = n.descFactorial r := by rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ n ^ r := Nat.descFactorial_le_pow n r

private lemma memℓp_genSzegoSeq (w : Metric.ball (0 : ℂ) 1) (r : ℕ) :
    Memℓp (genSzegoSeq w r) 2 := by
  refine memℓp_gen ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← summable_nat_add_iff r]
  have hw2 : ‖(w : ℂ)‖ ^ 2 < 1 := by
      nlinarith [norm_nonneg (w : ℂ), mem_ball_zero_iff.mp w.property]
  let ρ : ℝ := max (‖(w : ℂ)‖ ^ 2) (1 / 2)
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρ1 : ρ < 1 := max_lt hw2 (by norm_num)
  have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (2 * r)) * ρ ^ n := by
    have hρnorm : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0.le]
    simpa [Real.norm_of_nonneg, abs_of_pos hρ0, hρ0.le] using
      summable_norm_pow_mul_geometric_of_norm_lt_one (2 * r) hρnorm
  have hdom : Summable fun k : ℕ ↦ (((k + r : ℕ) : ℝ) ^ (2 * r)) * ρ ^ k :=
    (((summable_nat_add_iff r).mpr hbase).mul_right (ρ ^ r)⁻¹).congr fun k ↦ by
      rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ (pow_ne_zero r hρ0.ne'), mul_one]
  refine hdom.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  dsimp only [genSzegoSeq]
  rw [ite_eq_right (by omega), Nat.add_sub_cancel, norm_mul, norm_pow, Complex.norm_conj,
    Complex.norm_natCast, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
  have hch : (((k + r).choose r : ℝ)) ^ 2 ≤ (((k + r : ℕ) : ℝ)) ^ (2 * r) := by
    have h1 : ((k + r).choose r : ℝ) ≤ (((k + r : ℕ) : ℝ)) ^ r := by
      exact_mod_cast nat_choose_le_pow (k + r) r
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2).trans_eq (by rw [← pow_mul, mul_comm])
  exact mul_le_mul hch (pow_le_pow_left₀ (sq_nonneg _) (le_max_left _ _) k)
    (pow_nonneg (sq_nonneg _) k) (pow_nonneg (Nat.cast_nonneg _) _)

/-- The $r$-th generalized Szegő reproducing kernel at $w \in B(0, 1)$, whose Fourier coordinates
are $k \mapsto \binom{k}{r} \overline{w}^{k - r}$ for $k \ge r$ and $0$ for $k < r$. -/
def HardySpace.genSzegoKernel (w : Metric.ball (0 : ℂ) 1) (r : ℕ) : HardySpace :=
  hardyBasis.repr.symm ⟨genSzegoSeq w r, memℓp_genSzegoSeq w r⟩

/-- Fourier coordinates of `TauCeti.HardySpace.genSzegoKernel`. -/
@[simp]
theorem HardySpace.hardyBasis_repr_genSzegoKernel (w : Metric.ball (0 : ℂ) 1) (r k : ℕ) :
    hardyBasis.repr (HardySpace.genSzegoKernel w r) k =
      if k < r then 0 else (Nat.choose k r : ℂ) * (starRingEnd ℂ (w : ℂ)) ^ (k - r) := by
  simp [HardySpace.genSzegoKernel, genSzegoSeq]

/-- At order $r = 0$, the generalized Szegő kernel coincides with the standard Szegő kernel. -/
@[simp]
theorem HardySpace.genSzegoKernel_zero (w : Metric.ball (0 : ℂ) 1) :
    HardySpace.genSzegoKernel w 0 = HardySpace.reproducingKernel w := by
  apply hardyBasis.repr.injective; ext k; simp [HardySpace.hardyBasis_repr_reproducingKernel]

/-- The order-0 generalized Szegő kernel is an eigenvector of `TauCeti.hardyBackwardShift`
with eigenvalue $\overline{w}$. -/
theorem hardyBackwardShift_genSzegoKernel_zero (w : Metric.ball (0 : ℂ) 1) :
    hardyBackwardShift (HardySpace.genSzegoKernel w 0) =
      (starRingEnd ℂ (w : ℂ)) • HardySpace.genSzegoKernel w 0 := by
  apply hardyBasis.repr.injective; ext k; simp [pow_succ']

/-- Jordan chain identity for `TauCeti.hardyBackwardShift` on generalized Szegő kernels:
$S^* k_{w, r+1} = k_{w, r} + \overline{w} k_{w, r+1}$. -/
theorem hardyBackwardShift_genSzegoKernel_succ (w : Metric.ball (0 : ℂ) 1) (r : ℕ) :
    hardyBackwardShift (HardySpace.genSzegoKernel w (r + 1)) =
      HardySpace.genSzegoKernel w r +
        (starRingEnd ℂ (w : ℂ)) • HardySpace.genSzegoKernel w (r + 1) := by
  apply hardyBasis.repr.injective
  ext k
  rw [hardyBasis_repr_hardyBackwardShift, map_add hardyBasis.repr, map_smul, FunLike.coe_add,
    FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    HardySpace.hardyBasis_repr_genSzegoKernel, HardySpace.hardyBasis_repr_genSzegoKernel,
    HardySpace.hardyBasis_repr_genSzegoKernel]
  by_cases hkr : k < r
  · rw [ite_eq_left (by omega), ite_eq_left hkr, ite_eq_left (by omega)]; ring
  · by_cases heq : k = r
    · subst heq
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]; simp
    · rw [ite_eq_right (by omega), ite_eq_right hkr, ite_eq_right (by omega),
        show k + 1 - (r + 1) = k - r by omega,
        show ((k + 1).choose (r + 1) : ℂ) = (k.choose r : ℂ) + (k.choose (r + 1) : ℂ) from by
          exact_mod_cast Nat.choose_succ_succ k r]
      have hpow : starRingEnd ℂ (w : ℂ) * (starRingEnd ℂ (w : ℂ)) ^ (k - (r + 1)) =
          (starRingEnd ℂ (w : ℂ)) ^ (k - r) := by
        rw [← pow_succ', show k - (r + 1) + 1 = k - r by omega]
      linear_combination (k.choose (r + 1) : ℂ) * hpow.symm

/-- Closed-form disk function of the $r$-th generalized Szegő kernel on the open unit disc:
$z \mapsto z^r / (1 - \overline{w} z)^{r+1}$. -/
theorem HardySpace.diskFunction_genSzegoKernel (w : Metric.ball (0 : ℂ) 1) (r : ℕ)
    {z : ℂ} (hz : ‖z‖ < 1) :
    (HardySpace.genSzegoKernel w r).diskFunction z =
      z ^ r / (1 - starRingEnd ℂ (w : ℂ) * z) ^ (r + 1) := by
  have hden : 1 - starRingEnd ℂ (w : ℂ) * z ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (mem_ball_zero_iff.mpr hz) w.property
  induction r with
  | zero =>
    rw [HardySpace.genSzegoKernel_zero, HardySpace.diskFunction_reproducingKernel w hz,
      pow_zero, pow_one, one_div]
  | succ r ih =>
    have h0 : (HardySpace.genSzegoKernel w (r + 1)).diskFunction 0 = 0 := by
      rw [HardySpace.diskFunction_apply_zero, ← Nat.cast_zero, ← hardyBasis_repr,
        HardySpace.hardyBasis_repr_genSzegoKernel]; simp
    have hshift := diskFunction_hardyBackwardShift (HardySpace.genSzegoKernel w (r + 1)) hz
    rw [h0, sub_zero, hardyBackwardShift_genSzegoKernel_succ,
      HardySpace.diskFunction_add _ _ hz, HardySpace.diskFunction_smul, ih] at hshift
    have hmul : (1 - starRingEnd ℂ (w : ℂ) * z) *
        (HardySpace.genSzegoKernel w (r + 1)).diskFunction z =
        z ^ (r + 1) / (1 - starRingEnd ℂ (w : ℂ) * z) ^ (r + 1) := by
      rw [show (1 - starRingEnd ℂ (w : ℂ) * z) *
          (HardySpace.genSzegoKernel w (r + 1)).diskFunction z =
          z * (z ^ r / (1 - starRingEnd ℂ (w : ℂ) * z) ^ (r + 1)) by linear_combination -hshift,
        mul_div_assoc', ← pow_succ']
    rw [eq_div_iff (pow_ne_zero (r + 2) hden)]
    calc (HardySpace.genSzegoKernel w (r + 1)).diskFunction z *
          (1 - starRingEnd ℂ (w : ℂ) * z) ^ (r + 2)
        = (1 - starRingEnd ℂ (w : ℂ) * z) *
            (HardySpace.genSzegoKernel w (r + 1)).diskFunction z *
            (1 - starRingEnd ℂ (w : ℂ) * z) ^ (r + 1) := by rw [pow_succ']; ring
      _ = z ^ (r + 1) := by rw [hmul, div_mul_cancel₀ _ (pow_ne_zero (r + 1) hden)]

/-- Reproducing identity for generalized Szegő kernels:
$\langle k_{w, r}, f \rangle = \frac{1}{r!} f^{(r)}(w)$ for every $f \in H^2(\mathbb{T})$. -/
theorem HardySpace.inner_genSzegoKernel (w : Metric.ball (0 : ℂ) 1) (r : ℕ) (f : HardySpace) :
    ⟪HardySpace.genSzegoKernel w r, f⟫_ℂ =
      ((r.factorial : ℂ)⁻¹) * iteratedDeriv r f.diskFunction w := by
  let S : ℕ → ℂ → ℂ := fun N z ↦
    ∑ k ∈ Finset.range N, AddCircle.fourierCoeff (f : L2T) (k : ℤ) * z ^ k
  have hS_diff (N : ℕ) : DifferentiableOn ℂ (S N) (Metric.ball 0 1) :=
    DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul (differentiableOn_id.pow k)
  have hS_lim : Tendsto (fun N ↦ iteratedDeriv r (S N) w) atTop
      (𝓝 (iteratedDeriv r f.diskFunction w)) :=
    (Complex.tendstoLocallyUniformlyOn_iteratedDeriv isOpen_ball
      (Eventually.of_forall hS_diff) f.tendstoLocallyUniformlyOn_diskFunction r).tendsto_at
          w.property
  have hS_eval (N : ℕ) : ((r.factorial : ℂ)⁻¹) * iteratedDeriv r (S N) w =
      ∑ k ∈ Finset.range N,
        star (hardyBasis.repr (HardySpace.genSzegoKernel w r) k) * hardyBasis.repr f k := by
    have hsum_deriv : iteratedDeriv r (S N) w =
        ∑ k ∈ Finset.range N,
          AddCircle.fourierCoeff (f : L2T) (k : ℤ) * ((k.descFactorial r : ℂ) * (w : ℂ) ^ (k -
              r)) := by
      have hfn : S N = ∑ k ∈ Finset.range N,
          fun z : ℂ ↦ AddCircle.fourierCoeff (f : L2T) (k : ℤ) * z ^ k :=
        funext fun z ↦ by simp [S]
      rw [hfn, iteratedDeriv_sum (I := Finset.range N)
        (f := fun (k : ℕ) (z : ℂ) ↦ AddCircle.fourierCoeff (f : L2T) (k : ℤ) * z ^ k)
        (fun k _ ↦ (contDiffAt_const.mul (contDiffAt_id.pow k)))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    rw [hsum_deriv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [HardySpace.hardyBasis_repr_genSzegoKernel, hardyBasis_repr]
    by_cases hkr : k < r
    · rw [ite_eq_left hkr, star_zero, zero_mul, Nat.descFactorial_eq_zero_iff_lt.mpr hkr]; simp
    · rw [ite_eq_right hkr, Complex.star_def, map_mul, map_pow, RingHomCompTriple.comp_apply,
        RingHom.id_apply, Complex.conj_natCast, Nat.descFactorial_eq_factorial_mul_choose,
        Nat.cast_mul]
      have hrf : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      field_simp [hrf]
  have hinner_hasSum : HasSum (fun k : ℕ ↦
      star (hardyBasis.repr (HardySpace.genSzegoKernel w r) k) * hardyBasis.repr f k)
      ⟪HardySpace.genSzegoKernel w r, f⟫_ℂ := by
    have h := lp.hasSum_inner (𝕜 := ℂ) (hardyBasis.repr (HardySpace.genSzegoKernel w r))
      (hardyBasis.repr f)
    rw [hardyBasis.repr.inner_map_map] at h
    exact h.congr_fun fun k ↦ by rw [RCLike.inner_apply, RCLike.star_def, mul_comm]
  exact tendsto_nhds_unique
    (by simpa only [← hS_eval] using hinner_hasSum.tendsto_sum_nat) (hS_lim.const_mul _)

end GenSzegoKernel

/-! ### Section 4: Range Characterization, Repeated Poles, Basis, Rational Form & Determinant -/

section RepeatedPoles

private lemma analyticOrderAt_blaschkeFactor_self_aux {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    analyticOrderAt (Complex.blaschkeFactor w) w = 1 := by
  have hden : 1 - starRingEnd ℂ w * w ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hw hw
  have han : AnalyticAt ℂ (Complex.blaschkeFactor w) w :=
    Complex.analyticOnNhd_blaschkeFactor w w fun h ↦ hden (by rw [h, sub_self])
  refine han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (Complex.blaschkeFactor_self w) ?_
  have hd : HasDerivAt (Complex.blaschkeFactor w) ((1 - starRingEnd ℂ w * w)⁻¹) w :=
    (((hasDerivAt_id w).sub_const w).div
      (by simpa using ((hasDerivAt_id w).const_mul (starRingEnd ℂ w)).const_sub 1)
      hden).congr_deriv (by
        dsimp only [id]
        rw [sub_self, zero_mul, sub_zero, one_mul, sq, div_mul_cancel_left₀ hden])
  rw [hd.deriv]; exact inv_ne_zero hden

/-- A Hardy function lies in the range of `toeplitz (blaschkeBoundaryMultiplier σ hσ)` if and
only if its disk function vanishes on `σ` with multiplicity. -/
theorem mem_range_toeplitz_blaschkeBoundaryMultiplier_iff {q : ℕ} (σ : Fin q → ℂ)
    (hσ : ∀ i, σ i ∈ Metric.ball (0 : ℂ) 1) (f : HardySpace) :
    f ∈ LinearMap.range (toeplitz (blaschkeBoundaryMultiplier σ hσ)).toLinearMap ↔
      Complex.VanishesOnFinite σ f.diskFunction := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    change Complex.VanishesOnFinite σ (toeplitz (blaschkeBoundaryMultiplier σ hσ) g).diskFunction
    rw [Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (toeplitz (blaschkeBoundaryMultiplier σ hσ) g).differentiableOn_diskFunction]
    intro u hu
    have hB_van := (Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
      (Complex.differentiableOn_finiteBlaschkeProd_ball hσ)).mp
      (Complex.vanishesOnFinite_finiteBlaschkeProd hσ) u hu
    have hev : (toeplitz (blaschkeBoundaryMultiplier σ hσ) g).diskFunction =ᶠ[𝓝 u]
        Complex.finiteBlaschkeProd σ * g.diskFunction :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hu,
        fun z hz ↦ diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ g
          (mem_ball_zero_iff.mp hz)⟩
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul
      (Complex.analyticOnNhd_finiteBlaschkeProd_closedBall hσ u (ball_subset_closedBall hu))
      (g.analyticOnNhd_diskFunction u hu)]
    exact le_trans hB_van le_self_add
  · intro hvan
    induction q generalizing f with
    | zero =>
      refine ⟨f, ?_⟩
      change toeplitz (blaschkeBoundaryMultiplier σ hσ) f = f
      apply sub_eq_zero.mp
      apply (HardySpace.eqOn_diskFunction_zero_iff _).mp
      intro z hz
      rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ f,
        HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz), HardySpace.diskFunction_smul,
        diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ f (mem_ball_zero_iff.mp hz),
        Complex.finiteBlaschkeProd_apply]
      simp
    | succ q ih =>
      let σ' : Fin q → ℂ := fun i ↦ σ i.castSucc
      let w : ℂ := σ (Fin.last q)
      have hσ' : ∀ i, σ' i ∈ Metric.ball (0 : ℂ) 1 := fun i ↦ hσ i.castSucc
      have hw : w ∈ Metric.ball (0 : ℂ) 1 := hσ (Fin.last q)
      have hf0 : f.diskFunction w = 0 := by
        simpa using hvan w hw 0 (Finset.card_pos.mpr
          ⟨Fin.last q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      obtain ⟨h, hh, _⟩ := exists_unique_hardyShift_sub_smul_eq_of_diskFunction_eq_zero f hw hf0
      let g : HardySpace := h - (starRingEnd ℂ w) • hardyShift h
      have hg_disk : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f.diskFunction z = Complex.blaschkeFactor w z * g.diskFunction z := fun z hz ↦ by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have hden : 1 - starRingEnd ℂ w * z ≠ 0 :=
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hw
        have hf_eq : f.diskFunction z = (z - w) * h.diskFunction z := by
          rw [← hh, sub_eq_add_neg, ← neg_one_smul ℂ (w • h),
            HardySpace.diskFunction_add _ _ hz1, diskFunction_hardyShift h hz1,
            HardySpace.diskFunction_smul, HardySpace.diskFunction_smul]; ring
        have hg_eq : g.diskFunction z = (1 - starRingEnd ℂ w * z) * h.diskFunction z := by
          dsimp only [g]
          rw [sub_eq_add_neg, ← neg_one_smul ℂ ((starRingEnd ℂ w) • hardyShift h),
            HardySpace.diskFunction_add _ _ hz1, HardySpace.diskFunction_smul,
            HardySpace.diskFunction_smul, diskFunction_hardyShift h hz1]; ring
        rw [hg_eq, Complex.blaschkeFactor_def, div_mul_eq_mul_div, mul_left_comm (z - w),
          mul_div_cancel_left₀ _ hden, hf_eq]
      have hg_van : Complex.VanishesOnFinite σ' g.diskFunction := by
        rw [Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt g.differentiableOn_diskFunction]
        intro u hu
        have hord_f := (Complex.vanishesOnFinite_iff_natCast_le_analyticOrderAt
          f.differentiableOn_diskFunction).mp hvan u hu
        have hden : 1 - starRingEnd ℂ w * u ≠ 0 :=
          TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hu hw
        have han_fac : AnalyticAt ℂ (Complex.blaschkeFactor w) u :=
          Complex.analyticOnNhd_blaschkeFactor w u fun h1 ↦ hden (by rw [h1, sub_self])
        rw [analyticOrderAt_congr (eventuallyEq_iff_exists_mem.mpr
          ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hu, hg_disk⟩)] at hord_f
        change _ ≤ analyticOrderAt (Complex.blaschkeFactor w * g.diskFunction) u at hord_f
        rw [analyticOrderAt_mul han_fac (g.analyticOnNhd_diskFunction u hu)] at hord_f
        have hcard_split : (Finset.univ.filter (fun i : Fin (q + 1) ↦ σ i = u)).card =
            (Finset.univ.filter (fun i : Fin q ↦ σ' i = u)).card + (if w = u then 1 else 0) := by
          simp_rw [Finset.card_filter, Fin.sum_univ_castSucc]; rfl
        by_cases hwu : w = u
        · subst hwu
          simp only [↓reduceIte] at hcard_split
          rw [hcard_split, Nat.cast_add, Nat.cast_one,
            analyticOrderAt_blaschkeFactor_self_aux hw] at hord_f
          cases h1 : analyticOrderAt g.diskFunction w with
          | top => simp
          | coe m => rw [h1] at hord_f; norm_cast at hord_f ⊢; omega
        · simp only [hwu, ↓reduceIte, add_zero] at hcard_split
          have hfac_zero : analyticOrderAt (Complex.blaschkeFactor w) u = 0 := by
            rw [han_fac.analyticOrderAt_eq_zero, Complex.blaschkeFactor_def, div_ne_zero_iff]
            exact ⟨sub_ne_zero.mpr (Ne.symm hwu), hden⟩
          rw [hfac_zero, zero_add] at hord_f; exact hcard_split ▸ hord_f
      obtain ⟨k, hk⟩ := ih σ' hσ' g hg_van
      refine ⟨k, ?_⟩
      change toeplitz (blaschkeBoundaryMultiplier σ hσ) k = f
      apply sub_eq_zero.mp; apply (HardySpace.eqOn_diskFunction_zero_iff _).mp
      intro z hz
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ f,
        HardySpace.diskFunction_add _ _ hz1, HardySpace.diskFunction_smul,
        diskFunction_toeplitz_blaschkeBoundaryMultiplier σ hσ k hz1, hg_disk z hz]
      have hk_disk : g.diskFunction z = Complex.finiteBlaschkeProd σ' z * k.diskFunction z := by
        have hk' : toeplitz (blaschkeBoundaryMultiplier σ' hσ') k = g := hk
        rw [← hk', diskFunction_toeplitz_blaschkeBoundaryMultiplier σ' hσ' k hz1]
      rw [hk_disk, Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply,
        Fin.prod_univ_castSucc]; ring

/-- Repeat each entry of `μ : Fin m → ℂ` exactly `n` times to form a tuple of length `m * n`. -/
def repeatTuple {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) : Fin (m * n) → ℂ :=
  fun idx ↦ μ (finProdFinEquiv.symm idx).1

/-- Definitional unfolding of `TauCeti.repeatTuple`. -/
theorem repeatTuple_def {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) :
    repeatTuple μ n = fun idx ↦ μ (finProdFinEquiv.symm idx).1 :=
  (rfl)

/-- Every entry of `repeatTuple μ n` lies in `Metric.ball (0 : ℂ) 1` when every `μ i` does. -/
theorem repeatTuple_mem_ball {m : ℕ} {μ : Fin m → ℂ}
    (hμ : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (n : ℕ) :
    ∀ idx : Fin (m * n), repeatTuple μ n idx ∈ Metric.ball (0 : ℂ) 1 :=
  fun idx ↦ hμ (finProdFinEquiv.symm idx).1

/-- The finite Blaschke product of `repeatTuple μ n` is the $n$-th power of the finite Blaschke
product of `μ`. -/
theorem finiteBlaschkeProd_repeatTuple {m : ℕ} (μ : Fin m → ℂ) (n : ℕ) (z : ℂ) :
    Complex.finiteBlaschkeProd (repeatTuple μ n) z =
      (Complex.finiteBlaschkeProd μ z) ^ n := by
  rw [Complex.finiteBlaschkeProd_apply, Complex.finiteBlaschkeProd_apply]
  calc ∏ idx : Fin (m * n), Complex.blaschkeFactor (repeatTuple μ n idx) z
      = ∏ p : Fin m × Fin n, Complex.blaschkeFactor (μ p.1) z :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    _ = ∏ i : Fin m, ∏ _ : Fin n, Complex.blaschkeFactor (μ i) z := Fintype.prod_prod_type _
    _ = ∏ i : Fin m, Complex.blaschkeFactor (μ i) z ^ n := by simp [Finset.prod_const]
    _ = (∏ i : Fin m, Complex.blaschkeFactor (μ i) z) ^ n := Finset.prod_pow _ _ _

private lemma card_filter_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_inj : Function.Injective μ) (w : ℂ) :
    (by classical exact
        (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = w)).card) =
      if ∃ i : Fin m, μ i = w then n else 0 := by
  classical
  have hbij : (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = w)).card =
      (Finset.univ.filter (fun p : Fin m × Fin n ↦ μ p.1 = w)).card :=
    Finset.card_bij (fun idx _ ↦ finProdFinEquiv.symm idx)
      (fun idx hidx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hidx).2⟩)
      (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
      (fun p hp ↦ ⟨finProdFinEquiv p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [repeatTuple] using (Finset.mem_filter.mp hp).2⟩, finProdFinEquiv.symm_apply_apply p⟩)
  rw [hbij]
  split_ifs with hex
  · obtain ⟨i₀, rfl⟩ := hex
    have hset : Finset.univ.filter (fun p : Fin m × Fin n ↦ μ p.1 = μ i₀) =
        ({i₀} : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin n)) := by
      ext ⟨i, r⟩; simp [hμ_inj.eq_iff, eq_comm]
    rw [hset, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
      Fintype.card_fin]
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ hp ↦ hex ⟨p.1, hp⟩)

private lemma genSzegoKernel_mem_modelSpace_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (p : Fin m × Fin n) :
    HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2 ∈
      modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) := by
  rw [modelSpace_def, Submodule.mem_orthogonal]
  intro f hf
  rw [inner_eq_zero_symm, HardySpace.inner_genSzegoKernel]
  have hvan := (mem_range_toeplitz_blaschkeBoundaryMultiplier_iff
    (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) f).mp hf
  have hcard : (by classical exact
      (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = μ p.1)).card) = n := by
    rw [card_filter_repeatTuple hμ_inj, ite_eq_left ⟨p.1, rfl⟩]
  have hk : (p.2 : ℕ) < (by classical exact
      (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = μ p.1)).card) :=
    hcard.symm ▸ p.2.isLt
  rw [hvan (μ p.1) (hμ_ball p.1) p.2 hk, mul_zero]

private lemma modelSpace_repeatTuple_eq_span {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) =
      Submodule.span ℂ (Set.range fun p : Fin m × Fin n ↦
        HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2) := by
  let S : Submodule ℂ HardySpace :=
    Submodule.span ℂ (Set.range fun p : Fin m × Fin n ↦
      HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2)
  have hfin : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have : CompleteSpace S := (Submodule.isComplete_of_finiteDimensional S).completeSpace_coe
  have hS_orth : Sᗮ =
      LinearMap.range (toeplitz (blaschkeBoundaryMultiplier (repeatTuple μ n)
        (repeatTuple_mem_ball hμ_ball n))).toLinearMap := by
    ext f
    rw [mem_range_toeplitz_blaschkeBoundaryMultiplier_iff, Submodule.mem_orthogonal]
    constructor
    · intro hf w hw k hk
      rw [card_filter_repeatTuple hμ_inj] at hk
      split_ifs at hk with hex
      · obtain ⟨i, rfl⟩ := hex
        have h0 := hf (HardySpace.genSzegoKernel ⟨μ i, hμ_ball i⟩ k)
          (Submodule.subset_span ⟨(i, ⟨k, hk⟩), rfl⟩)
        rw [HardySpace.inner_genSzegoKernel] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      · omega
    · intro hvan g hg
      induction hg using Submodule.span_induction with
      | mem _ hx =>
        obtain ⟨⟨i, r⟩, rfl⟩ := hx
        rw [HardySpace.inner_genSzegoKernel]
        have hcard : (by classical exact
            (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = μ i)).card) = n := by
          rw [card_filter_repeatTuple hμ_inj, ite_eq_left ⟨i, rfl⟩]
        have hk : (r : ℕ) < (by classical exact
            (Finset.univ.filter (fun idx : Fin (m * n) ↦ repeatTuple μ n idx = μ i)).card) :=
          hcard.symm ▸ r.isLt
        rw [hvan (μ i) (hμ_ball i) r hk, mul_zero]
      | zero => simp
      | add _ _ _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c _ _ hx => rw [inner_smul_left, hx, mul_zero]
  rw [modelSpace_def, ← hS_orth, Submodule.orthogonal_orthogonal]

private def polyToHardy (P : ℂ[X]) : HardySpace :=
  ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k • hardyBasis k

private lemma diskFunction_polyToHardy (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ < 1) :
    (polyToHardy P).diskFunction z = P.eval z := by
  have hsum_disk : ∀ (s : Finset ℕ) (f : ℕ → HardySpace),
      (∑ k ∈ s, f k).diskFunction z = ∑ k ∈ s, (f k).diskFunction z := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz, ih, Finset.sum_insert ha]
  dsimp only [polyToHardy]
  rw [hsum_disk]
  simp_rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_hardyBasis]
  exact (P.eval_eq_sum_range z).symm

private lemma contDiffAt_poly_eval (Q : ℂ[X]) (w : ℂ) :
    ContDiffAt ℂ ⊤ (fun z : ℂ ↦ Q.eval z) w := by
  have hfn : (fun z : ℂ ↦ Q.eval z) =
      fun z : ℂ ↦ ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * z ^ i :=
    funext fun z ↦ Q.eval_eq_sum_range z
  rw [hfn]
  exact ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (contDiffAt_id.pow i)

private lemma linearIndependent_genSzegoKernel_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    LinearIndependent ℂ (fun p : Fin m × Fin n ↦
      HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i₀, r₀⟩
  suffices ∀ d : ℕ, ∀ r : Fin n, n - 1 - r.val = d → c (i₀, r) = 0 from
    this (n - 1 - r₀.val) r₀ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r hr
    let Q : ℂ[X] := ∏ j ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (μ j)) ^ n
    let P : ℂ[X] := (Polynomial.X - Polynomial.C (μ i₀)) ^ r.val * Q
    have hinner : ⟪∑ p : Fin m × Fin n,
        c p • HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2, polyToHardy P⟫_ℂ = 0 := by
      rw [hc, inner_zero_left]
    rw [sum_inner] at hinner
    have hev_P (w : ℂ) (hw : w ∈ Metric.ball (0 : ℂ) 1) :
        (polyToHardy P).diskFunction =ᶠ[𝓝 w] fun z ↦ P.eval z :=
      eventuallyEq_iff_exists_mem.mpr ⟨Metric.ball (0 : ℂ) 1, isOpen_ball.mem_nhds hw,
        fun z hz ↦ diskFunction_polyToHardy P (mem_ball_zero_iff.mp hz)⟩
    have hterm_zero (p : Fin m × Fin n) (hp : p ≠ (i₀, r)) :
        ⟪c p • HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2, polyToHardy P⟫_ℂ = 0 := by
      rw [inner_smul_left, HardySpace.inner_genSzegoKernel,
        (hev_P (μ p.1) (hμ_ball p.1)).iteratedDeriv_eq]
      by_cases hi : p.1 = i₀
      · rcases lt_or_gt_of_ne (fun h ↦ hp (Prod.ext hi h)) with hlt | hgt
        · have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - μ i₀) ^ r.val • Q.eval z :=
            funext fun z ↦ by simp [P]
          rw [hi, hfn,
            ((contDiffAt_poly_eval Q (μ i₀)).of_le le_top).iteratedDeriv_pow_sub_smul_eq_zero hlt,
            mul_zero, mul_zero]
        · have hcp0 : c p = 0 := by
            have hlt_val : r.val < p.2.val := Fin.lt_def.mp hgt
            have hp2_lt : p.2.val < n := p.2.isLt
            have := ih (n - 1 - p.2.val) (by omega) p.2 rfl
            rwa [← hi] at this
          rw [hcp0, map_zero, zero_mul]
      · have hmem : p.1 ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
        let Q' : ℂ[X] := (Polynomial.X - Polynomial.C (μ i₀)) ^ r.val *
          ∏ j ∈ (Finset.univ.erase i₀).erase p.1, (Polynomial.X - Polynomial.C (μ j)) ^ n
        have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - μ p.1) ^ n • Q'.eval z :=
          funext fun z ↦ by
            dsimp only [P, Q, Q']
            rw [← Finset.mul_prod_erase _ _ hmem]
            simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C]; ring
        rw [hfn,
          ((contDiffAt_poly_eval Q' (μ p.1)).of_le le_top).iteratedDeriv_pow_sub_smul_eq_zero
            p.2.isLt,
          mul_zero, mul_zero]
    rw [Finset.sum_eq_single (i₀, r) (fun p _ hp ↦ hterm_zero p hp)
      (fun h ↦ absurd (Finset.mem_univ _) h), inner_smul_left,
      HardySpace.inner_genSzegoKernel, (hev_P (μ i₀) (hμ_ball i₀)).iteratedDeriv_eq] at hinner
    have hfn : (fun z : ℂ ↦ P.eval z) = fun z : ℂ ↦ (z - μ i₀) ^ r.val • Q.eval z :=
      funext fun z ↦ by simp [P]
    have hrf : (r.val.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r.val)
    rw [hfn, iteratedDeriv_pow_sub_smul_self ((contDiffAt_poly_eval Q (μ i₀)).of_le le_top)]
      at hinner
    dsimp only at hinner
    rw [nsmul_eq_mul, inv_mul_cancel_left₀ hrf] at hinner
    have hQ_ne : Q.eval (μ i₀) ≠ 0 := by
      dsimp only [Q]; rw [Polynomial.eval_prod]
      refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact pow_ne_zero n (sub_ne_zero.mpr fun heq ↦ (Finset.mem_erase.mp hj).1 (hμ_inj heq.symm))
    exact (map_eq_zero (starRingEnd ℂ)).mp ((mul_eq_zero.mp hinner).resolve_right hQ_ne)

/-- The Jordan basis of `modelSpace (repeatTuple μ n) _` indexed by `Fin m × Fin n`, formed by
the generalized Szegő kernels `genSzegoKernel ⟨μ i, hμ_ball i⟩ r`. -/
def modelSpaceRepeatTupleBasis {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) (n : ℕ) :
    Module.Basis (Fin m × Fin n) ℂ
      (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) :=
  Module.Basis.mk
    (v := fun p : Fin m × Fin n ↦
      ⟨HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2,
        genSzegoKernel_mem_modelSpace_repeatTuple hμ_ball hμ_inj p⟩)
    ((linearIndependent_genSzegoKernel_repeatTuple (n := n) hμ_ball hμ_inj).of_comp
      (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).subtype)
    (by
      intro ⟨f, hf⟩ _
      have hf_span : f ∈ Submodule.span ℂ (Set.range fun p : Fin m × Fin n ↦
          HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2) := by
        rwa [← modelSpace_repeatTuple_eq_span hμ_ball hμ_inj]
      have hsub : ∀ g (hg : g ∈ Submodule.span ℂ (Set.range fun p : Fin m × Fin n ↦
          HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2)),
          ⟨g, (modelSpace_repeatTuple_eq_span hμ_ball hμ_inj).symm ▸ hg⟩ ∈
            Submodule.span ℂ (Set.range fun p : Fin m × Fin n ↦
              (⟨HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2,
                genSzegoKernel_mem_modelSpace_repeatTuple hμ_ball hμ_inj p⟩ :
                modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n))) := by
        intro g hg
        induction hg using Submodule.span_induction with
        | mem _ hx => obtain ⟨p, rfl⟩ := hx; exact Submodule.subset_span ⟨p, rfl⟩
        | zero => exact Submodule.zero_mem _
        | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
        | smul c _ _ ihx => exact Submodule.smul_mem _ c ihx
      exact hsub f hf_span)

/-- Coercing a basis vector of `modelSpaceRepeatTupleBasis` to `HardySpace` recovers the
corresponding generalized Szegő kernel. -/
@[simp]
theorem coe_modelSpaceRepeatTupleBasis {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (p : Fin m × Fin n) :
    (modelSpaceRepeatTupleBasis hμ_ball hμ_inj n p : HardySpace) =
      HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2 := by
  simp [modelSpaceRepeatTupleBasis]

/-- The complex dimension of the model space $K_{B^n}$ for $m$ distinct poles is $m n$. -/
theorem finrank_modelSpace_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    Module.finrank ℂ (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) = m * n := by
  rw [Module.finrank_eq_card_basis (modelSpaceRepeatTupleBasis hμ_ball hμ_inj n),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma degree_one_sub_C_mul_X_pow_le (a : ℂ) (k : ℕ) :
    ((1 - Polynomial.C a * Polynomial.X) ^ k).degree ≤ (k : WithBot ℕ) := by
  have h1 : (1 - Polynomial.C a * Polynomial.X).degree ≤ (1 : WithBot ℕ) :=
    (Polynomial.degree_sub_le _ _).trans (max_le (Polynomial.degree_one_le.trans (by simp))
      (Polynomial.degree_C_mul_X_le a))
  exact (Polynomial.degree_pow_le _ _).trans (by
    simpa [nsmul_eq_mul, mul_one] using mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k))

private lemma exists_poly_of_mem_modelSpace_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    {f : HardySpace} (hf : f ∈ modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) :
    ∃ P : ℂ[X], P.degree < (m * n : WithBot ℕ) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f.diskFunction z = P.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := by
  classical
  let b := modelSpaceRepeatTupleBasis hμ_ball hμ_inj n
  let c : Fin m × Fin n → ℂ := fun p ↦ b.repr ⟨f, hf⟩ p
  let Q : Fin m × Fin n → ℂ[X] := fun p ↦
    Polynomial.X ^ (p.2 : ℕ) *
      (1 - Polynomial.C (starRingEnd ℂ (μ p.1)) * Polynomial.X) ^ (n - 1 - p.2.val) *
      ∏ j ∈ Finset.univ.erase p.1, (1 - Polynomial.C (starRingEnd ℂ (μ j)) * Polynomial.X) ^ n
  let P : ℂ[X] := ∑ p : Fin m × Fin n, Polynomial.C (c p) * Q p
  have hQ_deg (p : Fin m × Fin n) : (Q p).degree < (m * n : WithBot ℕ) := by
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos p.1).ne'
    have hprod_deg : (∏ j ∈ Finset.univ.erase p.1,
        (1 - Polynomial.C (starRingEnd ℂ (μ j)) * Polynomial.X) ^ n).degree ≤
        (((m - 1) * n : ℕ) : WithBot ℕ) := by
      refine (Polynomial.degree_prod_le _ _).trans ?_
      refine (Finset.sum_le_sum fun j _ ↦ degree_one_sub_C_mul_X_pow_le _ n).trans_eq ?_
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_cast
    have h1 : (Polynomial.X ^ (p.2 : ℕ) : ℂ[X]).degree ≤ (p.2.val : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow]
    have htot : (Q p).degree ≤
        ((p.2.val + (n - 1 - p.2.val) + (m - 1) * n : ℕ) : WithBot ℕ) := by
      dsimp only [Q]
      refine (Polynomial.degree_mul_le _ _).trans
        ((add_le_add (Polynomial.degree_mul_le _ _) le_rfl).trans
          ((add_le_add (add_le_add h1 (degree_one_sub_C_mul_X_pow_le _ _)) hprod_deg).trans_eq ?_))
      norm_cast
    have hlt_nat : p.2.val + (n - 1 - p.2.val) + (m - 1) * n < m * n := by
      have hp2 := p.2.isLt
      have : (m - 1) * n + n = m * n := by
        cases m with | zero => omega | succ m' => simp [Nat.succ_mul]
      omega
    exact lt_of_le_of_lt htot (WithBot.coe_lt_coe.mpr hlt_nat)
  have hP_deg : P.degree < (m * n : WithBot ℕ) :=
    Polynomial.mem_degreeLT.mp (Submodule.sum_mem _ fun p _ ↦ Polynomial.mem_degreeLT.mpr <|
      lt_of_le_of_lt ((Polynomial.degree_mul_le _ _).trans (by
        simpa using add_le_add Polynomial.degree_C_le le_rfl)) (hQ_deg p))
  refine ⟨P, hP_deg, fun z hz ↦ ?_⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hf_eq : f = ∑ p : Fin m × Fin n,
      c p • HardySpace.genSzegoKernel ⟨μ p.1, hμ_ball p.1⟩ p.2 := by
    have hval := congrArg Subtype.val (b.sum_repr ⟨f, hf⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul, b, coe_modelSpaceRepeatTupleBasis] using
      hval.symm
  have hdisk_sum : ∀ (s : Finset (Fin m × Fin n)) (g : Fin m × Fin n → HardySpace),
      (∑ p ∈ s, g p).diskFunction z = ∑ p ∈ s, (g p).diskFunction z := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz1, ih, Finset.sum_insert ha]
  rw [hf_eq, hdisk_sum]
  dsimp only [P]
  rw [show (∑ p : Fin m × Fin n, Polynomial.C (c p) * Q p).eval z =
      ∑ p : Fin m × Fin n, (Polynomial.C (c p) * Q p).eval z from
      map_sum (Polynomial.evalRingHom z) _ _, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [HardySpace.diskFunction_smul, HardySpace.diskFunction_genSzegoKernel _ _ hz1,
    Polynomial.eval_mul, Polynomial.eval_C, mul_div_assoc]
  congr 1
  have hden_ne : (1 - starRingEnd ℂ (μ p.1) * z) ^ n ≠ 0 :=
    pow_ne_zero n (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hμ_ball p.1))
  have hprod_ne : (∏ j ∈ Finset.univ.erase p.1, (1 - starRingEnd ℂ (μ j) * z) ^ n) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦
      pow_ne_zero n (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hμ_ball j))
  have hD : ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n =
      (1 - starRingEnd ℂ (μ p.1) * z) ^ n *
        ∏ j ∈ Finset.univ.erase p.1, (1 - starRingEnd ℂ (μ j) * z) ^ n :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p.1)).symm
  have hQ_eval : (Q p).eval z =
      z ^ p.2.val * (1 - starRingEnd ℂ (μ p.1) * z) ^ (n - 1 - p.2.val) *
        ∏ j ∈ Finset.univ.erase p.1, (1 - starRingEnd ℂ (μ j) * z) ^ n := by
    dsimp only [Q]
    simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_prod]
  have hexp : (1 - starRingEnd ℂ (μ p.1) * z) ^ n =
      (1 - starRingEnd ℂ (μ p.1) * z) ^ (n - 1 - p.2.val) *
        (1 - starRingEnd ℂ (μ p.1) * z) ^ (p.2.val + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hQ_eval, hD, mul_div_mul_right _ _ hprod_ne, div_eq_div_iff
    (pow_ne_zero _ (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hμ_ball p.1))) hden_ne,
    hexp]; ring

/-- **Rational characterization of the model space $K_{B^n}$.** For distinct poles
$\mu_1, \dots, \mu_m \in B(0, 1)$, a Hardy function $f \in H^2(\mathbb{T})$ belongs to
$K_{B^n}$ if and only if its disk function equals $P(z) / \prod_{i=1}^m (1 - \overline{\mu_i} z)^n$
for a polynomial $P \in \mathbb{C}[X]$ of degree strictly less than $m n$. -/
theorem mem_modelSpace_repeatTuple_iff_exists_poly {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (f : HardySpace) :
    f ∈ modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) ↔
      ∃ P : ℂ[X], P.degree < (m * n : WithBot ℕ) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          f.diskFunction z = P.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := by
  refine ⟨exists_poly_of_mem_modelSpace_repeatTuple hμ_ball hμ_inj, ?_⟩
  rintro ⟨P, hP_deg, hP_eq⟩
  let K := modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)
  let V := Polynomial.degreeLT ℂ (m * n)
  have hpoly_uniq : ∀ (P₁ P₂ : ℂ[X]),
      (∀ z ∈ Metric.ball (0 : ℂ) 1,
        P₁.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n =
        P₂.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n) → P₁ = P₂ := by
    intro P₁ P₂ heq
    apply sub_eq_zero.mp; by_contra hne
    have hinf : (Metric.ball (0 : ℂ) 1).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((1 / ((k : ℝ) + 2) : ℝ) : ℂ))
        (fun a b hab ↦ by
          have hre := congrArg Complex.re hab
          simp only [Complex.ofReal_re, one_div, inv_inj] at hre
          exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ)))
        fun k ↦ by
          rw [mem_ball_zero_iff, Complex.norm_of_nonneg (by positivity)]
          have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
    have hsub : Metric.ball (0 : ℂ) 1 ⊆ ((P₁ - P₂).roots.toFinset : Set ℂ) := fun z hz ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot,
        Polynomial.eval_sub, sub_eq_zero]
      have hden : (∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦
          pow_ne_zero n (TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (hμ_ball i))
      exact (div_left_inj₀ hden).mp (heq z hz)
    exact hinf ((Finset.finite_toSet _).subset hsub)
  have hex (x : K) : ∃ Q : V, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (x : HardySpace).diskFunction z =
        Q.val.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := by
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := exists_poly_of_mem_modelSpace_repeatTuple hμ_ball hμ_inj x.property
    exact ⟨⟨Q, Polynomial.mem_degreeLT.mpr hQ_deg⟩, hQ_eq⟩
  let Φfun : K → V := fun x ↦ (hex x).choose
  have hΦ_spec (x : K) : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (x : HardySpace).diskFunction z =
        (Φfun x).val.eval z / ∏ i : Fin m, (1 - starRingEnd ℂ (μ i) * z) ^ n := (hex x).choose_spec
  let Φ : K →ₗ[ℂ] V :=
    { toFun := Φfun
      map_add' := fun x y ↦ Subtype.ext <| hpoly_uniq _ _ fun z hz ↦ by
        rw [← hΦ_spec (x + y) z hz, Submodule.coe_add,
          HardySpace.diskFunction_add _ _ (mem_ball_zero_iff.mp hz),
          hΦ_spec x z hz, hΦ_spec y z hz, Submodule.coe_add, Polynomial.eval_add, add_div]
      map_smul' := fun c x ↦ Subtype.ext <| hpoly_uniq _ _ fun z hz ↦ by
        rw [RingHom.id_apply, ← hΦ_spec (c • x) z hz, SetLike.val_smul,
          HardySpace.diskFunction_smul, hΦ_spec x z hz, SetLike.val_smul, Polynomial.eval_smul,
          smul_eq_mul, mul_div_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx; apply Subtype.ext; apply (HardySpace.eqOn_diskFunction_zero_iff _).mp
    intro z hz
    rw [hΦ_spec x z hz, show (Φfun x : ℂ[X]) = 0 from congrArg Subtype.val hx]; simp
  have : Module.Finite ℂ K :=
    Module.Finite.of_basis (modelSpaceRepeatTupleBasis hμ_ball hμ_inj n)
  have : Module.Finite ℂ V := (Polynomial.degreeLTEquiv ℂ (m * n)).symm.finiteDimensional
  have hrank : Module.finrank ℂ K = Module.finrank ℂ V := by
    rw [finrank_modelSpace_repeatTuple hμ_ball hμ_inj,
      (Polynomial.degreeLTEquiv ℂ (m * n)).finrank_eq, Module.finrank_fin_fun]
  obtain ⟨⟨g, hg⟩, hgP⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hΦ_inj
      ⟨P, Polynomial.mem_degreeLT.mpr hP_deg⟩
  have hfg : f = g := by
    apply sub_eq_zero.mp; apply (HardySpace.eqOn_diskFunction_zero_iff _).mp
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [Pi.zero_apply, sub_eq_add_neg, ← neg_one_smul ℂ g,
      HardySpace.diskFunction_add _ _ hz1, HardySpace.diskFunction_smul, hP_eq z hz,
      hΦ_spec ⟨g, hg⟩ z hz, show (Φfun ⟨g, hg⟩ : ℂ[X]) = P from congrArg Subtype.val hgP]; ring
  rwa [hfg]

/-- **Determinant of the compressed backward shift on $K_{B^n}$.** For distinct poles
$\mu_1, \dots, \mu_m \in B(0, 1)$,
$\det(S^*|_{K_{B^n}}) = \prod_{i=1}^m \overline{\mu_i}^n$. -/
theorem det_modelBackwardShift_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    LinearMap.det
        (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap =
      ∏ i : Fin m, (starRingEnd ℂ (μ i)) ^ n := by
  let b := modelSpaceRepeatTupleBasis hμ_ball hμ_inj n
  let bFin : Module.Basis (Fin (m * n)) ℂ
      (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) := b.reindex finProdFinEquiv
  let T := (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap
  let M := LinearMap.toMatrix bFin bFin T
  rw [← LinearMap.det_toMatrix bFin T]
  have hM_col (p : Fin m × Fin n) :
      T (b p) =
        (if h : 0 < p.2.val then b (p.1, ⟨p.2.val - 1, by omega⟩) else 0) +
          (starRingEnd ℂ (μ p.1)) • b p := by
    rcases p with ⟨i, ⟨r, hr⟩⟩
    apply Subtype.ext
    change hardyBackwardShift (b (i, ⟨r, hr⟩) : HardySpace) = _
    dsimp only [b]
    rw [coe_modelSpaceRepeatTupleBasis]
    cases r with
    | zero =>
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add, SetLike.val_smul,
        coe_modelSpaceRepeatTupleBasis]
      exact hardyBackwardShift_genSzegoKernel_zero ⟨μ i, hμ_ball i⟩
    | succ r' =>
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel, Submodule.coe_add,
        SetLike.val_smul, coe_modelSpaceRepeatTupleBasis]
      exact hardyBackwardShift_genSzegoKernel_succ ⟨μ i, hμ_ball i⟩ r'
  have hM_entry (a c : Fin (m * n)) :
      M a c =
        (if h : 0 < (finProdFinEquiv.symm c).2.val then
          if finProdFinEquiv.symm a =
              ((finProdFinEquiv.symm c).1, ⟨(finProdFinEquiv.symm c).2.val - 1, by omega⟩)
          then 1 else 0
        else 0) +
        (if a = c then starRingEnd ℂ (μ (finProdFinEquiv.symm c).1) else 0) := by
    dsimp only [M, bFin]
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, hM_col, map_add, map_smul,
      add_apply, smul_apply, smul_eq_mul]
    congr 1
    · split_ifs with hpos heq
      · rw [show b ((finProdFinEquiv.symm c).1, ⟨(finProdFinEquiv.symm c).2.val - 1, by omega⟩) =
            (b.reindex finProdFinEquiv) a by rw [Module.Basis.reindex_apply, heq],
          Module.Basis.repr_self, Finsupp.single_eq_same]
      · rw [show b ((finProdFinEquiv.symm c).1, ⟨(finProdFinEquiv.symm c).2.val - 1, by omega⟩) =
            (b.reindex finProdFinEquiv) (finProdFinEquiv ((finProdFinEquiv.symm c).1,
              ⟨(finProdFinEquiv.symm c).2.val - 1, by omega⟩)) by simp,
          Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right]
        intro h; exact heq (by rw [h, finProdFinEquiv.symm_apply_apply])
      · simp
    · rw [show b (finProdFinEquiv.symm c) = (b.reindex finProdFinEquiv) c by simp,
        Module.Basis.repr_self, Finsupp.single_apply]
      by_cases hac : a = c
      · subst hac; simp
      · rw [ite_eq_right hac, ite_eq_right hac, mul_zero]
  have hupper : M.BlockTriangular id := by
    intro a c hca
    dsimp only [id] at hca
    rw [hM_entry a c, ite_eq_right (ne_of_gt hca), add_zero]
    split_ifs with hpos heq
    · exfalso
      let p := finProdFinEquiv.symm c
      have hp2 : 0 < p.2.val := hpos
      have hlt : finProdFinEquiv (p.1, ⟨p.2.val - 1, by omega⟩) < c := by
        rw [Fin.lt_def]
        have hc_eq : (finProdFinEquiv p).val = c.val :=
          congrArg Fin.val (finProdFinEquiv.apply_symm_apply c)
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk] at hc_eq ⊢
        omega
      have ha_eq : a = finProdFinEquiv (p.1, ⟨p.2.val - 1, by omega⟩) :=
        finProdFinEquiv.symm.injective (by simpa [p] using heq)
      exact absurd (ha_eq ▸ hlt) (not_lt_of_gt hca)
    · rfl
    · rfl
  rw [Matrix.det_of_isUpperTriangular hupper]
  have hdiag (c : Fin (m * n)) : M c c = starRingEnd ℂ (μ (finProdFinEquiv.symm c).1) := by
    rw [hM_entry c c, ite_eq_left rfl]
    split_ifs with hpos heq
    · exfalso; have h2 := congrArg (fun p : Fin m × Fin n ↦ p.2.val) heq; dsimp only at h2; omega
    · rw [zero_add]
    · rw [zero_add]
  simp_rw [hdiag]
  calc ∏ c : Fin (m * n), starRingEnd ℂ (μ (finProdFinEquiv.symm c).1)
      = ∏ p : Fin m × Fin n, starRingEnd ℂ (μ p.1) :=
        Fintype.prod_equiv finProdFinEquiv.symm _ _ fun _ ↦ rfl
    _ = ∏ i : Fin m, ∏ _ : Fin n, starRingEnd ℂ (μ i) := Fintype.prod_prod_type _
    _ = ∏ i : Fin m, (starRingEnd ℂ (μ i)) ^ n := by simp [Finset.prod_const]

/-- Modulus of the determinant of the compressed backward shift on $K_{B^n}$:
$\|\det(S^*|_{K_{B^n}})\| = \prod_{i=1}^m \|\mu_i\|^n$. -/
theorem norm_det_modelBackwardShift_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ) :
    ‖LinearMap.det
        (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap‖ =
      ∏ i : Fin m, ‖μ i‖ ^ n := by
  rw [det_modelBackwardShift_repeatTuple hμ_ball hμ_inj, norm_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [norm_pow, Complex.norm_conj]

private lemma isUnit_toLinearMap_modelBackwardShift {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) :
    IsUnit
      (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap := by
  have : Module.Finite ℂ (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) :=
    Module.Finite.of_basis (modelSpaceRepeatTupleBasis hμ_ball hμ_inj n)
  refine (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ?_)
  rw [det_modelBackwardShift_repeatTuple hμ_ball hμ_inj]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦
    pow_ne_zero n ((map_ne_zero (starRingEnd ℂ)).mpr (hμ_ne i))

/-- When all distinct poles $\mu_i \in B(0, 1)$ are nonzero, the compressed backward shift
$S^*|_{K_{B^n}}$ is a continuous linear automorphism of $K_{B^n}$. -/
def modelBackwardShiftEquiv {m : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) (n : ℕ) :
    modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) ≃L[ℂ]
      modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) := by
  have : FiniteDimensional ℂ (modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) :=
    Module.Finite.of_basis (modelSpaceRepeatTupleBasis hμ_ball hμ_inj n)
  let u := (isUnit_toLinearMap_modelBackwardShift (n := n) hμ_ball hμ_inj hμ_ne).unit
  have hu : (u : _ →ₗ[ℂ] _) =
      (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap :=
    (isUnit_toLinearMap_modelBackwardShift (n := n) hμ_ball hμ_inj hμ_ne).unit_spec
  exact (LinearEquiv.ofLinearMap
    (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)).toLinearMap
    ((u⁻¹ : _ˣ) : _ →ₗ[ℂ] _)
    (by rw [← hu]; exact u.mul_inv)
    (by rw [← hu]; exact u.inv_mul)).toContinuousLinearEquiv

/-- Evaluating `TauCeti.modelBackwardShiftEquiv` applies `TauCeti.modelBackwardShift`. -/
@[simp]
theorem modelBackwardShiftEquiv_apply {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0)
    (x : modelSpace (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) :
    modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n x =
      modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n) x :=
  (rfl)

/-- When all distinct poles $\mu_i \in B(0, 1)$ are nonzero, `TauCeti.modelBackwardShift` is a
unit in the bounded operator algebra of $K_{B^n}$. -/
theorem isUnit_modelBackwardShift_repeatTuple {m n : ℕ} {μ : Fin m → ℂ}
    (hμ_ball : ∀ i, μ i ∈ Metric.ball (0 : ℂ) 1) (hμ_inj : Function.Injective μ)
    (hμ_ne : ∀ i, μ i ≠ 0) :
    IsUnit (modelBackwardShift (repeatTuple μ n) (repeatTuple_mem_ball hμ_ball n)) := by
  let e := modelBackwardShiftEquiv hμ_ball hμ_inj hμ_ne n
  refine ⟨⟨e.toContinuousLinearMap, e.symm.toContinuousLinearMap, ?_, ?_⟩, ?_⟩
  · exact ContinuousLinearMap.ext fun x ↦ e.apply_symm_apply x
  · exact ContinuousLinearMap.ext fun x ↦ e.symm_apply_apply x
  · exact ContinuousLinearMap.ext fun x ↦ rfl

end RepeatedPoles

end TauCeti
