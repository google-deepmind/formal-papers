/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import PaperLib.Analysis.DiscreteHardySpace.Atoms
public import TauCeti.Analysis.PDE.GreenFunction.HalfSpace

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.IteratedFDeriv
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.PDE.PoissonIntegral.HalfSpace
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Uniform `H^p(ℤ^n)` Bounds for Discrete Atoms and Atomic Series Convergence

Establishes under standard Lean axioms:

1. **Continuous Poisson kernel bridge**: `PaperLib.contPoissonKernel`, its identification with
   `TauCeti.halfSpacePoissonKernel` on `ℝ^{n+1}`, unit integral, harmonicity away from the origin,
   and uniform higher-order derivative bounds
   `‖D^k_x P_t(x)‖ ≤ C(n, k) ‖x‖^{-(n + k)}` for all `t > 0` and `x ≠ 0`.
2. **Uniform `H^p(ℤ^n)` atom bound** (`exists_discreteHardyEQuasinorm_le_of_isDiscreteAtom`):
   for every `n ≥ 1` and `0 < p ≤ 1`, every discrete `(p, ∞, d_p)`-atom `a` on `ℤ^n` satisfies
   `discreteHardyEQuasinorm p a ≤ ENNReal.ofReal A(n, p)`.
3. **Atomic series convergence in `H^p(ℤ^n)`**
   (`PaperLib.tendsto_discreteHardyEQuasinorm_of_atomic_series`): any pointwise convergent series
   `b = ∑' k, lam k • a k` of discrete `(p, ∞, d_p)`-atoms with `∑' k, ‖lam k‖ₑ ^ p < ⊤`
   converges to `b` in `discreteHardyEQuasinorm p`.

## References

* S. Boza and M. J. Carro, *Hardy spaces on `ℤ^N`*, Proc. Roy. Soc. Edinburgh Sect. A 132(1)
  (2002), 25–43, Section 3.
* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press (1993), Chapter III, §2.
-/

public section

open Filter Finset InnerProductSpace MeasureTheory Metric Set
open scoped BigOperators ENNReal Nat RealInnerProductSpace Topology

namespace PaperLib

/-! ### 1. Continuous Poisson Kernel Bridge and Higher-Order Harmonic Derivative Bounds -/

section ContPoissonKernel

/-- Continuous Poisson kernel `P_t(x) = C_n * t / (t^2 + ‖x‖^2)^((n + 1)/2)` on `ℝ^n`. -/
noncomputable def contPoissonKernel (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  discretePoissonConst n * (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2))

/-- Unfolding formula for `contPoissonKernel`. -/
theorem contPoissonKernel_def (n : ℕ) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonKernel n t x =
      discretePoissonConst n * (t / (t ^ 2 + ‖x‖ ^ 2) ^ (((n : ℝ) + 1) / 2)) := by
  unfold contPoissonKernel
  rfl

theorem contPoissonKernel_nonneg (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ contPoissonKernel n t x := by
  rw [contPoissonKernel_def]
  have hc : 0 ≤ discretePoissonConst n := (discretePoissonConst_pos n).le
  positivity

/-- On nonzero lattice vectors, `contPoissonKernel` agrees with `discretePoissonKernel`. -/
theorem contPoissonKernel_latticeToEuclid {n : ℕ} (t : ℝ) {j : Fin n → ℤ} (hj : j ≠ 0) :
    contPoissonKernel n t (latticeToEuclid j) = discretePoissonKernel n t j := by
  simp [contPoissonKernel_def, discretePoissonKernel_def, hj, ← latticeNorm_eq_norm_latticeToEuclid]

/-- Embedding `(x, t) ↦ (x₀, …, x_{n-1}, t)` from `ℝ^n × ℝ` into `ℝ^{n+1}`. -/
noncomputable def euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.snoc (fun i ↦ x.ofLp i) t)

/-- Projection onto the first `n` coordinates from `ℝ^{n+1}` to `ℝ^n`. -/
noncomputable def euclidInit {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp i.castSucc)

/-- The last standard unit vector `e_n ∈ ℝ^{n+1}`. -/
noncomputable def euclidLastUnit (n : ℕ) :
    {w : EuclideanSpace ℝ (Fin (n + 1)) // ‖w‖ = 1} :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by simp⟩

/-- Continuous linear map embedding `ℝ^n` into the horizontal hyperplane of `ℝ^{n+1}`. -/
noncomputable def euclidHorizCLM (n : ℕ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.toContinuousLinearMap.comp <|
    (ContinuousLinearMap.pi fun i : Fin (n + 1) ↦
      Fin.lastCases 0 (fun j : Fin n ↦ ContinuousLinearMap.proj j) i).comp
      (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

theorem euclidSnoc_apply_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) (j : Fin n) :
    (euclidSnoc x t).ofLp j.castSucc = x.ofLp j := by
  simp [euclidSnoc]

theorem euclidSnoc_apply_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (euclidSnoc x t).ofLp (Fin.last n) = t := by
  simp [euclidSnoc]

theorem euclidInit_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    (euclidInit z).ofLp j = z.ofLp j.castSucc := by
  simp [euclidInit]

@[simp]
theorem euclidInit_euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidInit (euclidSnoc x t) = x := by
  ext j; simp [euclidInit_apply, euclidSnoc_apply_castSucc]

theorem euclidHorizCLM_apply_castSucc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (euclidHorizCLM n x).ofLp j.castSucc = x.ofLp j := by
  simp [euclidHorizCLM, Fin.lastCases_castSucc]

theorem euclidHorizCLM_apply_last {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (euclidHorizCLM n x).ofLp (Fin.last n) = 0 := by
  simp [euclidHorizCLM, Fin.lastCases_last]

theorem norm_euclidHorizCLM {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖euclidHorizCLM n x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [euclidHorizCLM_apply_castSucc, euclidHorizCLM_apply_last]

private lemma opNorm_euclidHorizCLM_le (n : ℕ) : ‖euclidHorizCLM n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [norm_euclidHorizCLM]

theorem euclidSnoc_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    euclidSnoc x t =
      euclidHorizCLM n x + t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))) := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simp [euclidSnoc, euclidHorizCLM_apply_last, euclidLastUnit]
  · simp [euclidSnoc, euclidHorizCLM_apply_castSucc, euclidLastUnit,
      EuclideanSpace.single, Fin.castSucc_ne_last]

theorem norm_sq_euclidSnoc {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    ‖euclidSnoc x t‖ ^ 2 = ‖x‖ ^ 2 + t ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [euclidSnoc, Real.norm_eq_abs]

theorem norm_sq_eq_euclidInit_add_last {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖z‖ ^ 2 = ‖euclidInit z‖ ^ 2 + (z.ofLp (Fin.last n)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
  simp [euclidInit, Real.norm_eq_abs]

theorem inner_euclidLastUnit {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪(euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1))), z⟫_ℝ = z.ofLp (Fin.last n) := by
  simp [euclidLastUnit, EuclideanSpace.inner_single_left]

/-- Exact identification `discretePoissonConst n = 2 / ((n + 1) * ω_{n+1})`. -/
theorem discretePoissonConst_eq_two_div_mul_volume_unitBall (n : ℕ) :
    discretePoissonConst n =
      2 / (((n + 1 : ℕ) : ℝ) *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  rw [discretePoissonConst_def, TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin]
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  have hgam := Real.Gamma_add_one hpos.ne'
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hgp : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcast : (((n + 1 : ℕ) : ℝ) / 2) = ((n : ℝ) + 1) / 2 := by push_cast; ring
  rw [hcast] at hgam ⊢
  rw [hgam]
  field_simp [hpi, hgp]
  push_cast
  ring

/-- Identification of `contPoissonKernel` with `TauCeti.halfSpacePoissonKernel` on `ℝ^{n+1}`. -/
theorem contPoissonKernel_eq_halfSpacePoissonKernel (n : ℕ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    contPoissonKernel n (z.ofLp (Fin.last n)) (euclidInit z) =
      TauCeti.halfSpacePoissonKernel (n + 1) (euclidLastUnit n) z 0 := by
  rw [contPoissonKernel_def, TauCeti.halfSpacePoissonKernel_def,
    discretePoissonConst_eq_two_div_mul_volume_unitBall, inner_euclidLastUnit, zero_sub, norm_neg]
  have hnorm : (z.ofLp (Fin.last n)) ^ 2 + ‖euclidInit z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [norm_sq_eq_euclidInit_add_last]; ring
  rw [hnorm, ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z),
    show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_neg (norm_nonneg z), div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- The space-time Poisson kernel `z ↦ P_{z_n}(z₀, …, z_{n-1})` is harmonic at every `z ≠ 0`. -/
theorem harmonicAt_contPoissonKernel_snoc (n : ℕ) {z : EuclideanSpace ℝ (Fin (n + 1))}
    (hz : z ≠ 0) :
    HarmonicAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
      contPoissonKernel n (w.ofLp (Fin.last n)) (euclidInit w)) z := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin (n + 1)) ↦
      contPoissonKernel n (w.ofLp (Fin.last n)) (euclidInit w)) =
      fun w ↦ TauCeti.halfSpacePoissonKernel (n + 1) (euclidLastUnit n) w 0 :=
    funext (contPoissonKernel_eq_halfSpacePoissonKernel n)
  rw [hfun]
  exact TauCeti.harmonicAt_halfSpacePoissonKernel_left (euclidLastUnit n)
    (inner_zero_right _) hz

/-- Scaling identity `P_t(x) = C_n * t^{-n} * (1 + ‖t⁻¹ • x‖^2)^(-(n + 1)/2)` for `t > 0`. -/
theorem contPoissonKernel_eq_rpow_one_add (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    contPoissonKernel n t x =
      discretePoissonConst n * (t : ℝ) ^ (-(n : ℝ)) *
        (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by
  rw [contPoissonKernel_def]
  have hnorm : t ^ 2 + ‖x‖ ^ 2 = t ^ 2 * (1 + ‖t⁻¹ • x‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, mul_pow, inv_pow]
    field_simp [ht.ne']
  rw [hnorm, Real.mul_rpow (sq_nonneg t) (by positivity),
    ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le,
    show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 by push_cast; ring,
    div_eq_mul_inv, mul_inv, ← Real.rpow_neg (by positivity : 0 ≤ 1 + ‖t⁻¹ • x‖ ^ 2),
    ← Real.rpow_neg ht.le]
  have htpow : t * t ^ (-((n : ℝ) + 1)) = t ^ (-(n : ℝ)) := by
    calc
      t * t ^ (-((n : ℝ) + 1)) = t ^ (1 : ℝ) * t ^ (-((n : ℝ) + 1)) := by rw [Real.rpow_one]
      _ = t ^ ((1 : ℝ) + -((n : ℝ) + 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ (-(n : ℝ)) := by congr 1; ring
  calc
    discretePoissonConst n * (t * (t ^ (-((n : ℝ) + 1)) *
        (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2))))
      = discretePoissonConst n * (t * t ^ (-((n : ℝ) + 1))) *
          (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by ring
    _ = discretePoissonConst n * t ^ (-(n : ℝ)) *
          (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) := by rw [htpow]

/-- The continuous Poisson kernel `P_t` is integrable on `ℝ^n` for every `t > 0`. -/
theorem integrable_contPoissonKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    Integrable (contPoissonKernel n t) := by
  have heq : contPoissonKernel n t = fun x ↦
      discretePoissonConst n * t ^ (-(n : ℝ)) *
        (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-(((n : ℝ) + 1) / 2)) :=
    funext (contPoissonKernel_eq_rpow_one_add n ht)
  rw [heq]
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hint := integrable_rpow_neg_one_add_norm_sq
    (E := EuclideanSpace ℝ (Fin n)) (μ := volume) (r := (n : ℝ) + 1) hr
  have hneg : -(((n : ℝ) + 1) / 2) = -((n : ℝ) + 1) / 2 := by ring
  rw [hneg]
  exact (hint.comp_smul (inv_ne_zero ht.ne')).const_mul _

/-- The continuous Poisson kernel `P_t` has unit integral `∫ x, P_t(x) = 1` for every `t > 0`. -/
theorem integral_contPoissonKernel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin n), contPoissonKernel n t x = 1 := by
  have heq : contPoissonKernel n t = fun x ↦
      discretePoissonConst n * t ^ (-(n : ℝ)) *
        (1 + ‖t⁻¹ • x‖ ^ 2) ^ (-((n : ℝ) + 1) / 2) := by
    funext x
    rw [contPoissonKernel_eq_rpow_one_add n ht x]
    congr 2; ring
  rw [heq, integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg (μ := volume)
      (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖y‖ ^ 2) ^ (-((n : ℝ) + 1) / 2)) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul]
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < (n : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  rw [TauCeti.integral_rpow_neg_one_add_norm_sq hr, finrank_euclideanSpace_fin,
    show ((n : ℝ) + 1 - (n : ℝ)) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq,
    discretePoissonConst_def]
  have hpi : Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ ((n : ℝ) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; ring
  have htp : t ^ (-(n : ℝ)) * t ^ n = 1 := by
    rw [← Real.rpow_natCast t n, ← Real.rpow_add ht, neg_add_cancel, Real.rpow_zero]
  have hgp : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpi1 : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsq : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hpi]
  calc
    Real.Gamma (((n : ℝ) + 1) / 2) / (Real.pi ^ ((n : ℝ) / 2) * √Real.pi) * t ^ (-(n : ℝ)) *
        (t ^ n * (Real.pi ^ ((n : ℝ) / 2) * √Real.pi / Real.Gamma (((n : ℝ) + 1) / 2)))
      = (t ^ (-(n : ℝ)) * t ^ n) *
          (Real.Gamma (((n : ℝ) + 1) / 2) / (Real.pi ^ ((n : ℝ) / 2) * √Real.pi) *
            (Real.pi ^ ((n : ℝ) / 2) * √Real.pi / Real.Gamma (((n : ℝ) + 1) / 2))) := by ring
    _ = 1 := by rw [htp]; field_simp [hgp, hpi1, hsq]

/-- Uniform higher-order spatial derivative estimate for the continuous Poisson kernel:
for every `n, k : ℕ`, there exists `C > 0` such that for all `t > 0` and all `x ≠ 0` in `ℝ^n`,
`‖D^k_x P_t(x)‖ ≤ C * ‖x‖ ^ (-(n : ℝ) - k)`. -/
theorem exists_norm_iteratedFDeriv_contPoissonKernel_le (n k : ℕ) :
    ∃ C > (0 : ℝ), ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      ContDiffAt ℝ k (contPoissonKernel n t) x ∧
      ‖iteratedFDeriv ℝ k (contPoissonKernel n t) x‖ ≤ C * ‖x‖ ^ (-(n : ℝ) - (k : ℝ)) := by
  let K : ℝ := (2 ^ (n + 2) * (n + 1 : ℕ) * k * 2) ^ k *
    (discretePoissonConst n * (2 : ℝ) ^ n) + 1
  have hK_pos : 0 < K := by
    have hc := discretePoissonConst_pos n
    positivity
  refine ⟨K, hK_pos, fun t ht x hx ↦ ?_⟩
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let z₀ : EuclideanSpace ℝ (Fin (n + 1)) := euclidSnoc x t
  let R : ℝ := ‖x‖ / 2
  have hR_pos : 0 < R := half_pos hx_pos
  let u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun w ↦ contPoissonKernel n (w.ofLp (Fin.last n)) (euclidInit w)
  have hball_norm : ∀ w ∈ ball z₀ R, ‖x‖ / 2 ≤ ‖w‖ := by
    intro w hw
    have hdist : ‖z₀ - w‖ < R := by simpa [dist_eq_norm, norm_sub_rev] using mem_ball.mp hw
    have hz0 : ‖x‖ ≤ ‖z₀‖ := by
      rw [← sq_le_sq₀ (norm_nonneg x) (norm_nonneg z₀), norm_sq_euclidSnoc]
      linarith [sq_nonneg t]
    have htri : ‖z₀‖ ≤ ‖w‖ + ‖z₀ - w‖ := by
      simpa [sub_add_cancel] using norm_add_le w (z₀ - w)
    dsimp only [R] at hdist
    linarith
  have hharm : HarmonicOnNhd u (ball z₀ R) := fun w hw ↦
    harmonicAt_contPoissonKernel_snoc n (norm_pos_iff.mp (hR_pos.trans_le (hball_norm w hw)))
  have hM_bound : ∀ w ∈ ball z₀ R, ‖u w‖ ≤ discretePoissonConst n * (‖x‖ / 2) ^ (-(n : ℝ)) := by
    intro w hw
    have hw_ge : ‖x‖ / 2 ≤ ‖w‖ := hball_norm w hw
    have hw_pos : 0 < ‖w‖ := hR_pos.trans_le hw_ge
    have hwnorm : (w.ofLp (Fin.last n)) ^ 2 + ‖euclidInit w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [norm_sq_eq_euclidInit_add_last]; ring
    have hlast_le : |w.ofLp (Fin.last n)| ≤ ‖w‖ := by
      have hsq : (w.ofLp (Fin.last n)) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [← hwnorm]; linarith [sq_nonneg ‖euclidInit w‖]
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg w)] using Real.sqrt_le_sqrt hsq
    rw [Real.norm_eq_abs]
    change |contPoissonKernel n (w.ofLp (Fin.last n)) (euclidInit w)| ≤ _
    rw [contPoissonKernel_def, hwnorm, abs_mul, abs_of_pos (discretePoissonConst_pos n),
      abs_div, abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
    have hpow : (‖w‖ ^ 2) ^ (((n : ℝ) + 1) / 2) = ‖w‖ ^ ((n : ℝ) + 1) := by
      rw [← Real.rpow_natCast ‖w‖ 2, ← Real.rpow_mul hw_pos.le]
      congr 1; push_cast; ring
    rw [hpow]
    have hdiv : |w.ofLp (Fin.last n)| / ‖w‖ ^ ((n : ℝ) + 1) ≤ ‖w‖ ^ (-(n : ℝ)) := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hw_pos _)]
      calc
        |w.ofLp (Fin.last n)| ≤ ‖w‖ := hlast_le
        _ = ‖w‖ ^ (-(n : ℝ)) * ‖w‖ ^ ((n : ℝ) + 1) := by
          rw [← Real.rpow_add hw_pos, show -(n : ℝ) + ((n : ℝ) + 1) = 1 by ring, Real.rpow_one]
    have hmono : ‖w‖ ^ (-(n : ℝ)) ≤ (‖x‖ / 2) ^ (-(n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hR_pos hw_ge (neg_nonpos.mpr (Nat.cast_nonneg n))
    exact mul_le_mul_of_nonneg_left (hdiv.trans hmono) (discretePoissonConst_pos n).le
  have hu_cd : ContDiffAt ℝ k u z₀ :=
    (HarmonicAt.analyticAt (hharm z₀ (mem_ball_self hR_pos))).contDiffAt
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    t • (euclidLastUnit n : EuclideanSpace ℝ (Fin (n + 1)))
  have hz0_eq : euclidHorizCLM n x + v = z₀ := (euclidSnoc_eq x t).symm
  have hu_cd' : ContDiffAt ℝ k u (euclidHorizCLM n x + v) := by rwa [hz0_eq]
  have hcomp_eq : contPoissonKernel n t =
      fun y ↦ u (euclidHorizCLM n y + v) := by
    funext y
    dsimp only [u, v]
    rw [← euclidSnoc_eq]
    have hinit : euclidInit (euclidSnoc y t) = y := by ext i; simp [euclidInit, euclidSnoc]
    have hlast : (euclidSnoc y t).ofLp (Fin.last n) = t := by simp [euclidSnoc]
    rw [hinit, hlast]
  have hcd_x : ContDiffAt ℝ k (contPoissonKernel n t) x := by
    rw [hcomp_eq]
    exact ContDiffAt.comp (g := u) x hu_cd'
      (((euclidHorizCLM n).contDiff.contDiffAt).add contDiffAt_const)
  refine ⟨hcd_x, ?_⟩
  have hiter_u := hharm.norm_iteratedFDeriv_le_of_norm_le hM_bound hR_pos k
  rw [finrank_euclideanSpace_fin] at hiter_u
  have hshift_eq : (fun y ↦ u (euclidHorizCLM n y + v)) =
      (fun w ↦ u (w + v)) ∘ euclidHorizCLM n := rfl
  have hderiv_le : ‖iteratedFDeriv ℝ k (contPoissonKernel n t) x‖ ≤
      ‖iteratedFDeriv ℝ k u z₀‖ := by
    rw [hcomp_eq, hshift_eq]
    let s : Set (EuclideanSpace ℝ (Fin (n + 1))) := ball (euclidHorizCLM n x) R
    have hs_open : IsOpen s := isOpen_ball
    have hs_pre_open : IsOpen (euclidHorizCLM n ⁻¹' s) :=
      hs_open.preimage (euclidHorizCLM n).continuous
    have hx_mem : x ∈ euclidHorizCLM n ⁻¹' s := by
      simp [s, mem_ball_self hR_pos]
    have hv_cdOn : ContDiffOn ℝ k (fun w ↦ u (w + v)) s := by
      intro w hw
      have hwv : w + v ∈ ball z₀ R := by
        rw [mem_ball, dist_eq_norm, ← hz0_eq, add_sub_add_right_eq_sub]
        simpa [s, mem_ball, dist_eq_norm] using hw
      exact (ContDiffAt.comp (g := u) w (HarmonicAt.analyticAt (hharm (w + v) hwv)).contDiffAt
        (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
    have hcomp_deriv : iteratedFDeriv ℝ k ((fun w ↦ u (w + v)) ∘ euclidHorizCLM n) x =
        (iteratedFDeriv ℝ k (fun w ↦ u (w + v)) (euclidHorizCLM n x)).compContinuousLinearMap
          (fun _ ↦ euclidHorizCLM n) := by
      rw [← iteratedFDerivWithin_of_isOpen k hs_pre_open hx_mem,
        ← iteratedFDerivWithin_of_isOpen k hs_open hx_mem]
      exact (euclidHorizCLM n).iteratedFDerivWithin_comp_right hv_cdOn
        hs_open.uniqueDiffOn hs_pre_open.uniqueDiffOn hx_mem le_rfl
    rw [hcomp_deriv]
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ k (fun w ↦ u (w + v)) (euclidHorizCLM n x)) (fun _ ↦ euclidHorizCLM n)
    have h2 : (∏ _i : Fin k, ‖euclidHorizCLM n‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) (opNorm_euclidHorizCLM_le n)
    have h3 : iteratedFDeriv ℝ k (fun w ↦ u (w + v)) (euclidHorizCLM n x) =
        iteratedFDeriv ℝ k u z₀ := by
      simpa [hz0_eq] using iteratedFDeriv_comp_add_right (f := u) k v (euclidHorizCLM n x)
    rw [h3] at h1 ⊢
    exact h1.trans (mul_le_of_le_one_right (norm_nonneg _) h2)
  refine hderiv_le.trans (hiter_u.trans ?_)
  have h2pow : (‖x‖ / 2) ^ (-(n : ℝ)) = (2 : ℝ) ^ n * ‖x‖ ^ (-(n : ℝ)) := by
    rw [div_eq_mul_inv, Real.mul_rpow hx_pos.le (by norm_num),
      ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
      show (-1 : ℝ) * -(n : ℝ) = (n : ℝ) by ring, Real.rpow_natCast, mul_comm]
  have hR_simp : (2 ^ (n + 1 + 1) * ↑(n + 1) * ↑k / R) ^ k =
      (2 ^ (n + 2) * ↑(n + 1) * ↑k * 2) ^ k * ‖x‖ ^ (-(k : ℝ)) := by
    rw [show 2 ^ (n + 1 + 1) * ↑(n + 1) * ↑k / R =
        (2 ^ (n + 2) * ↑(n + 1) * ↑k * 2) * ‖x‖⁻¹ by dsimp only [R]; ring,
      mul_pow, inv_pow, ← Real.rpow_natCast ‖x‖ k, ← Real.rpow_neg hx_pos.le]
  rw [hR_simp, h2pow]
  have hmul : ‖x‖ ^ (-(k : ℝ)) * ‖x‖ ^ (-(n : ℝ)) = ‖x‖ ^ (-(n : ℝ) - (k : ℝ)) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have hrew : (2 ^ (n + 2) * ↑(n + 1) * ↑k * 2) ^ k * ‖x‖ ^ (-(k : ℝ)) *
      (discretePoissonConst n * ((2 : ℝ) ^ n * ‖x‖ ^ (-(n : ℝ)))) =
      ((2 ^ (n + 2) * ↑(n + 1) * ↑k * 2) ^ k * (discretePoissonConst n * (2 : ℝ) ^ n)) *
        ‖x‖ ^ (-(n : ℝ) - (k : ℝ)) := by
    rw [← hmul]; ring
  rw [hrew]
  have hK_ge :
      (2 ^ (n + 2) * ↑(n + 1) * ↑k * 2) ^ k * (discretePoissonConst n * (2 : ℝ) ^ n) ≤ K := by
    dsimp only [K]; linarith
  exact mul_le_mul_of_nonneg_right hK_ge (Real.rpow_nonneg hx_pos.le _)

end ContPoissonKernel

/-! ### 2. Polynomiality of Multilinear Diagonal Forms and Far-Field Taylor Estimate -/

section AtomFarField

/-- The diagonal evaluation `i ↦ L(k₀ - i, …, k₀ - i)` of an `r`-linear map on `ℝ^n` is a
complex lattice polynomial of degree at most `r`. -/
private lemma isLatticePolyOfDeg_multilinear_diag {n r : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin r ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (k₀ : Fin n → ℤ) :
    IsLatticePolyOfDeg r (fun i : Fin n → ℤ ↦ (L (fun _ ↦ latticeToEuclid (k₀ - i)) : ℂ)) := by
  have hexpand : ∀ i : Fin n → ℤ,
      L (fun _ ↦ latticeToEuclid (k₀ - i)) =
        ∑ f : Fin r → Fin n,
          (∏ a : Fin r, ((k₀ (f a) - i (f a) : ℤ) : ℝ)) *
            L (fun a ↦ EuclideanSpace.single (f a) 1) := by
    intro i
    have hv : latticeToEuclid (k₀ - i) =
        ∑ l : Fin n, ((k₀ l - i l : ℤ) : ℝ) • EuclideanSpace.single l (1 : ℝ) := by
      ext l
      simp [EuclideanSpace.single, Pi.single_apply, Finset.sum_apply]
    conv_lhs =>
      arg 2
      ext _
      rw [hv]
    rw [show (L fun _ ↦ ∑ l : Fin n, ((k₀ l - i l : ℤ) : ℝ) • EuclideanSpace.single l (1 : ℝ)) =
        L.toMultilinearMap fun _ ↦
          ∑ l : Fin n, ((k₀ l - i l : ℤ) : ℝ) • EuclideanSpace.single l (1 : ℝ) from rfl,
      L.toMultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    simpa [smul_eq_mul] using
      L.toMultilinearMap.map_smul_univ (fun a : Fin r ↦ ((k₀ (f a) - i (f a) : ℤ) : ℝ))
        (fun a : Fin r ↦ EuclideanSpace.single (f a) (1 : ℝ))
  have hcast : (fun i : Fin n → ℤ ↦ (L (fun _ ↦ latticeToEuclid (k₀ - i)) : ℂ)) =
      fun i ↦ ∑ f : Fin r → Fin n,
        (L (fun a ↦ EuclideanSpace.single (f a) 1) : ℂ) *
          ∏ a : Fin r, (((k₀ (f a) : ℂ) - (i (f a) : ℂ))) := by
    funext i
    rw [hexpand i]
    push_cast
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [mul_comm]
  rw [hcast]
  refine isLatticePolyOfDeg_sum (Finset.univ : Finset (Fin r → Fin n)) fun f _ ↦ ?_
  refine IsLatticePolyOfDeg.smul _ ?_
  have hprod : ∀ (s : Finset (Fin r)),
      IsLatticePolyOfDeg s.card
        (fun i : Fin n → ℤ ↦ ∏ a ∈ s, ((k₀ (f a) : ℂ) - (i (f a) : ℂ))) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using IsLatticePolyOfDeg.const (1 : ℂ)
    | @insert a s ha ih =>
      rw [Finset.card_insert_of_notMem ha]
      have hfun : (fun i : Fin n → ℤ ↦ ∏ b ∈ insert a s, ((k₀ (f b) : ℂ) - (i (f b) : ℂ))) =
          fun i ↦ ((k₀ (f a) : ℂ) - (i (f a) : ℂ)) *
            ∏ b ∈ s, ((k₀ (f b) : ℂ) - (i (f b) : ℂ)) := by
        funext i; rw [Finset.prod_insert ha]
      rw [hfun, add_comm]
      have hlin : IsLatticePolyOfDeg 1 (fun i : Fin n → ℤ ↦ (k₀ (f a) : ℂ) - (i (f a) : ℂ)) :=
        isLatticePolyOfDeg_sub
          (isLatticePolyOfDeg_mono (Nat.zero_le 1) (IsLatticePolyOfDeg.const _))
          (IsLatticePolyOfDeg.coord (f a) le_rfl)
      exact IsLatticePolyOfDeg.mul le_rfl hlin ih
  simpa using hprod Finset.univ

/-- Far-field Taylor cancellation bound for any discrete `(p, ∞, d_p)`-atom. -/
private lemma farField_discretePoissonMaximal_le (n : ℕ) (p : ℝ) :
    ∃ C > (0 : ℝ), ∀ {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ},
      IsDiscreteAtom p k₀ m a →
      ∀ j : Fin n → ℤ, 2 * √(n : ℝ) * (m : ℝ) < latticeNorm (j - k₀) →
        discretePoissonMaximalENorm a j ≤
          ENNReal.ofReal (C * (m : ℝ) ^ (discreteAtomOrder n p + 1) *
            ((discreteSymmCube k₀ m).card : ℝ) ^ (1 - 1 / p) *
            latticeNorm (j - k₀) ^ (-(n : ℝ) - ((discreteAtomOrder n p + 1 : ℕ) : ℝ))) := by
  let d : ℕ := discreteAtomOrder n p
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_norm_iteratedFDeriv_contPoissonKernel_le n (d + 1)
  let C : ℝ := C₀ * (2 : ℝ) ^ ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * (√(n : ℝ)) ^ (d + 1) / ((d + 1)! : ℝ)
  refine ⟨C + 1, by
    have hfac : (0 : ℝ) < ((d + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    have : 0 ≤ C := by positivity
    linarith, fun {k₀ m a} ha j hj ↦ ?_⟩
  let Q := discreteSymmCube k₀ m
  let y : EuclideanSpace ℝ (Fin n) := latticeToEuclid (j - k₀)
  have hy_norm : ‖y‖ = latticeNorm (j - k₀) := (latticeNorm_eq_norm_latticeToEuclid (j - k₀)).symm
  have hy_pos : 0 < ‖y‖ := by rw [hy_norm]; exact lt_of_le_of_lt (by positivity) hj
  have hl1 : ∑ i ∈ Q, ‖a i‖ ≤ (Q.card : ℝ) ^ (1 - 1 / p) := by
    have hts := ha.tsum_norm_rpow_le zero_lt_one
    rw [tsum_eq_sum (s := Q) fun i hi ↦ by simp [ha.eq_zero_of_notMem i hi]] at hts
    have hcard_eq : (Q.card : ℝ) = (2 * (m : ℝ) + 1) ^ n := by
      simp only [Q, card_discreteSymmCube]; push_cast; rfl
    rw [hcard_eq]
    simpa [Real.rpow_one] using hts
  rw [discretePoissonMaximalENorm_def]
  refine iSup_le fun ⟨t, ht⟩ ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [discretePoissonConv_def, tsum_eq_sum (s := Q) fun i hi ↦ by
    simp [ha.eq_zero_of_notMem i hi]]
  let T : (Fin n → ℤ) → ℝ := fun i ↦
    ∑ r ∈ Finset.range (d + 1),
      (r ! : ℝ)⁻¹ * iteratedFDeriv ℝ r (contPoissonKernel n t) y
        (fun _ ↦ latticeToEuclid (k₀ - i))
  have hT_zero : ∑ i ∈ Q, (T i : ℂ) * a i = 0 := by
    have hT_poly : IsLatticePolyOfDeg d (fun i ↦ (T i : ℂ)) := by
      have hT_eq : (fun i ↦ (T i : ℂ)) = fun i ↦ ∑ r ∈ Finset.range (d + 1),
          ((r ! : ℝ)⁻¹ : ℂ) * (iteratedFDeriv ℝ r (contPoissonKernel n t) y
            (fun _ ↦ latticeToEuclid (k₀ - i)) : ℂ) := by
        funext i; simp [T]
      rw [hT_eq]
      refine isLatticePolyOfDeg_sum (Finset.range (d + 1)) fun r hr ↦ ?_
      have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      exact isLatticePolyOfDeg_mono hrd (IsLatticePolyOfDeg.smul _
        (isLatticePolyOfDeg_multilinear_diag _ k₀))
    exact ha.sum_of_isLatticePolyOfDeg_eq_zero hT_poly le_rfl
  have hsub : ∑ i ∈ Q, (discretePoissonKernel n t (j - i) : ℂ) * a i =
      ∑ i ∈ Q, ((discretePoissonKernel n t (j - i) - T i : ℝ) : ℂ) * a i := by
    rw [← sub_zero (∑ i ∈ Q, (discretePoissonKernel n t (j - i) : ℂ) * a i), ← hT_zero,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring
  rw [hsub]
  have hpt_rem : ∀ i ∈ Q, |discretePoissonKernel n t (j - i) - T i| ≤
      C * (m : ℝ) ^ (d + 1) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
    intro i hi
    let h : EuclideanSpace ℝ (Fin n) := latticeToEuclid (k₀ - i)
    have hh_le : ‖h‖ ≤ √(n : ℝ) * (m : ℝ) := by
      rw [← latticeNorm_eq_norm_latticeToEuclid]
      refine latticeNorm_le_sqrt_mul_of_forall_abs_le (Nat.cast_nonneg m) fun l ↦ ?_
      have := mem_discreteSymmCube_iff_abs.mp hi l
      rw [abs_sub_comm] at this
      exact_mod_cast this
    have hh_half : ‖h‖ < ‖y‖ / 2 := by
      rw [hy_norm]; linarith
    have hseg_ge : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖y‖ / 2 ≤ ‖y + s • h‖ := by
      intro s hs
      have htri : ‖y‖ ≤ ‖y + s • h‖ + ‖s • h‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (y + s • h) (s • h)
      have hsh : ‖s • h‖ ≤ ‖h‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs.1]
        exact mul_le_of_le_one_left (norm_nonneg h) hs.2
      linarith
    have hji_ne : j - i ≠ 0 := by
      have hyh_pos : 0 < ‖y + (1 : ℝ) • h‖ := (half_pos hy_pos).trans_le
        (hseg_ge 1 (Set.right_mem_Icc.mpr zero_le_one))
      have heq : y + (1 : ℝ) • h = latticeToEuclid (j - i) := by
        rw [one_smul]; dsimp only [y, h]; rw [← latticeToEuclid_add]; congr 1; abel
      rw [heq, ← latticeNorm_eq_norm_latticeToEuclid] at hyh_pos
      exact latticeNorm_pos_iff.mp hyh_pos
    have hkern : discretePoissonKernel n t (j - i) = contPoissonKernel n t (y + h) := by
      rw [← contPoissonKernel_latticeToEuclid t hji_ne]
      congr 1; dsimp only [y, h]; rw [← latticeToEuclid_add]; congr 1; abel
    rw [hkern]
    have hcd_seg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (d + 1) (contPoissonKernel n t) (y + s • h) := fun s hs ↦
      (hC₀ t ht (y + s • h) (norm_pos_iff.mp ((half_pos hy_pos).trans_le (hseg_ge s hs)))).1
    have hM_seg : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ (d + 1) (contPoissonKernel n t) (y + s • h)‖ ≤
          C₀ * (‖y‖ / 2) ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
      intro s hs
      have hge := hseg_ge s (Set.Ioo_subset_Icc_self hs)
      have hne : y + s • h ≠ 0 := norm_pos_iff.mp ((half_pos hy_pos).trans_le hge)
      have hexp : -(n : ℝ) - ((d + 1 : ℕ) : ℝ) ≤ 0 := by
        linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (d + 1)]
      exact (hC₀ t ht (y + s • h) hne).2.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos hy_pos) hge hexp) hC₀_pos.le)
    have htay := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le hcd_seg hM_seg
    rw [Real.norm_eq_abs] at htay
    have hT_eq : ∑ r ∈ Finset.range (d + 1),
        (r ! : ℝ)⁻¹ • iteratedFDeriv ℝ r (contPoissonKernel n t) y (fun _ ↦ h) = T i := rfl
    rw [hT_eq] at htay
    refine htay.trans ?_
    have h2pow : (‖y‖ / 2) ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) =
        (2 : ℝ) ^ ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hy_pos.le (by norm_num),
        ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num),
        show (-1 : ℝ) * (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) = (n : ℝ) + ((d + 1 : ℕ) : ℝ) by ring,
        mul_comm]
    rw [h2pow]
    have hh_pow : ‖h‖ ^ (d + 1) ≤ (√(n : ℝ) * (m : ℝ)) ^ (d + 1) :=
      pow_le_pow_left₀ (norm_nonneg h) hh_le (d + 1)
    have hfac_pos : (0 : ℝ) < ((d + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
    calc
      C₀ * ((2 : ℝ) ^ ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ))) *
          ‖h‖ ^ (d + 1) / ((d + 1)! : ℝ)
        ≤ C₀ * ((2 : ℝ) ^ ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ))) *
            (√(n : ℝ) * (m : ℝ)) ^ (d + 1) / ((d + 1)! : ℝ) := by
          gcongr
      _ = C * (m : ℝ) ^ (d + 1) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
          rw [mul_pow]; dsimp only [C]; ring
  calc
    ‖∑ i ∈ Q, ((discretePoissonKernel n t (j - i) - T i : ℝ) : ℂ) * a i‖
      ≤ ∑ i ∈ Q, |discretePoissonKernel n t (j - i) - T i| * ‖a i‖ := by
        refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ (C * (m : ℝ) ^ (d + 1) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ))) * ∑ i ∈ Q, ‖a i‖ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hpt_rem i hi) (norm_nonneg _)
    _ ≤ (C * (m : ℝ) ^ (d + 1) * ‖y‖ ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ))) *
          (Q.card : ℝ) ^ (1 - 1 / p) := by
        have hC_nn : 0 ≤ C := by
          have hfac : (0 : ℝ) < ((d + 1)! : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 1)
          positivity
        exact mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ ≤ (C + 1) * (m : ℝ) ^ (d + 1) * (Q.card : ℝ) ^ (1 - 1 / p) *
          latticeNorm (j - k₀) ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) := by
        rw [hy_norm]
        have hnn : 0 ≤ (m : ℝ) ^ (d + 1) * (Q.card : ℝ) ^ (1 - 1 / p) *
            latticeNorm (j - k₀) ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) :=
          mul_nonneg (by positivity) (Real.rpow_nonneg (latticeNorm_nonneg _) _)
        nlinarith

/-- Dyadic-shell exterior sum of `|k|^{-(n + α)}` over `ℤ^n \ S_{0, R}` for any `α > 0`. -/
private lemma tsum_compl_discreteSymmCube_inv_rpow_alpha_le {n R : ℕ} (hR : 1 ≤ R)
    {α : ℝ} (hα : 0 < α) :
    (∑' k : Fin n → ℤ,
      if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
      then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α))) else 0) ≤
        ENNReal.ofReal ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * (R : ℝ) ^ (-α)) := by
  have h2α_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) hα)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr h2α_lt
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F ↦ ?_
  let M : ℕ := F.sup (fun k ↦ Finset.univ.sup fun l : Fin n ↦ (k l).natAbs) + 1
  let shell : ℕ → Finset (Fin n → ℤ) := fun r ↦
    discreteSymmCube (0 : Fin n → ℤ) (2 ^ (r + 1) * R) \ discreteSymmCube 0 (2 ^ r * R)
  have hcov : F.filter (fun k ↦ k ∉ discreteSymmCube (0 : Fin n → ℤ) R) ⊆
      (Finset.range M).biUnion shell := by
    have hsub : F.filter (fun k ↦ k ∉ discreteSymmCube (0 : Fin n → ℤ) R) ⊆
        discreteSymmCube (0 : Fin n → ℤ) (2 ^ M * R) \ discreteSymmCube 0 R := by
      intro k hk
      rw [Finset.mem_filter] at hk
      refine Finset.mem_sdiff.mpr ⟨mem_discreteSymmCube_iff_abs.mpr fun l ↦ ?_, hk.2⟩
      have hl_le : (k l).natAbs ≤ F.sup (fun x ↦ Finset.univ.sup fun i : Fin n ↦ (x i).natAbs) :=
        (Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ l)).trans
          (Finset.le_sup (f := fun x ↦ Finset.univ.sup fun i : Fin n ↦ (x i).natAbs) hk.1)
      have hM_le : M ≤ 2 ^ M * R :=
        (Nat.lt_two_pow_self (n := M)).le.trans (Nat.le_mul_of_pos_right _ hR)
      simpa only [Pi.zero_apply, sub_zero, ← Int.natCast_natAbs] using
        (Int.ofNat_le.mpr (by omega : (k l).natAbs ≤ 2 ^ M * R))
    refine hsub.trans ?_
    generalize M = M₀
    induction M₀ with
    | zero => simp
    | succ N ih =>
      intro k hk
      rw [Finset.mem_sdiff] at hk
      by_cases hmid : k ∈ discreteSymmCube (0 : Fin n → ℤ) (2 ^ N * R)
      · obtain ⟨r, hr, hkr⟩ := Finset.mem_biUnion.mp (ih (Finset.mem_sdiff.mpr ⟨hmid, hk.2⟩))
        exact Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)), hkr⟩
      · exact Finset.mem_biUnion.mpr ⟨N, Finset.mem_range.mpr (Nat.lt_succ_self N),
          Finset.mem_sdiff.mpr ⟨hk.1, hmid⟩⟩
  have hbiUnion_le : ∀ (s : Finset ℕ) (f : (Fin n → ℤ) → ℝ≥0∞),
      ∑ x ∈ s.biUnion shell, f x ≤ ∑ r ∈ s, ∑ x ∈ shell r, f x := by
    classical
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (le_self_add.trans_eq (Finset.sum_union_inter (s₁ := shell a)
        (s₂ := s.biUnion shell) (f := f))).trans (add_le_add le_rfl ih)
  have hshell : ∀ r : ℕ,
      (∑ k ∈ shell r, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α)))) ≤
        ENNReal.ofReal ((5 : ℝ) ^ n * (R : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ r) := by
    intro r
    let L : ℕ := 2 ^ r * R
    have hL_pos : 1 ≤ L := Nat.mul_pos (Nat.two_pow_pos r) hR
    have hL_real : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hpt : ∀ k ∈ shell r,
        ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α))) ≤
          ENNReal.ofReal ((L : ℝ) ^ (-((n : ℝ) + α))) := by
      intro k hk
      have hk_not : ¬ ∀ l : Fin n, |k l - 0| ≤ (L : ℤ) :=
        mt mem_discreteSymmCube_iff_abs.mpr (Finset.mem_sdiff.mp hk).2
      push Not at hk_not; obtain ⟨l, hl⟩ := hk_not
      rw [sub_zero] at hl
      have hnorm_gt : (L : ℝ) < latticeNorm k :=
        (by exact_mod_cast hl : (L : ℝ) < |(k l : ℝ)|).trans_le (abs_coord_le_latticeNorm k l)
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hL_real hnorm_gt.le (neg_nonpos.mpr (by positivity)))
    have hcard : ((shell r).card : ℝ) ≤ (5 : ℝ) ^ n * (L : ℝ) ^ n := by
      have h2L : 2 ^ (r + 1) * R = 2 * L := by simp [L, pow_succ', mul_assoc]
      have h1 : (shell r).card ≤ (discreteSymmCube (0 : Fin n → ℤ) (2 * L)).card := by
        dsimp only [shell]; rw [h2L]; exact Finset.card_le_card Finset.sdiff_subset
      have h2 : (discreteSymmCube (0 : Fin n → ℤ) (2 * L)).card ≤ 5 ^ n * L ^ n := by
        rw [card_discreteSymmCube, ← mul_pow]; exact Nat.pow_le_pow_left (by omega) n
      exact_mod_cast h1.trans h2
    calc
      ∑ k ∈ shell r, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α)))
        ≤ ∑ _k ∈ shell r, ENNReal.ofReal ((L : ℝ) ^ (-((n : ℝ) + α))) := Finset.sum_le_sum hpt
      _ ≤ ENNReal.ofReal (((5 : ℝ) ^ n * (L : ℝ) ^ n) * (L : ℝ) ^ (-((n : ℝ) + α))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg hL_real.le _))
      _ = ENNReal.ofReal ((5 : ℝ) ^ n * (R : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ r) := by
          congr 1
          have hL_pow : (L : ℝ) ^ n * (L : ℝ) ^ (-((n : ℝ) + α)) = (L : ℝ) ^ (-α) := by
            rw [← Real.rpow_natCast (L : ℝ) n, ← Real.rpow_add hL_real,
              show (n : ℝ) + -((n : ℝ) + α) = -α by ring]
          have hL_split : (L : ℝ) ^ (-α) = ((2 : ℝ) ^ (-α)) ^ r * (R : ℝ) ^ (-α) := by
            simp only [L, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (2 : ℝ) r,
              ← Real.rpow_mul (by norm_num), mul_comm (r : ℝ) (-α), Real.rpow_mul (by norm_num),
              Real.rpow_natCast]
          rw [mul_assoc, hL_pow, hL_split]; ring
  rw [← Finset.sum_filter]
  calc
    ∑ k ∈ F.filter (fun k ↦ k ∉ discreteSymmCube (0 : Fin n → ℤ) R),
        ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α)))
      ≤ ∑ r ∈ Finset.range M, ∑ k ∈ shell r, ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α))) :=
        (Finset.sum_le_sum_of_subset hcov).trans (hbiUnion_le _ _)
    _ ≤ ENNReal.ofReal
          (∑ r ∈ Finset.range M, (5 : ℝ) ^ n * (R : ℝ) ^ (-α) * ((2 : ℝ) ^ (-α)) ^ r) :=
        (Finset.sum_le_sum fun r _ ↦ hshell r).trans_eq
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * (R : ℝ) ^ (-α)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Finset.mul_sum]
        have hgeom : ∑ r ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ r ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ := by
          rw [geom_sum_eq h2α_lt.ne]
          have hneg : (((2 : ℝ) ^ (-α)) ^ M - 1) / ((2 : ℝ) ^ (-α) - 1) =
              (1 - ((2 : ℝ) ^ (-α)) ^ M) / (1 - (2 : ℝ) ^ (-α)) := by
            have h1 : (2 : ℝ) ^ (-α) - 1 = -(1 - (2 : ℝ) ^ (-α)) := by ring
            have h2 : ((2 : ℝ) ^ (-α)) ^ M - 1 = -(1 - ((2 : ℝ) ^ (-α)) ^ M) := by ring
            rw [h1, h2, neg_div_neg_eq]
          rw [hneg, div_le_iff₀ hden_pos, inv_mul_cancel₀ hden_pos.ne']
          linarith [pow_nonneg (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-α)) M]
        calc
          (5 : ℝ) ^ n * (R : ℝ) ^ (-α) * ∑ r ∈ Finset.range M, ((2 : ℝ) ^ (-α)) ^ r
            ≤ (5 : ℝ) ^ n * (R : ℝ) ^ (-α) * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = (5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * (R : ℝ) ^ (-α) := by ring

end AtomFarField

/-! ### 3. Uniform `H^p(ℤ^n)` Bound for Discrete Atoms (`n ≥ 1`, `0 < p ≤ 1`) -/

section UniformAtomBound

/-- Every discrete `(p, ∞, d_p)`-atom centered at a radius-`0` cube vanishes identically. -/
private lemma isDiscreteAtom_zero_radius_eq_zero' {n : ℕ} {p : ℝ} (k₀ : Fin n → ℤ)
    {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ 0 a) : a = 0 := by
  ext j
  by_cases hj : j = k₀
  · subst hj; have h0 := ha.sum_eq_zero; rwa [discreteSymmCube_zero, Finset.sum_singleton] at h0
  · exact ha.eq_zero_of_notMem j (by simp [discreteSymmCube_zero, hj])

/-- Uniform `H^p(ℤ^n)` quasinorm bound for discrete `(p, ∞, d_p)`-atoms (`n ≥ 1`, `0 < p ≤ 1`):
there exists a constant `A > 0` depending only on `n` and `p` such that every discrete
`(p, ∞, d_p)`-atom `a` on `ℤ^n` satisfies `discreteHardyEQuasinorm p a ≤ ENNReal.ofReal A`. -/
theorem exists_discreteHardyEQuasinorm_le_of_isDiscreteAtom {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    ∃ A > (0 : ℝ), ∀ (k₀ : Fin n → ℤ) (m : ℕ) (a : (Fin n → ℤ) → ℂ),
      IsDiscreteAtom p k₀ m a → discreteHardyEQuasinorm p a ≤ ENNReal.ofReal A := by
  obtain ⟨K, hK_pos, hK⟩ := exists_tsum_discretePoissonKernel_le n
  obtain ⟨Cfar, hCfar_pos, hfar⟩ := farField_discretePoissonMaximal_le n p
  let d : ℕ := discreteAtomOrder n p
  let α : ℝ := ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * p - (n : ℝ)
  have hα_pos : 0 < α := by
    have hlt : (n : ℝ) * (p⁻¹ - 1) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : (n : ℝ) * p⁻¹ < (n : ℝ) + ((d + 1 : ℕ) : ℝ) := by
      push_cast; linarith
    have h2 : (n : ℝ) < ((n : ℝ) + ((d + 1 : ℕ) : ℝ)) * p := by
      have := mul_lt_mul_of_pos_right h1 hp₀
      rwa [mul_assoc, inv_mul_cancel₀ hp₀.ne', mul_one] at this
    dsimp only [α]; linarith
  let s : ℕ := Nat.ceil √(n : ℝ)
  have hs_pos : 1 ≤ s := Nat.ceil_pos.mpr (zero_lt_one.trans_le
    (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn)))
  have h2α_lt : (2 : ℝ) ^ (-α) < 1 := by
    rw [Real.rpow_neg (by norm_num), inv_lt_one_iff₀]
    exact Or.inr (Real.one_lt_rpow (by norm_num) hα_pos)
  have hden_pos : 0 < 1 - (2 : ℝ) ^ (-α) := sub_pos.mpr h2α_lt
  let Bnear : ℝ := (2 * (s : ℝ) + 1) ^ n * K ^ p
  let Bfar : ℝ := Cfar ^ p * ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)))
  have hBnear_pos : 0 < Bnear := by positivity
  have hBfar_pos : 0 < Bfar := by positivity
  let A : ℝ := 1 + (Bnear + Bfar) ^ (1 / p)
  refine ⟨A, by positivity, fun k₀ m a ha ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [isDiscreteAtom_zero_radius_eq_zero' k₀ ha, discreteHardyEQuasinorm_zero]; exact bot_le
  · let Q := discreteSymmCube k₀ m
    let R : ℕ := 2 * s * m
    have hR_pos : 1 ≤ R := Nat.mul_pos (Nat.mul_pos (by omega) hs_pos) hm_pos
    let Qtilde := discreteSymmCube k₀ R
    have hQ_pos : (0 : ℝ) < (Q.card : ℝ) := by
      exact_mod_cast (discreteSymmCube_nonempty k₀ m).card_pos
    have hlp_a : eLpNorm a (ENNReal.ofReal p) Measure.count ≤ ENNReal.ofReal 1 := by
      rw [eLpNorm_ofReal_count_eq_tsum hp₀]
      have hts := ha.tsum_norm_rpow_le hp₀
      rw [div_self hp₀.ne', sub_self, Real.rpow_zero] at hts
      have h1 : (∑' j : Fin n → ℤ, ‖a j‖ₑ ^ p) ≤ 1 := by
        rw [tsum_eq_sum (s := Q) fun j hj ↦ by simp [ha.eq_zero_of_notMem j hj, hp₀]]
        rw [tsum_eq_sum (s := Q) fun j hj ↦ by
          simp [ha.eq_zero_of_notMem j hj, Real.zero_rpow hp₀.ne']] at hts
        calc
          ∑ j ∈ Q, ‖a j‖ₑ ^ p
            = ENNReal.ofReal (∑ j ∈ Q, ‖a j‖ ^ p) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
          _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hts
          _ = 1 := ENNReal.ofReal_one
      exact (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp₀.le)).trans_eq
        (by simp [ENNReal.one_rpow])
    have hnear_pt : ∀ j ∈ Qtilde,
        discretePoissonMaximalENorm a j ≤ ENNReal.ofReal (K * (Q.card : ℝ) ^ (-(1 / p))) := by
      intro j _
      rw [discretePoissonMaximalENorm_def]
      refine iSup_le fun ⟨t, ht⟩ ↦ ?_
      rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [discretePoissonConv_def, tsum_eq_sum (s := Q) fun i hi ↦ by
        simp [ha.eq_zero_of_notMem i hi]]
      have hsum_P : ∑ i ∈ Q, discretePoissonKernel n t (j - i) ≤ K :=
        (((summable_discretePoissonKernel n ht.le).comp_injective
          (Equiv.subLeft j).injective).sum_le_tsum Q
          fun _ _ ↦ discretePoissonKernel_nonneg n ht.le _).trans
          (((Equiv.subLeft j).tsum_eq (discretePoissonKernel n t)).trans_le (hK t ht))
      calc
        ‖∑ i ∈ Q, (discretePoissonKernel n t (j - i) : ℂ) * a i‖
          ≤ ∑ i ∈ Q, discretePoissonKernel n t (j - i) * ‖a i‖ := by
            refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (discretePoissonKernel_nonneg n ht.le _)]
        _ ≤ (∑ i ∈ Q, discretePoissonKernel n t (j - i)) * (Q.card : ℝ) ^ (-(1 / p)) := by
            rw [Finset.sum_mul]
            exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (ha.norm_le i) (discretePoissonKernel_nonneg n ht.le _)
        _ ≤ K * (Q.card : ℝ) ^ (-(1 / p)) :=
            mul_le_mul_of_nonneg_right hsum_P (Real.rpow_nonneg hQ_pos.le _)
    have hnear_sum : ∑ j ∈ Qtilde, discretePoissonMaximalENorm a j ^ p ≤ ENNReal.ofReal Bnear := by
      have hcard_ratio : (Qtilde.card : ℝ) * (Q.card : ℝ)⁻¹ ≤ (2 * (s : ℝ) + 1) ^ n := by
        have hnat : Qtilde.card ≤ (2 * s + 1) ^ n * Q.card := by
          simp only [Qtilde, Q, R, card_discreteSymmCube, ← mul_pow]
          exact Nat.pow_le_pow_left (by nlinarith) n
        exact (div_le_iff₀ hQ_pos).mpr (by exact_mod_cast hnat)
      calc
        ∑ j ∈ Qtilde, discretePoissonMaximalENorm a j ^ p
          ≤ ∑ _j ∈ Qtilde, (ENNReal.ofReal (K * (Q.card : ℝ) ^ (-(1 / p)))) ^ p :=
            Finset.sum_le_sum fun j hj ↦ ENNReal.rpow_le_rpow (hnear_pt j hj) hp₀.le
        _ = ENNReal.ofReal ((Qtilde.card : ℝ) * (K * (Q.card : ℝ) ^ (-(1 / p))) ^ p) := by
            rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hp₀.le,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        _ ≤ ENNReal.ofReal Bnear := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hQp : ((Q.card : ℝ) ^ (-(1 / p))) ^ p = (Q.card : ℝ)⁻¹ := by
              rw [← Real.rpow_mul hQ_pos.le, show -(1 / p) * p = -1 by field_simp [hp₀.ne'],
                Real.rpow_neg_one]
            rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hQ_pos.le _), hQp]
            calc
              (Qtilde.card : ℝ) * (K ^ p * (Q.card : ℝ)⁻¹)
                = ((Qtilde.card : ℝ) * (Q.card : ℝ)⁻¹) * K ^ p := by ring
              _ ≤ (2 * (s : ℝ) + 1) ^ n * K ^ p :=
                mul_le_mul_of_nonneg_right hcard_ratio (by positivity)
    have hfar_sum :
        (∑' j : Fin n → ℤ, if j ∉ Qtilde then discretePoissonMaximalENorm a j ^ p else 0) ≤
          ENNReal.ofReal Bfar := by
      let fac : ℝ := Cfar * (m : ℝ) ^ (d + 1) * (Q.card : ℝ) ^ (1 - 1 / p)
      have hfac_nn : 0 ≤ fac := by positivity
      have hfar_pt : ∀ j : Fin n → ℤ, j ∉ Qtilde →
          discretePoissonMaximalENorm a j ^ p ≤
            ENNReal.ofReal (fac ^ p) *
              ENNReal.ofReal (latticeNorm (j - k₀) ^ (-((n : ℝ) + α))) := by
        intro j hj
        have hj_norm : 2 * √(n : ℝ) * (m : ℝ) < latticeNorm (j - k₀) := by
          have hj_not : ¬ ∀ l : Fin n, |j l - k₀ l| ≤ (R : ℤ) :=
            mt mem_discreteSymmCube_iff_abs.mpr hj
          push Not at hj_not; obtain ⟨l, hl⟩ := hj_not
          have hl1 : (R : ℝ) + 1 ≤ |((j - k₀) l : ℝ)| := by
            simpa [Pi.sub_apply] using
              (Int.cast_le (R := ℝ)).mpr (by omega : (R : ℤ) + 1 ≤ |j l - k₀ l|)
          have hsqrt_le : √(n : ℝ) ≤ (s : ℝ) := Nat.le_ceil _
          have hR_ge : 2 * √(n : ℝ) * (m : ℝ) ≤ (R : ℝ) := by
            simp only [R, Nat.cast_mul, Nat.cast_ofNat]; gcongr
          exact (hR_ge.trans_lt (lt_add_one (R : ℝ))).trans_le
            (hl1.trans (abs_coord_le_latticeNorm (j - k₀) l))
        have hstep := ENNReal.rpow_le_rpow (hfar ha j hj_norm) hp₀.le
        refine hstep.trans_eq ?_
        change ENNReal.ofReal (fac * latticeNorm (j - k₀) ^ (-(n : ℝ) - ((d + 1 : ℕ) : ℝ))) ^ p = _
        rw [ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hfac_nn (Real.rpow_nonneg (latticeNorm_nonneg _) _)) hp₀.le,
          Real.mul_rpow hfac_nn (Real.rpow_nonneg (latticeNorm_nonneg _) _),
          ← Real.rpow_mul (latticeNorm_nonneg _),
          show (-(n : ℝ) - ((d + 1 : ℕ) : ℝ)) * p = -((n : ℝ) + α) by dsimp only [α]; ring,
          ENNReal.ofReal_mul (Real.rpow_nonneg hfac_nn _)]
      have h1 :
          (∑' j : Fin n → ℤ, if j ∉ Qtilde then discretePoissonMaximalENorm a j ^ p else 0) ≤
            ∑' j : Fin n → ℤ, if j ∉ Qtilde
              then ENNReal.ofReal (fac ^ p) *
                ENNReal.ofReal (latticeNorm (j - k₀) ^ (-((n : ℝ) + α))) else 0 :=
        tsum_le_tsum fun j ↦ by
          by_cases hj : j ∈ Qtilde
          · simp [hj]
          · simpa [hj] using hfar_pt j hj
      have hshift :
          (∑' j : Fin n → ℤ, if j ∉ Qtilde
            then ENNReal.ofReal (fac ^ p) *
              ENNReal.ofReal (latticeNorm (j - k₀) ^ (-((n : ℝ) + α))) else 0) =
          ENNReal.ofReal (fac ^ p) *
            ∑' k : Fin n → ℤ, if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
              then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α))) else 0 := by
        let g0 : (Fin n → ℤ) → ℝ≥0∞ := fun k ↦
          if k ∉ discreteSymmCube (0 : Fin n → ℤ) R
          then ENNReal.ofReal (latticeNorm k ^ (-((n : ℝ) + α))) else 0
        rw [← (Equiv.subRight k₀).tsum_eq g0, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hmem_iff : j ∈ Qtilde ↔ j - k₀ ∈ discreteSymmCube (0 : Fin n → ℤ) R := by
          simp only [Qtilde, mem_discreteSymmCube_iff_abs, Pi.sub_apply, Pi.zero_apply, sub_zero]
        by_cases hj : j ∈ Qtilde
        · have hk : j - k₀ ∈ discreteSymmCube (0 : Fin n → ℤ) R := hmem_iff.mp hj
          simp only [g0, Equiv.subRight_apply, hj, hk, not_true_eq_false, ↓reduceIte, mul_zero]
        · have hk : j - k₀ ∉ discreteSymmCube (0 : Fin n → ℤ) R := mt hmem_iff.mpr hj
          simp only [g0, Equiv.subRight_apply, hj, hk, not_false_eq_true, ↓reduceIte]
      refine h1.trans (hshift.trans_le ((mul_le_mul_of_nonneg_left
        (tsum_compl_discreteSymmCube_inv_rpow_alpha_le hR_pos hα_pos) bot_le).trans ?_))
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hfac_nn _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
      have hR_ge_m : (m : ℝ) ≤ (R : ℝ) := by
        have : m ≤ R := by dsimp only [R]; nlinarith
        exact_mod_cast this
      have hR_rpow : (R : ℝ) ^ (-α) ≤ (m : ℝ) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hm_real hR_ge_m (neg_nonpos.mpr hα_pos.le)
      have hQ_ge : (m : ℝ) ^ n ≤ (Q.card : ℝ) := by
        have : m ^ n ≤ Q.card := by
          simp only [Q, card_discreteSymmCube]
          exact Nat.pow_le_pow_left (by omega) n
        exact_mod_cast this
      have hQ_rpow : ((Q.card : ℝ) ^ (1 - 1 / p)) ^ p ≤ (m : ℝ) ^ ((n : ℝ) * (p - 1)) := by
        rw [← Real.rpow_mul hQ_pos.le, show (1 - 1 / p) * p = p - 1 by field_simp [hp₀.ne']]
        have hp_le0 : p - 1 ≤ 0 := sub_nonpos.mpr hp₁
        have hstep := Real.rpow_le_rpow_of_nonpos (pow_pos hm_real n) hQ_ge hp_le0
        rwa [← Real.rpow_natCast (m : ℝ) n, ← Real.rpow_mul hm_real.le] at hstep
      have hfac_le : fac ^ p ≤ Cfar ^ p * (m : ℝ) ^ α := by
        dsimp only [fac]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hQ_pos.le _),
          Real.mul_rpow hCfar_pos.le (by positivity),
          ← Real.rpow_natCast (m : ℝ) (d + 1), ← Real.rpow_mul hm_real.le]
        have hpow_comb : (m : ℝ) ^ (((d + 1 : ℕ) : ℝ) * p) * (m : ℝ) ^ ((n : ℝ) * (p - 1)) =
            (m : ℝ) ^ α := by
          rw [← Real.rpow_add hm_real]; congr 1; dsimp only [α]; ring
        calc
          Cfar ^ p * (m : ℝ) ^ (((d + 1 : ℕ) : ℝ) * p) * ((Q.card : ℝ) ^ (1 - 1 / p)) ^ p
            ≤ Cfar ^ p * (m : ℝ) ^ (((d + 1 : ℕ) : ℝ) * p) * (m : ℝ) ^ ((n : ℝ) * (p - 1)) :=
              mul_le_mul_of_nonneg_left hQ_rpow (by positivity)
          _ = Cfar ^ p * (m : ℝ) ^ α := by rw [mul_assoc, hpow_comb]
      have hm_cancel : (m : ℝ) ^ α * (m : ℝ) ^ (-α) = 1 := by
        rw [← Real.rpow_add hm_real, add_neg_cancel, Real.rpow_zero]
      calc
        fac ^ p * ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * (R : ℝ) ^ (-α))
          ≤ (Cfar ^ p * (m : ℝ) ^ α) *
              ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α)) * (m : ℝ) ^ (-α)) :=
            mul_le_mul hfac_le (mul_le_mul_of_nonneg_left hR_rpow (by positivity))
              (by positivity) (by positivity)
        _ = Cfar ^ p * ((5 : ℝ) ^ n / (1 - (2 : ℝ) ^ (-α))) * ((m : ℝ) ^ α * (m : ℝ) ^ (-α)) := by
            ring
        _ = Bfar := by rw [hm_cancel, mul_one]
    have hsplit : (∑' j : Fin n → ℤ, discretePoissonMaximalENorm a j ^ p) =
        (∑ j ∈ Qtilde, discretePoissonMaximalENorm a j ^ p) +
          ∑' j : Fin n → ℤ, if j ∉ Qtilde then discretePoissonMaximalENorm a j ^ p else 0 := by
      have hpt_eq : ∀ j : Fin n → ℤ, discretePoissonMaximalENorm a j ^ p =
          (if j ∈ Qtilde then discretePoissonMaximalENorm a j ^ p else 0) +
            (if j ∉ Qtilde then discretePoissonMaximalENorm a j ^ p else 0) := fun j ↦ by
        by_cases hj : j ∈ Qtilde <;> simp [hj]
      rw [tsum_congr hpt_eq, tsum_add, tsum_eq_sum (s := Qtilde) fun j hj ↦ by simp [hj]]
      exact congrArg (· + _) (Finset.sum_congr rfl fun j hj ↦ by simp [hj])
    have hmax_lp :
        eLpNorm (discretePoissonMaximalENorm a) (ENNReal.ofReal p) Measure.count ≤
          ENNReal.ofReal ((Bnear + Bfar) ^ (1 / p)) := by
      rw [eLpNorm_ofReal_count_eq_tsum hp₀]
      simp_rw [eNorm_eq_self]
      rw [hsplit, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp₀.le)]
      refine ENNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp₀.le)
      exact (add_le_add hnear_sum hfar_sum).trans_eq
        (ENNReal.ofReal_add hBnear_pos.le hBfar_pos.le).symm
    rw [discreteHardyEQuasinorm_def]
    exact (add_le_add hlp_a hmax_lp).trans_eq
      (ENNReal.ofReal_add zero_le_one (by positivity)).symm

end UniformAtomBound

/-! ### 4. Convergence of Atomic Series in `H^p(ℤ^n)` -/

section AtomicSeriesConvergence

/-- Subadditivity `(∑' k, f k) ^ p ≤ ∑' k, (f k) ^ p` in `ℝ≥0∞` for `0 < p ≤ 1`. -/
theorem ennreal_tsum_rpow_le {ι : Type*} (f : ι → ℝ≥0∞) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1) :
    (∑' k : ι, f k) ^ p ≤ ∑' k : ι, f k ^ p := by
  have hemb := ENNReal.Lq_le_Lp_tsum f hp₀ hp₁
  simp only [ENNReal.rpow_one, div_one] at hemb
  calc
    (∑' k : ι, f k) ^ p ≤ ((∑' k : ι, f k ^ p) ^ (1 / p)) ^ p :=
      ENNReal.rpow_le_rpow hemb hp₀.le
    _ = ∑' k : ι, f k ^ p := by
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one]

/-- Every discrete `(p, ∞, d_p)`-atom with `0 < p ≤ 1` satisfies `∑ j, ‖a j‖ ≤ 1`. -/
private lemma tsum_norm_le_one_of_isDiscreteAtom {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : Fin n → ℤ} {m : ℕ} {a : (Fin n → ℤ) → ℂ} (ha : IsDiscreteAtom p k₀ m a) :
    ∑' j : Fin n → ℤ, ‖a j‖ ≤ 1 := by
  have hts := ha.tsum_norm_rpow_le zero_lt_one
  simp only [Real.rpow_one] at hts
  have hcard_one : (1 : ℝ) ≤ ((discreteSymmCube k₀ m).card : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (discreteSymmCube_nonempty k₀ m).card_pos
  exact hts.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hcard_one (sub_nonpos.mpr (one_le_one_div hp₀ hp₁)))

/-- Fubini/Tonelli swap for `ℂ`-valued double series given column and row norm summability. -/
private lemma tsum_comm_of_norm_col_row {α β : Type*} {f : α → β → ℂ}
    (hcol : ∀ b : β, Summable (fun a : α ↦ ‖f a b‖))
    (hrow : Summable (fun b : β ↦ ∑' a : α, ‖f a b‖)) :
    (∑' a : α, ∑' b : β, f a b) = ∑' b : β, ∑' a : α, f a b := by
  have hswap_norm : Summable (fun q : β × α ↦ ‖f q.2 q.1‖) :=
    (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨hcol, hrow⟩
  have hnorm_uncurry : Summable (fun p : α × β ↦ ‖Function.uncurry f p‖) :=
    hswap_norm.comp_injective (Equiv.prodComm α β).injective
  have huncurry : Summable (Function.uncurry f) := Summable.of_norm hnorm_uncurry
  have hswap : Summable (Function.uncurry (fun b a ↦ f a b)) :=
    Summable.of_norm hswap_norm
  exact Summable.tsum_comm' hswap
    (fun b ↦ hswap.comp_injective (i := fun a ↦ (b, a)) (fun _ _ h ↦ (Prod.mk.inj h).2))
    (fun a ↦ huncurry.comp_injective (i := fun b ↦ (a, b)) (fun _ _ h ↦ (Prod.mk.inj h).2))

/-- Commuting discrete Poisson convolution with an absolutely summable atomic series. -/
private lemma discretePoissonConv_tsum_eq {n : ℕ} {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : ℕ → Fin n → ℤ} {m : ℕ → ℕ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    {r : (Fin n → ℤ) → ℂ} (hatom : ∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k))
    (hlam : Summable (fun k : ℕ ↦ ‖lam k‖))
    (hr : ∀ i : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k i) (r i))
    {t : ℝ} (ht : 0 < t) (j : Fin n → ℤ) :
    discretePoissonConv r t j = ∑' k : ℕ, lam k * discretePoissonConv (a k) t j := by
  obtain ⟨K, hK_pos, hK⟩ := exists_tsum_discretePoissonKernel_le n
  let f : (Fin n → ℤ) → ℕ → ℂ := fun i k ↦
    (discretePoissonKernel n t (j - i) : ℂ) * (lam k * a k i)
  have hker_le : ∀ i : Fin n → ℤ, discretePoissonKernel n t (j - i) ≤ K := fun i ↦
    ((summable_discretePoissonKernel n ht.le).le_tsum (j - i)
      fun _ _ ↦ discretePoissonKernel_nonneg n ht.le _).trans (hK t ht)
  have hcol : ∀ k : ℕ, Summable (fun i : Fin n → ℤ ↦ ‖f i k‖) := fun k ↦
    summable_of_ne_finset_zero (s := discreteSymmCube (k₀ k) (m k))
      fun i hi ↦ by simp [f, (hatom k).eq_zero_of_notMem i hi]
  have hrow : Summable (fun k : ℕ ↦ ∑' i : Fin n → ℤ, ‖f i k‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
      (fun k ↦ ?_) (hlam.mul_left K)
    have hle : (∑' i : Fin n → ℤ, ‖f i k‖) ≤ (K * ‖lam k‖) * ∑' i : Fin n → ℤ, ‖a k i‖ := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun i ↦ ?_) (hcol k) ((hatom k).summable.norm.mul_left _)
      dsimp only [f]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (discretePoissonKernel_nonneg n ht.le _), mul_assoc]
      exact mul_le_mul_of_nonneg_right (hker_le i) (by positivity)
    exact hle.trans (mul_le_of_le_one_right (by positivity)
      (tsum_norm_le_one_of_isDiscreteAtom hp₀ hp₁ (hatom k)))
  have hcomm := tsum_comm_of_norm_col_row hcol hrow
  rw [discretePoissonConv_def]
  have hterm : ∀ i : Fin n → ℤ, (discretePoissonKernel n t (j - i) : ℂ) * r i =
      ∑' k : ℕ, f i k := fun i ↦ by
    rw [← (hr i).tsum_eq, tsum_mul_left]
  simp_rw [hterm]
  rw [hcomm]
  refine tsum_congr fun k ↦ ?_
  rw [discretePoissonConv_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by dsimp only [f]; ring

/-- Any pointwise convergent series `b = ∑' k, lam k • a k` of discrete `(p, ∞, d_p)`-atoms with
`∑' k, ‖lam k‖ₑ ^ p < ⊤` converges to `b` in `discreteHardyEQuasinorm p`. -/
theorem tendsto_discreteHardyEQuasinorm_of_atomic_series {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
    {k₀ : ℕ → Fin n → ℤ} {m : ℕ → ℕ} {a : ℕ → (Fin n → ℤ) → ℂ} {lam : ℕ → ℂ}
    {b : (Fin n → ℤ) → ℂ}
    (hatom : ∀ k : ℕ, IsDiscreteAtom p (k₀ k) (m k) (a k))
    (hsum : (∑' k : ℕ, ‖lam k‖ₑ ^ p) < ⊤)
    (hpt : ∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam k * a k j) (b j)) :
    Filter.Tendsto
      (fun N : ℕ ↦ discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k))
      Filter.atTop (𝓝 0) := by
  obtain ⟨A, hA_pos, hA⟩ := exists_discreteHardyEQuasinorm_le_of_isDiscreteAtom hn hp₀ hp₁
  have hlam_l1 : (∑' k : ℕ, ‖lam k‖ₑ) < ⊤ := by
    have hemb := ENNReal.Lq_le_Lp_tsum (fun k : ℕ ↦ ‖lam k‖ₑ) hp₀ hp₁
    simp only [ENNReal.rpow_one, div_one] at hemb
    exact hemb.trans_lt (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp₀.le) hsum.ne)
  have hsumm_lam : Summable (fun k : ℕ ↦ ‖lam k‖) := by
    refine summable_of_sum_le (c := (∑' k : ℕ, ‖lam k‖ₑ).toReal)
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    have hs : ENNReal.ofReal (∑ k ∈ s, ‖lam k‖) ≤ ∑' k : ℕ, ‖lam k‖ₑ := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
      exact (Finset.sum_congr rfl fun k _ ↦ ofReal_norm (lam k)).trans_le (sum_le_tsum s)
    simpa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)] using
      ENNReal.toReal_mono hlam_l1.ne hs
  have hbound : ∀ N : ℕ,
      discreteHardyEQuasinorm p (b - ∑ k ∈ Finset.range N, lam k • a k) ≤
        2 * ENNReal.ofReal A * (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) ^ (1 / p) := by
    intro N
    let r : (Fin n → ℤ) → ℂ := b - ∑ k ∈ Finset.range N, lam k • a k
    have hr_hasSum : ∀ j : Fin n → ℤ, HasSum (fun k : ℕ ↦ lam (k + N) * a (k + N) j) (r j) := by
      intro j
      have hshift := (hasSum_nat_add_iff' N (f := fun k ↦ lam k * a k j)).mpr (hpt j)
      have hsub : b j - ∑ k ∈ Finset.range N, lam k * a k j = r j := by
        simp [r, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rwa [hsub] at hshift
    have hr_enorm : ∀ j : Fin n → ℤ, ‖r j‖ₑ ^ p ≤
        ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * ‖a (k + N) j‖ₑ ^ p := by
      intro j
      have h1 : ‖r j‖ₑ ≤ ∑' k : ℕ, ‖lam (k + N)‖ₑ * ‖a (k + N) j‖ₑ := by
        rw [← (hr_hasSum j).tsum_eq]
        refine eNorm_tsum_le_tsum_eNorm.trans_eq ?_
        exact tsum_congr fun k ↦ eNorm_mul (lam (k + N)) (a (k + N) j)
      refine (ENNReal.rpow_le_rpow h1 hp₀.le).trans ?_
      refine (ennreal_tsum_rpow_le _ hp₀ hp₁).trans_eq ?_
      exact tsum_congr fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ hp₀.le
    have hrmax_enorm : ∀ j : Fin n → ℤ, discretePoissonMaximalENorm r j ^ p ≤
        ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * discretePoissonMaximalENorm (a (k + N)) j ^ p := by
      intro j
      have h1 : discretePoissonMaximalENorm r j ≤
          ∑' k : ℕ, ‖lam (k + N)‖ₑ * discretePoissonMaximalENorm (a (k + N)) j := by
        rw [discretePoissonMaximalENorm_def]
        refine iSup_le fun ⟨t, ht⟩ ↦ ?_
        have hswap := discretePoissonConv_tsum_eq hp₀ hp₁ (fun k ↦ hatom (k + N))
          (hsumm_lam.comp_injective (add_left_injective N)) hr_hasSum ht j
        rw [hswap]
        refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k ↦ ?_)
        rw [eNorm_mul]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        exact le_iSup (fun s : {t : ℝ // 0 < t} ↦
          ‖discretePoissonConv (a (k + N)) s.val j‖ₑ) ⟨t, ht⟩
      refine (ENNReal.rpow_le_rpow h1 hp₀.le).trans ?_
      refine (ennreal_tsum_rpow_le _ hp₀ hp₁).trans_eq ?_
      exact tsum_congr fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ hp₀.le
    have hatom_lp : ∀ k : ℕ,
        (∑' j : Fin n → ℤ, ‖a k j‖ₑ ^ p) ≤ ENNReal.ofReal A ^ p := fun k ↦ by
      have h1 :=
        (eLpNorm_le_discreteHardyEQuasinorm p (a k)).trans (hA (k₀ k) (m k) (a k) (hatom k))
      rw [eLpNorm_ofReal_count_eq_tsum hp₀] at h1
      have h2 := ENNReal.rpow_le_rpow h1 hp₀.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
    have hatom_max : ∀ k : ℕ,
        (∑' j : Fin n → ℤ, discretePoissonMaximalENorm (a k) j ^ p) ≤
          ENNReal.ofReal A ^ p := fun k ↦ by
      have h1 : eLpNorm (discretePoissonMaximalENorm (a k)) (ENNReal.ofReal p) Measure.count ≤
          ENNReal.ofReal A :=
        (le_add_self : _ ≤ discreteHardyEQuasinorm p (a k)).trans (hA (k₀ k) (m k) (a k) (hatom k))
      rw [eLpNorm_ofReal_count_eq_tsum hp₀] at h1
      simp_rw [eNorm_eq_self] at h1
      have h2 := ENNReal.rpow_le_rpow h1 hp₀.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp₀.ne', ENNReal.rpow_one] at h2
    have hlp_r : eLpNorm r (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal A * (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) ^ (1 / p) := by
      rw [eLpNorm_ofReal_count_eq_tsum hp₀]
      have h1 : (∑' j : Fin n → ℤ, ‖r j‖ₑ ^ p) ≤
          (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) * ENNReal.ofReal A ^ p := by
        calc
          (∑' j : Fin n → ℤ, ‖r j‖ₑ ^ p)
            ≤ ∑' j : Fin n → ℤ, ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * ‖a (k + N) j‖ₑ ^ p :=
              tsum_le_tsum hr_enorm
          _ = ∑' k : ℕ, ∑' j : Fin n → ℤ, ‖lam (k + N)‖ₑ ^ p * ‖a (k + N) j‖ₑ ^ p :=
              tsum_comm
          _ = ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * (∑' j : Fin n → ℤ, ‖a (k + N) j‖ₑ ^ p) :=
              tsum_congr fun k ↦ ENNReal.tsum_mul_left
          _ ≤ ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * ENNReal.ofReal A ^ p :=
              tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hatom_lp (k + N)) bot_le
          _ = (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) * ENNReal.ofReal A ^ p := ENNReal.tsum_mul_right
      refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp₀.ne', ENNReal.rpow_one, mul_comm]
    have hmax_r : eLpNorm (discretePoissonMaximalENorm r) (ENNReal.ofReal p) Measure.count ≤
        ENNReal.ofReal A * (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) ^ (1 / p) := by
      rw [eLpNorm_ofReal_count_eq_tsum hp₀]
      simp_rw [eNorm_eq_self]
      have h1 : (∑' j : Fin n → ℤ, discretePoissonMaximalENorm r j ^ p) ≤
          (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) * ENNReal.ofReal A ^ p := by
        calc
          (∑' j : Fin n → ℤ, discretePoissonMaximalENorm r j ^ p)
            ≤ ∑' j : Fin n → ℤ, ∑' k : ℕ,
                ‖lam (k + N)‖ₑ ^ p * discretePoissonMaximalENorm (a (k + N)) j ^ p :=
              tsum_le_tsum hrmax_enorm
          _ = ∑' k : ℕ, ∑' j : Fin n → ℤ,
                ‖lam (k + N)‖ₑ ^ p * discretePoissonMaximalENorm (a (k + N)) j ^ p :=
              tsum_comm
          _ = ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p *
                (∑' j : Fin n → ℤ, discretePoissonMaximalENorm (a (k + N)) j ^ p) :=
              tsum_congr fun k ↦ ENNReal.tsum_mul_left
          _ ≤ ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p * ENNReal.ofReal A ^ p :=
              tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (hatom_max (k + N)) bot_le
          _ = (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) * ENNReal.ofReal A ^ p := ENNReal.tsum_mul_right
      refine (ENNReal.rpow_le_rpow h1 (one_div_nonneg.mpr hp₀.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp₀.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hp₀.ne', ENNReal.rpow_one, mul_comm]
    rw [discreteHardyEQuasinorm_def]
    exact (add_le_add hlp_r hmax_r).trans_eq (by rw [← two_mul, mul_assoc])
  have htail_zero : Filter.Tendsto (fun N : ℕ ↦ ∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p)
      Filter.atTop (𝓝 0) := by
    have hhas : HasSum (fun k : ℕ ↦ ‖lam k‖ₑ ^ p) (∑' k : ℕ, ‖lam k‖ₑ ^ p) :=
      CompleteLattice.summable.hasSum
    have htend := hhas.tendsto_sum_nat
    have hsplit : ∀ N : ℕ, (∑ k ∈ Finset.range N, ‖lam k‖ₑ ^ p) +
        (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) = ∑' k : ℕ, ‖lam k‖ₑ ^ p := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, add_assoc, ← ih]
        congr 1
        have hstep := tsum_eq_zero_add'
          (f := fun k : ℕ ↦ ‖lam (k + N)‖ₑ ^ p) CompleteLattice.summable
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstep.symm
    have hsub : ∀ N : ℕ, (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) =
        (∑' k : ℕ, ‖lam k‖ₑ ^ p) - ∑ k ∈ Finset.range N, ‖lam k‖ₑ ^ p := fun N ↦
      ENNReal.eq_sub_of_add_eq' hsum.ne ((add_comm _ _).trans (hsplit N))
    simp_rw [hsub]
    simpa [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds htend (Or.inl hsum.ne)
  have hrpow_zero : Filter.Tendsto
      (fun N : ℕ ↦ 2 * ENNReal.ofReal A * (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) ^ (1 / p))
      Filter.atTop (𝓝 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ ↦ (∑' k : ℕ, ‖lam (k + N)‖ₑ ^ p) ^ (1 / p))
        Filter.atTop (𝓝 ((0 : ℝ≥0∞) ^ (1 / p))) :=
      (ENNReal.continuous_rpow_const (y := 1 / p)).continuousAt.tendsto.comp htail_zero
    rw [ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp₀)] at h1
    simpa using ENNReal.Tendsto.const_mul h1
      (Or.inr (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow_zero
    (fun _ ↦ bot_le) hbound

end AtomicSeriesConvergence

end PaperLib
