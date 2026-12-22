/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicSobolev
public import PaperLib.Analysis.Complex.DiskSpace.TaylorSobolev
public import PaperLib.Analysis.Fourier.Pseudomeasure.CircleDistOps

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Periodic Sobolev Duality Product and Analytic Hardy--Sobolev Embeddings

Connects `Fourier.PeriodicDist 1 ℂ` (from
`PaperLib.Analysis.Fourier.Pseudomeasure.CircleDistOps`) with `MeasureTheory.PeriodicSobolev 1 s`
(from `PaperLib.Analysis.BourgainSpace.PeriodicSobolev`) and `TauCeti.CircleSobolev s ℂ`,
constructs the bilinear distributional Sobolev duality product `Fourier.prodSobolev` on
$W^{s,2}(\mathbb{T}) \times W^{-s,2}(\mathbb{T}) \to
\mathcal{D}'(\mathbb{T}_{2\pi}^1; \mathbb{C})$ via `MeasureTheory.japBracket_add_rpow_le`
(Peetre's inequality), proves $C^{\lfloor |s|\rfloor + 2}$ seminorm continuity and smooth
multiplication associativity, and establishes the Hardy space boundary distribution embedding
`Fourier.PeriodicDist.ofDiskHardySpace` together with the $W^{-(1/p - 1/2), 2}(\mathbb{T})$
estimate ($0 < p \le 2$) on `Complex.DiskHardySpace.ofMemDiskHardySpace`.

## Main declarations

* `MeasureTheory.PeriodicSobolev.w2Norm`, `MeasureTheory.PeriodicSobolev.toPeriodicDist`:
  unnormalized $(1 + n^2)^s$ weighted $\ell^2$ norm on `PeriodicSobolev 1 s` and canonical
  embedding into `Fourier.PeriodicDist 1 ℂ`.
* `Fourier.PeriodicDist.ext_circleFourierCoeff`, `Fourier.MemCircleSobolevDist`,
  `Fourier.circleSobolevNorm`: circle Fourier uniqueness, $W^{s,2}(\mathbb{T})$ membership and
  norm on `PeriodicDist 1 ℂ`, algebraic closure, order monotonicity, and equivalence with
  `MeasureTheory.PeriodicSobolev 1 s` and `TauCeti.CircleSobolev s ℂ`.
* `Fourier.peetre_rpow_div_le`, `Fourier.prodSobolev`,
  `Fourier.exists_norm_prodSobolev_apply_le`, `Fourier.memCircleSobolevDist_mulSmooth`,
  `Fourier.mulSmooth_prodSobolev`, `Fourier.prodSobolev_eq_ofCircleIntegrable_mul`: sharp Peetre
  inequality, distributional Sobolev duality product, seminorm continuity, smooth associativity,
  and $L^2(\mathbb{T}) \times L^2(\mathbb{T})$ compatibility.
* `Fourier.PeriodicDist.ofDiskHardySpace`, `Fourier.tendstoInDist_ofDiskHardySpace_radialSlice`,
  `Fourier.ofDiskHardySpace_diskFunction_eq_ofCircleIntegrable`,
  `Fourier.exists_circleSobolevNorm_ofDiskHardySpace_le`,
  `Complex.DiskHardySpace.toPeriodicSobolev`: Hardy space boundary distribution, radial-slice
  convergence, `TauCeti.HardySpace` compatibility, and the Hardy--Sobolev embedding ($0 < p \le 2$).

## References

* Thomas Ransford, *On the coefficient formula for de Branges-Rovnyak norms*, arXiv:2605.30114
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma one_le_one_add_sq (x : ℝ) : 1 ≤ 1 + x ^ 2 := by linarith [sq_nonneg x]

private lemma one_add_sq_rpow_pos (x s : ℝ) : 0 < (1 + x ^ 2) ^ s :=
  Real.rpow_pos_of_pos (one_add_sq_pos x) s

private lemma one_add_sq_rpow_nonneg (x s : ℝ) : 0 ≤ (1 + x ^ 2) ^ s :=
  (one_add_sq_rpow_pos x s).le

private lemma one_add_sq_le_one_add_abs_sq (x : ℝ) : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
  nlinarith [sq_abs x, abs_nonneg x]

private lemma one_add_abs_sq_le_two_mul (x : ℝ) : (1 + |x|) ^ 2 ≤ 2 * (1 + x ^ 2) := by
  nlinarith [sq_abs x, sq_nonneg (1 - |x|)]

private lemma japBracket_rpow_eq_one_add_sq (x r : ℝ) :
    MeasureTheory.japBracket x ^ r = (1 + x ^ 2) ^ (r / 2) := by
  rw [MeasureTheory.japBracket_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (one_add_sq_pos x).le, one_div_mul_eq_div]

private lemma scaledFreqWeight_one_two_mul (s : ℝ) (k : ℤ) :
    MeasureTheory.scaledFreqWeight 1 (2 * s) k = (1 + (k : ℝ) ^ 2) ^ s := by
  rw [MeasureTheory.scaledFreqWeight_apply, MeasureTheory.scaledFreq_one,
    japBracket_rpow_eq_one_add_sq, mul_div_cancel_left₀ s two_ne_zero]

private lemma norm_intVec_fin1 (k : Fin 1 → ℤ) : ‖Fourier.intVec k‖ = |(k 0 : ℝ)| := by
  have hsq : ‖Fourier.intVec k‖ ^ 2 = |(k 0 : ℝ)| ^ 2 := by
    rw [Fourier.norm_intVec_sq, Fin.sum_univ_one, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma exists_temperate_fin1_of_summable_sobolev {s : ℝ} {c : ℤ → ℂ}
    (hc : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2) :
    Fourier.IsTemperateFourier (fun k : Fin 1 → ℤ ↦ c (k 0)) := by
  let B : ℝ := ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2
  have hB : 0 ≤ B := tsum_nonneg fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (sq_nonneg _)
  let k₀ : ℕ := Nat.ceil (max (-s) 0)
  have hsk : -s ≤ (k₀ : ℝ) := (le_max_left (-s) 0).trans (Nat.le_ceil _)
  refine ⟨Real.sqrt B, k₀, Real.sqrt_nonneg B, fun k ↦ ?_⟩
  set n : ℤ := k 0
  rw [norm_intVec_fin1]
  have hle : (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2 ≤ B :=
    hc.le_tsum n (fun _ _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (sq_nonneg _))
  have hinv : ‖c n‖ ^ 2 ≤ B * (1 + (n : ℝ) ^ 2) ^ (-s) := by
    rw [Real.rpow_neg (one_add_sq_pos _).le, ← div_eq_mul_inv,
      le_div_iff₀ (one_add_sq_rpow_pos _ _)]
    linarith
  have hpow : (1 + (n : ℝ) ^ 2) ^ (-s) ≤ (1 + |(n : ℝ)|) ^ (2 * k₀) := by
    have h1 : (1 + (n : ℝ) ^ 2) ^ (-s) ≤ (1 + (n : ℝ) ^ 2) ^ (k₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq _) hsk
    have h2 : (1 + (n : ℝ) ^ 2) ^ (k₀ : ℝ) ≤ ((1 + |(n : ℝ)|) ^ 2) ^ (k₀ : ℝ) :=
      Real.rpow_le_rpow (one_add_sq_pos _).le (one_add_sq_le_one_add_abs_sq _) (Nat.cast_nonneg k₀)
    refine (h1.trans h2).trans_eq ?_
    rw [Real.rpow_natCast, ← pow_mul, mul_comm 2 k₀]
  have hsq : ‖c n‖ ^ 2 ≤ (Real.sqrt B * (1 + |(n : ℝ)|) ^ k₀) ^ 2 := by
    calc ‖c n‖ ^ 2 ≤ B * (1 + (n : ℝ) ^ 2) ^ (-s) := hinv
      _ ≤ B * (1 + |(n : ℝ)|) ^ (2 * k₀) := mul_le_mul_of_nonneg_left hpow hB
      _ = (Real.sqrt B * (1 + |(n : ℝ)|) ^ k₀) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hB, ← pow_mul, mul_comm k₀ 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg B) (pow_nonneg (by positivity) k₀)) two_ne_zero).1 hsq

private lemma memℓ2_periodicSobolev_one_of_summable {s : ℝ} {c : ℤ → ℂ}
    (hc : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2) :
    Memℓp (fun k : ℤ ↦
      ((2 * Real.pi * posScale 1) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight 1 s k : ℝ) • c k) 2 := by
  have h2pi : 0 < 2 * Real.pi * posScale 1 := by positivity [posScale_pos 1]
  refine (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have heq : (fun k : ℤ ↦
      ‖((2 * Real.pi * posScale 1) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight 1 s k : ℝ) • c k‖ ^ 2) =
      fun k : ℤ ↦ (2 * Real.pi)⁻¹ * ((1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) := funext fun k ↦ by
    have hnn : 0 ≤ (2 * Real.pi * posScale 1) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight 1 s k :=
      mul_nonneg (Real.rpow_nonneg h2pi.le _) (scaledFreqWeight_nonneg 1 s k)
    rw [norm_smul, Real.norm_of_nonneg hnn, mul_pow, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul h2pi.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      posScale_one, mul_one, scaledFreqWeight_apply, scaledFreq_one,
      ← Real.rpow_natCast (japBracket (k : ℝ) ^ s) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (japBracket_nonneg _), japBracket_rpow_eq_one_add_sq,
      show s * 2 / 2 = s by ring, mul_assoc]
  rw [heq]
  exact hc.mul_left (2 * Real.pi)⁻¹

/-! ### 1. `MeasureTheory.PeriodicSobolev` Unnormalized Norm and Distribution Embedding -/

namespace MeasureTheory

namespace PeriodicSobolev

/-- Unnormalized $(1 + n^2)^s$-weighted $\ell^2$ norm
`Real.sqrt (∑' n : ℤ, (1 + n^2)^s * ‖f.coeff n‖^2)` on `PeriodicSobolev 1 s`. -/
def w2Norm {s : ℝ} (f : PeriodicSobolev 1 s) : ℝ :=
  Real.sqrt (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖f.coeff n‖ ^ 2)

theorem w2Norm_def {s : ℝ} (f : PeriodicSobolev 1 s) :
    f.w2Norm = Real.sqrt (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖f.coeff n‖ ^ 2) := by rfl

theorem w2Norm_nonneg {s : ℝ} (f : PeriodicSobolev 1 s) : 0 ≤ f.w2Norm :=
  Real.sqrt_nonneg _

theorem w2Norm_sq {s : ℝ} (f : PeriodicSobolev 1 s) :
    f.w2Norm ^ 2 = ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖f.coeff n‖ ^ 2 := by
  rw [w2Norm_def]
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (sq_nonneg _))

private lemma summable_one_add_sq_norm_sq {s : ℝ} (f : PeriodicSobolev 1 s) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖f.coeff n‖ ^ 2 := by
  have h := (hasSum_norm_sq (L := 1) zero_lt_one f).summable.mul_left (2 * Real.pi)
  refine h.congr fun n ↦ ?_
  rw [mul_one, ← mul_assoc (2 * Real.pi), ← mul_assoc (2 * Real.pi),
    mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul, scaledFreqWeight_one_two_mul]

/-- Canonical embedding of `f : MeasureTheory.PeriodicSobolev 1 s` into
`Fourier.PeriodicDist 1 ℂ`. -/
def toPeriodicDist {s : ℝ} (f : PeriodicSobolev 1 s) : Fourier.PeriodicDist 1 ℂ :=
  Fourier.PeriodicDist.ofFourierCoeffs (fun k : Fin 1 → ℤ ↦ f.coeff (k 0))
    (exists_temperate_fin1_of_summable_sobolev (summable_one_add_sq_norm_sq f))

@[simp]
theorem fourierCoeffDist_toPeriodicDist {s : ℝ} (f : PeriodicSobolev 1 s) (k : Fin 1 → ℤ) :
    Fourier.fourierCoeffDist f.toPeriodicDist k = f.coeff (k 0) :=
  Fourier.fourierCoeffDist_ofFourierCoeffs _ _ k

end PeriodicSobolev

end MeasureTheory

/-! ### 2. Circle Sobolev Spaces on `Fourier.PeriodicDist 1 ℂ` and Bridges -/

namespace Fourier

/-- Circle Fourier uniqueness for 1D periodic distributions `PeriodicDist 1 E`. -/
theorem PeriodicDist.ext_circleFourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u v : PeriodicDist 1 E}
    (h : ∀ n : ℤ, fourierCoeffDist u (fun _ ↦ n) = fourierCoeffDist v (fun _ ↦ n)) :
    u = v :=
  PeriodicDist.ext_fourierCoeff fun k ↦ by
    have hk : k = fun _ ↦ k 0 := funext fun i ↦ by fin_cases i; rfl
    rw [hk]; exact h (k 0)

/-- Membership predicate for the periodic Sobolev space $W^{s,2}(\mathbb{T})$ ($s \in \mathbb{R}$)
inside `PeriodicDist 1 ℂ`: $\sum_{n \in \mathbb{Z}} (1 + n^2)^s \|\hat{u}(n)\|^2 < \infty$. -/
def MemCircleSobolevDist (s : ℝ) (u : PeriodicDist 1 ℂ) : Prop :=
  Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2

theorem memCircleSobolevDist_def (s : ℝ) (u : PeriodicDist 1 ℂ) :
    MemCircleSobolevDist s u ↔
      Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := by
  rfl

theorem memCircleSobolevDist_iff {s : ℝ} {u : PeriodicDist 1 ℂ} :
    MemCircleSobolevDist s u ↔
      Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := by
  rfl

theorem MemCircleSobolevDist.summable {s : ℝ} {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) :
    Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := hu

/-- The $W^{s,2}(\mathbb{T})$ Sobolev norm on `PeriodicDist 1 ℂ`:
$\|u\|_{W^{s,2}} = \left(\sum_{n \in \mathbb{Z}} (1 + n^2)^s \|\hat{u}(n)\|^2\right)^{1/2}$. -/
def circleSobolevNorm (s : ℝ) (u : PeriodicDist 1 ℂ) : ℝ :=
  Real.sqrt (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2)

theorem circleSobolevNorm_def (s : ℝ) (u : PeriodicDist 1 ℂ) :
    circleSobolevNorm s u =
      Real.sqrt (∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2) := by
  rfl

theorem circleSobolevNorm_nonneg (s : ℝ) (u : PeriodicDist 1 ℂ) : 0 ≤ circleSobolevNorm s u :=
  Real.sqrt_nonneg _

theorem circleSobolevNorm_sq {s : ℝ} {u : PeriodicDist 1 ℂ} (_hu : MemCircleSobolevDist s u) :
    circleSobolevNorm s u ^ 2 =
      ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := by
  rw [circleSobolevNorm_def]
  exact Real.sq_sqrt (tsum_nonneg fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (sq_nonneg _))

@[simp]
theorem memCircleSobolevDist_zero (s : ℝ) : MemCircleSobolevDist s (0 : PeriodicDist 1 ℂ) := by
  simp [memCircleSobolevDist_def]

@[simp]
theorem circleSobolevNorm_zero (s : ℝ) : circleSobolevNorm s (0 : PeriodicDist 1 ℂ) = 0 := by
  simp [circleSobolevNorm_def]

theorem MemCircleSobolevDist.neg {s : ℝ} {u : PeriodicDist 1 ℂ} (hu : MemCircleSobolevDist s u) :
    MemCircleSobolevDist s (-u) := by
  simpa [memCircleSobolevDist_def] using hu.summable

@[simp]
theorem circleSobolevNorm_neg (s : ℝ) (u : PeriodicDist 1 ℂ) :
    circleSobolevNorm s (-u) = circleSobolevNorm s u := by
  simp [circleSobolevNorm_def]

private lemma memCircleSobolevDist_cauchy_prod {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist s v) :
    Summable (fun n : ℤ ↦
      ((1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖) *
        ((1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist v (fun _ ↦ n)‖)) ∧
    ∑' n : ℤ,
        ((1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖) *
          ((1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist v (fun _ ↦ n)‖) ≤
      circleSobolevNorm s u * circleSobolevNorm s v := by
  let f : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖
  let g : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist v (fun _ ↦ n)‖
  have hsq_eq : ∀ n : ℤ, ∀ c : ℂ,
      ((1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖c‖) ^ (2 : ℝ) = (1 + (n : ℝ) ^ 2) ^ s * ‖c‖ ^ 2 :=
    fun n c ↦ by
      rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (s / 2)) 2,
        ← Real.rpow_mul (one_add_sq_pos _).le]
      norm_num
  have hf_sum : Summable fun n : ℤ ↦ f n ^ (2 : ℝ) := hu.summable.congr fun n ↦ (hsq_eq n _).symm
  have hg_sum : Summable fun n : ℤ ↦ g n ^ (2 : ℝ) := hv.summable.congr fun n ↦ (hsq_eq n _).symm
  obtain ⟨hs, hle⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (norm_nonneg _)) hf_sum hg_sum
  refine ⟨hs, hle.trans_eq ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, circleSobolevNorm_def, circleSobolevNorm_def]
  congr 3
  · exact funext fun n ↦ hsq_eq n _
  · exact funext fun n ↦ hsq_eq n _

theorem MemCircleSobolevDist.add {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist s v) :
    MemCircleSobolevDist s (u + v) := by
  rw [memCircleSobolevDist_iff]
  have hdom : Summable fun n : ℤ ↦
      2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2) +
        2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2) :=
    (hu.summable.mul_left 2).add (hv.summable.mul_left 2)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
  have htri : ‖fourierCoeffDist u (fun _ ↦ n) + fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 ≤
      2 * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 + 2 * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 := by
    have h1 := norm_add_le (fourierCoeffDist u (fun _ ↦ n)) (fourierCoeffDist v (fun _ ↦ n))
    have h2 : (‖fourierCoeffDist u (fun _ ↦ n)‖ + ‖fourierCoeffDist v (fun _ ↦ n)‖) ^ 2 ≤
        2 * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 +
          2 * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖fourierCoeffDist u (fun _ ↦ n)‖ - ‖fourierCoeffDist v (fun _ ↦ n)‖)]
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [fourierCoeffDist_add]
  exact (mul_le_mul_of_nonneg_left htri (one_add_sq_rpow_nonneg _ _)).trans_eq (by ring)

/-- Triangle inequality for `circleSobolevNorm`. -/
theorem circleSobolevNorm_add_le {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist s v) :
    circleSobolevNorm s (u + v) ≤ circleSobolevNorm s u + circleSobolevNorm s v := by
  obtain ⟨hcross_sum, hcross_le⟩ := memCircleSobolevDist_cauchy_prod hu hv
  let f : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖
  let g : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist v (fun _ ↦ n)‖
  have hpt : ∀ n : ℤ,
      (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (u + v) (fun _ ↦ n)‖ ^ 2 ≤
        (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 + 2 * (f n * g n) +
          (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 := fun n ↦ by
    have htri : ‖fourierCoeffDist (u + v) (fun _ ↦ n)‖ ^ 2 ≤
        (‖fourierCoeffDist u (fun _ ↦ n)‖ + ‖fourierCoeffDist v (fun _ ↦ n)‖) ^ 2 := by
      rw [fourierCoeffDist_add]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    have hsq : (1 + (n : ℝ) ^ 2) ^ (s / 2) * (1 + (n : ℝ) ^ 2) ^ (s / 2) =
        (1 + (n : ℝ) ^ 2) ^ s := by
      rw [← Real.rpow_add (one_add_sq_pos _), add_halves]
    calc (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (u + v) (fun _ ↦ n)‖ ^ 2
        ≤ (1 + (n : ℝ) ^ 2) ^ s *
            (‖fourierCoeffDist u (fun _ ↦ n)‖ + ‖fourierCoeffDist v (fun _ ↦ n)‖) ^ 2 :=
          mul_le_mul_of_nonneg_left htri (one_add_sq_rpow_nonneg _ _)
      _ = (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 +
            2 * ((1 + (n : ℝ) ^ 2) ^ (s / 2) * (1 + (n : ℝ) ^ 2) ^ (s / 2)) *
              ‖fourierCoeffDist u (fun _ ↦ n)‖ * ‖fourierCoeffDist v (fun _ ↦ n)‖ +
            (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 := by rw [hsq]; ring
      _ = _ := by dsimp [f, g]; ring
  have hrhs_sum : Summable fun n : ℤ ↦
      (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 + 2 * (f n * g n) +
        (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist v (fun _ ↦ n)‖ ^ 2 :=
    (hu.summable.add (hcross_sum.mul_left 2)).add hv.summable
  have htsum : ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (u + v) (fun _ ↦ n)‖ ^ 2 ≤
      (circleSobolevNorm s u + circleSobolevNorm s v) ^ 2 := by
    refine (Summable.tsum_le_tsum hpt (hu.add hv).summable hrhs_sum).trans ?_
    rw [Summable.tsum_add (hu.summable.add (hcross_sum.mul_left 2)) hv.summable,
      Summable.tsum_add hu.summable (hcross_sum.mul_left 2), tsum_mul_left,
      ← circleSobolevNorm_sq hu, ← circleSobolevNorm_sq hv]
    nlinarith
  rw [circleSobolevNorm_def]
  exact Real.sqrt_le_iff.mpr
    ⟨add_nonneg (circleSobolevNorm_nonneg _ _) (circleSobolevNorm_nonneg _ _), htsum⟩

theorem MemCircleSobolevDist.sub {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist s v) :
    MemCircleSobolevDist s (u - v) := by
  rw [sub_eq_add_neg]; exact hu.add hv.neg

theorem circleSobolevNorm_sub_le {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist s v) :
    circleSobolevNorm s (u - v) ≤ circleSobolevNorm s u + circleSobolevNorm s v := by
  rw [sub_eq_add_neg]
  simpa only [circleSobolevNorm_neg] using circleSobolevNorm_add_le hu hv.neg

theorem MemCircleSobolevDist.smul {s : ℝ} (c : ℂ) {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : MemCircleSobolevDist s (c • u) := by
  rw [memCircleSobolevDist_iff]
  have heq : (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (c • u) (fun _ ↦ n)‖ ^ 2) =
      fun n : ℤ ↦ ‖c‖ ^ 2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2) :=
    funext fun n ↦ by rw [fourierCoeffDist_smul, smul_eq_mul, norm_mul, mul_pow]; ring
  rw [heq]; exact hu.summable.mul_left (‖c‖ ^ 2)

theorem circleSobolevNorm_smul (s : ℝ) (c : ℂ) (u : PeriodicDist 1 ℂ) :
    circleSobolevNorm s (c • u) = ‖c‖ * circleSobolevNorm s u := by
  rw [circleSobolevNorm_def, circleSobolevNorm_def]
  have heq : (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (c • u) (fun _ ↦ n)‖ ^ 2) =
      fun n : ℤ ↦ ‖c‖ ^ 2 * ((1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2) :=
    funext fun n ↦ by rw [fourierCoeffDist_smul, smul_eq_mul, norm_mul, mul_pow]; ring
  rw [heq, tsum_mul_left, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

theorem MemCircleSobolevDist.conjDist {s : ℝ} {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : MemCircleSobolevDist s u.conjDist := by
  rw [memCircleSobolevDist_iff]
  have heq :
      (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u.conjDist (fun _ ↦ n)‖ ^ 2) =
      fun n : ℤ ↦
        (1 + ((-n : ℤ) : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ -n)‖ ^ 2 := funext fun n ↦ by
    have hneg : -(fun _ : Fin 1 ↦ n) = fun _ ↦ -n := rfl
    simp [fourierCoeffDist_conjDist, hneg]
  rw [heq]; exact (Equiv.neg ℤ).summable_iff.mpr hu.summable

@[simp]
theorem circleSobolevNorm_conjDist (s : ℝ) (u : PeriodicDist 1 ℂ) :
    circleSobolevNorm s u.conjDist = circleSobolevNorm s u := by
  rw [circleSobolevNorm_def, circleSobolevNorm_def]
  have heq :
      (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u.conjDist (fun _ ↦ n)‖ ^ 2) =
      fun n : ℤ ↦
        (1 + ((-n : ℤ) : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ -n)‖ ^ 2 := funext fun n ↦ by
    have hneg : -(fun _ : Fin 1 ↦ n) = fun _ ↦ -n := rfl
    simp [fourierCoeffDist_conjDist, hneg]
  rw [heq]
  exact congrArg Real.sqrt ((Equiv.neg ℤ).tsum_eq
    (fun m : ℤ ↦ (1 + (m : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ m)‖ ^ 2))

theorem circleSobolevNorm_eq_zero_iff {s : ℝ} {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : circleSobolevNorm s u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact circleSobolevNorm_zero s⟩
  have hsq : ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 = 0 := by
    rw [← circleSobolevNorm_sq hu, h]; norm_num
  refine PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_
  have hle : (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 ≤ 0 :=
    (hu.summable.le_tsum n (fun _ _ ↦ by positivity)).trans_eq hsq
  have heq0 : (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 = 0 :=
    le_antisymm hle (by positivity)
  rcases mul_eq_zero.mp heq0 with hpos | hfc
  · exact absurd hpos (one_add_sq_rpow_pos _ _).ne'
  · simpa using hfc

theorem MemCircleSobolevDist.mono {s t : ℝ} (hts : t ≤ s) {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : MemCircleSobolevDist t u :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun n ↦ mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq _) hts) (sq_nonneg _))
    hu.summable

theorem circleSobolevNorm_mono {s t : ℝ} (hts : t ≤ s) {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : circleSobolevNorm t u ≤ circleSobolevNorm s u := by
  rw [circleSobolevNorm_def, circleSobolevNorm_def]
  exact Real.sqrt_le_sqrt (Summable.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (one_le_one_add_sq (n : ℝ)) hts) (sq_nonneg _))
    (hu.mono hts).summable hu.summable)

/-- Any sequence with finite $W^{s,2}$ energy is the Fourier coefficient sequence of a unique
periodic distribution `u : PeriodicDist 1 ℂ` satisfying `MemCircleSobolevDist s u`. -/
theorem exists_of_summable_circleSobolev {s : ℝ} {c : ℤ → ℂ}
    (hc : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ s * ‖c n‖ ^ 2) :
    ∃ u : PeriodicDist 1 ℂ,
      MemCircleSobolevDist s u ∧ ∀ n : ℤ, fourierCoeffDist u (fun _ ↦ n) = c n := by
  let u : PeriodicDist 1 ℂ :=
    PeriodicDist.ofFourierCoeffs (fun k : Fin 1 → ℤ ↦ c (k 0))
      (exists_temperate_fin1_of_summable_sobolev hc)
  have hu_fc : ∀ n : ℤ, fourierCoeffDist u (fun _ ↦ n) = c n :=
    fun n ↦ fourierCoeffDist_ofFourierCoeffs _ _ (fun _ ↦ n)
  exact ⟨u, by rw [memCircleSobolevDist_iff]; simpa only [hu_fc] using hc, hu_fc⟩

/-! #### Bridges to `MeasureTheory.PeriodicSobolev 1 s` and `TauCeti.CircleSobolev s ℂ` -/

/-- Construct an element of `MeasureTheory.PeriodicSobolev 1 s` from `MemCircleSobolevDist s u`. -/
def MemCircleSobolevDist.toPeriodicSobolev {s : ℝ} {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : MeasureTheory.PeriodicSobolev 1 s where
  coeff n := fourierCoeffDist u (fun _ ↦ n)
  memℓ2 := memℓ2_periodicSobolev_one_of_summable hu.summable

@[simp]
theorem coeff_toPeriodicSobolev {s : ℝ} {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (n : ℤ) :
    hu.toPeriodicSobolev.coeff n = fourierCoeffDist u (fun _ ↦ n) := by rfl

theorem w2Norm_toPeriodicSobolev {s : ℝ} {u : PeriodicDist 1 ℂ} (hu : MemCircleSobolevDist s u) :
    hu.toPeriodicSobolev.w2Norm = circleSobolevNorm s u := by
  rw [MeasureTheory.PeriodicSobolev.w2Norm_def, circleSobolevNorm_def]
  simp only [coeff_toPeriodicSobolev]

theorem memCircleSobolevDist_toPeriodicDist {s : ℝ} (f : MeasureTheory.PeriodicSobolev 1 s) :
    MemCircleSobolevDist s f.toPeriodicDist := by
  rw [memCircleSobolevDist_iff]
  simpa only [MeasureTheory.PeriodicSobolev.fourierCoeffDist_toPeriodicDist] using
    f.summable_one_add_sq_norm_sq

theorem toPeriodicDist_injective (s : ℝ) :
    Function.Injective (MeasureTheory.PeriodicSobolev.toPeriodicDist (s := s)) := fun f g hfg ↦
  MeasureTheory.PeriodicSobolev.ext (funext fun n ↦ by
    rw [← MeasureTheory.PeriodicSobolev.fourierCoeffDist_toPeriodicDist f (fun _ ↦ n),
      ← MeasureTheory.PeriodicSobolev.fourierCoeffDist_toPeriodicDist g (fun _ ↦ n), hfg])

/-- A 1D periodic distribution lies in $W^{s,2}(\mathbb{T})$ iff it is `f.toPeriodicDist` for some
`f : MeasureTheory.PeriodicSobolev 1 s`. -/
theorem memCircleSobolevDist_iff_mem_periodicSobolev {s : ℝ} {u : PeriodicDist 1 ℂ} :
    MemCircleSobolevDist s u ↔
      ∃ f : MeasureTheory.PeriodicSobolev 1 s, f.toPeriodicDist = u := by
  refine ⟨fun hu ↦ ⟨hu.toPeriodicSobolev, PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_⟩,
    by rintro ⟨f, rfl⟩; exact memCircleSobolevDist_toPeriodicDist f⟩
  rw [MeasureTheory.PeriodicSobolev.fourierCoeffDist_toPeriodicDist, coeff_toPeriodicSobolev]

theorem circleSobolevNorm_toPeriodicDist {s : ℝ} (f : MeasureTheory.PeriodicSobolev 1 s) :
    circleSobolevNorm s f.toPeriodicDist = f.w2Norm := by
  rw [circleSobolevNorm_def, MeasureTheory.PeriodicSobolev.w2Norm_def]
  simp only [MeasureTheory.PeriodicSobolev.fourierCoeffDist_toPeriodicDist]

private lemma one_add_sq_rpow_le_circleWeight (s : ℝ) (n : ℤ) :
    (1 + (n : ℝ) ^ 2) ^ s ≤ (2 : ℝ) ^ |s| * TauCeti.CircleSobolev.weight (2 * s) n := by
  rw [TauCeti.CircleSobolev.weight_def,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |(n : ℝ)|), Real.rpow_two]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact (Real.rpow_le_rpow (one_add_sq_pos _).le (one_add_sq_le_one_add_abs_sq _) hs).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) (Real.one_le_rpow one_le_two hs))
  · rw [abs_of_neg hs]
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < (1 + |(n : ℝ)|) ^ 2)
      (one_add_abs_sq_le_two_mul (n : ℝ)) hs.le
    rw [Real.mul_rpow zero_le_two (one_add_sq_pos _).le] at h1
    have h2 : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
      rw [← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero]
    calc
      (1 + (n : ℝ) ^ 2) ^ s
          = (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ s * (1 + (n : ℝ) ^ 2) ^ s) := by
            linear_combination -(1 + (n : ℝ) ^ 2) ^ s * h2
      _ ≤ (2 : ℝ) ^ (-s) * ((1 + |(n : ℝ)|) ^ 2) ^ s :=
            mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma circleWeight_le_one_add_sq_rpow (s : ℝ) (n : ℤ) :
    TauCeti.CircleSobolev.weight (2 * s) n ≤ (2 : ℝ) ^ |s| * (1 + (n : ℝ) ^ 2) ^ s := by
  rw [TauCeti.CircleSobolev.weight_def,
    Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |(n : ℝ)|), Real.rpow_two]
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    exact (Real.rpow_le_rpow (by positivity) (one_add_abs_sq_le_two_mul _) hs).trans_eq
      (Real.mul_rpow zero_le_two (one_add_sq_pos _).le)
  · rw [abs_of_neg hs]
    exact (Real.rpow_le_rpow_of_nonpos (one_add_sq_pos _)
      (one_add_sq_le_one_add_abs_sq _) hs.le).trans
      (le_mul_of_one_le_left (one_add_sq_rpow_nonneg _ _)
        (Real.one_le_rpow one_le_two (by linarith)))

private lemma circleSobolev_temperate_fin1 {s : ℝ} (x : TauCeti.CircleSobolev s ℂ) :
    IsTemperateFourier (fun k : Fin 1 → ℤ ↦ x.coeff (k 0)) := by
  let k₀ : ℕ := Nat.ceil (max (-s) 0)
  have hsk : -s ≤ (k₀ : ℝ) := (le_max_left (-s) 0).trans (Nat.le_ceil _)
  refine ⟨‖x‖, k₀, norm_nonneg x, fun k ↦ ?_⟩
  rw [norm_intVec_fin1]
  have hn := x.norm_coeff_le (k 0)
  rw [TauCeti.CircleSobolev.weight_def] at hn
  have hpow : (1 + |(k 0 : ℝ)|) ^ (-s) ≤ (1 + |(k 0 : ℝ)|) ^ k₀ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (k 0 : ℝ)]) hsk
  exact hn.trans ((mul_le_mul_of_nonneg_right hpow (norm_nonneg x)).trans_eq (mul_comm _ _))

/-- Canonical embedding of `x : TauCeti.CircleSobolev s ℂ` into `PeriodicDist 1 ℂ`. -/
def PeriodicDist.ofCircleSobolev {s : ℝ} (x : TauCeti.CircleSobolev s ℂ) : PeriodicDist 1 ℂ :=
  PeriodicDist.ofFourierCoeffs (fun k : Fin 1 → ℤ ↦ x.coeff (k 0))
    (circleSobolev_temperate_fin1 x)

@[simp]
theorem fourierCoeffDist_ofCircleSobolev {s : ℝ} (x : TauCeti.CircleSobolev s ℂ)
    (k : Fin 1 → ℤ) :
    fourierCoeffDist (PeriodicDist.ofCircleSobolev x) k = x.coeff (k 0) :=
  fourierCoeffDist_ofFourierCoeffs _ _ k

theorem memCircleSobolevDist_ofCircleSobolev {s : ℝ} (x : TauCeti.CircleSobolev s ℂ) :
    MemCircleSobolevDist s (PeriodicDist.ofCircleSobolev x) := by
  rw [memCircleSobolevDist_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (x.hasSum_norm_sq.summable.mul_left ((2 : ℝ) ^ |s|))
  rw [fourierCoeffDist_ofCircleSobolev]
  exact (mul_le_mul_of_nonneg_right (one_add_sq_rpow_le_circleWeight s n) (sq_nonneg _)).trans_eq
    (by ring)

theorem ofCircleSobolev_injective (s : ℝ) :
    Function.Injective (PeriodicDist.ofCircleSobolev (s := s)) := fun x y hxy ↦
  TauCeti.CircleSobolev.ext (funext fun n ↦ by
    rw [← fourierCoeffDist_ofCircleSobolev x (fun _ ↦ n),
      ← fourierCoeffDist_ofCircleSobolev y (fun _ ↦ n), hxy])

/-- A 1D periodic distribution lies in $W^{s,2}(\mathbb{T})$ iff it lies in the image of
`TauCeti.CircleSobolev s ℂ` under `PeriodicDist.ofCircleSobolev`. -/
theorem memCircleSobolevDist_iff_mem_circleSobolev {s : ℝ} {u : PeriodicDist 1 ℂ} :
    MemCircleSobolevDist s u ↔
      ∃ x : TauCeti.CircleSobolev s ℂ, PeriodicDist.ofCircleSobolev x = u := by
  refine ⟨fun hu ↦ ?_, by rintro ⟨x, rfl⟩; exact memCircleSobolevDist_ofCircleSobolev x⟩
  have hsum_w : Summable fun n : ℤ ↦
      (TauCeti.CircleSobolev.weight s n * ‖fourierCoeffDist u (fun _ ↦ n)‖) ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_)
      (hu.summable.mul_left ((2 : ℝ) ^ |s|))
    have hsq : (TauCeti.CircleSobolev.weight s n * ‖fourierCoeffDist u (fun _ ↦ n)‖) ^ 2 =
        TauCeti.CircleSobolev.weight (2 * s) n * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := by
      rw [mul_pow, sq, ← TauCeti.CircleSobolev.weight_add, ← two_mul]
    rw [hsq]
    exact (mul_le_mul_of_nonneg_right (circleWeight_le_one_add_sq_rpow s n) (sq_nonneg _)).trans_eq
      (by ring)
  let x : TauCeti.CircleSobolev s ℂ :=
    ⟨fun n ↦ fourierCoeffDist u (fun _ ↦ n),
      (TauCeti.CircleSobolev.memℓp_weight_smul_iff _).2 hsum_w⟩
  exact ⟨x, PeriodicDist.ext_circleFourierCoeff fun n ↦
    fourierCoeffDist_ofCircleSobolev x (fun _ ↦ n)⟩

theorem circleSobolevNorm_ofCircleSobolev_le (s : ℝ) (x : TauCeti.CircleSobolev s ℂ) :
    circleSobolevNorm s (PeriodicDist.ofCircleSobolev x) ≤ (2 : ℝ) ^ (|s| / 2) * ‖x‖ := by
  have hsq : circleSobolevNorm s (PeriodicDist.ofCircleSobolev x) ^ 2 ≤
      ((2 : ℝ) ^ (|s| / 2) * ‖x‖) ^ 2 := by
    rw [circleSobolevNorm_sq (memCircleSobolevDist_ofCircleSobolev x), mul_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (|s| / 2)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul zero_le_two, show |s| / 2 * 2 = |s| by ring, x.norm_sq_eq_tsum,
      ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) (memCircleSobolevDist_ofCircleSobolev x).summable
      (x.hasSum_norm_sq.summable.mul_left _)
    rw [fourierCoeffDist_ofCircleSobolev]
    exact (mul_le_mul_of_nonneg_right (one_add_sq_rpow_le_circleWeight s n)
      (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (circleSobolevNorm_nonneg _ _) (by positivity) two_ne_zero).1 hsq

theorem norm_le_circleSobolevNorm_ofCircleSobolev (s : ℝ) (x : TauCeti.CircleSobolev s ℂ) :
    ‖x‖ ≤ (2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s (PeriodicDist.ofCircleSobolev x) := by
  have hsq : ‖x‖ ^ 2 ≤
      ((2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s (PeriodicDist.ofCircleSobolev x)) ^ 2 := by
    rw [x.norm_sq_eq_tsum, mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (|s| / 2)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul zero_le_two, show |s| / 2 * 2 = |s| by ring,
      circleSobolevNorm_sq (memCircleSobolevDist_ofCircleSobolev x), ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n ↦ ?_) x.hasSum_norm_sq.summable
      ((memCircleSobolevDist_ofCircleSobolev x).summable.mul_left _)
    rw [fourierCoeffDist_ofCircleSobolev]
    exact (mul_le_mul_of_nonneg_right (circleWeight_le_one_add_sq_rpow s n)
      (sq_nonneg _)).trans_eq (by ring)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (by positivity) (circleSobolevNorm_nonneg _ _)) two_ne_zero).1 hsq

/-! ### 3. Sharp Peetre Inequality and Distributional Sobolev Product ($s \in \mathbb{R}$) -/

private lemma sqrt_two_rpow_eq (r : ℝ) : (Real.sqrt 2) ^ r = (2 : ℝ) ^ (r / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, one_div_mul_eq_div]

private lemma one_add_add_sq_rpow_le (s x y : ℝ) :
    (1 + (x + y) ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + x ^ 2) ^ (|s| / 2) * (1 + y ^ 2) ^ (s / 2) := by
  have h := MeasureTheory.japBracket_add_rpow_le s x y
  rw [Real.mul_rpow (Real.sqrt_nonneg 2) (MeasureTheory.japBracket_nonneg x),
    sqrt_two_rpow_eq, japBracket_rpow_eq_one_add_sq, japBracket_rpow_eq_one_add_sq,
    japBracket_rpow_eq_one_add_sq] at h
  exact h

/-- **Sharp Peetre weight inequality** for all $s \in \mathbb{R}$ and $m, n \in \mathbb{Z}$,
derived from `MeasureTheory.japBracket_add_rpow_le`. -/
theorem peetre_rpow_div_le (s : ℝ) (m n : ℤ) :
    (1 + (n : ℝ) ^ 2) ^ (s / 2) / (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) := by
  have h := one_add_add_sq_rpow_le s (m : ℝ) (-((m - n : ℤ) : ℝ))
  have hadd : (m : ℝ) + -((m - n : ℤ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [hadd, neg_sq] at h
  exact (div_le_iff₀ (one_add_sq_rpow_pos _ _)).mpr h

private lemma peetre_rpow_mul_le (s : ℝ) (m n : ℤ) :
    (1 + (m : ℝ) ^ 2) ^ (s / 2) ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (|s| / 2) *
        (1 + (n : ℝ) ^ 2) ^ (s / 2) := by
  have h := one_add_add_sq_rpow_le s ((m - n : ℤ) : ℝ) (n : ℝ)
  have hadd : ((m - n : ℤ) : ℝ) + (n : ℝ) = (m : ℝ) := by push_cast; ring
  rwa [hadd] at h

private lemma summable_and_tsum_norm_fourierCoeffDist_mul_le {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) (m : ℤ) :
    Summable (fun n : ℤ ↦
      ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖) ∧
      ∑' n : ℤ, ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ ≤
        (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
          circleSobolevNorm s u * circleSobolevNorm (-s) v := by
  let a : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖
  let b : ℤ → ℝ := fun n ↦
    (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2) * ‖fourierCoeffDist v (fun _ ↦ m - n)‖
  have hsq_eq : ∀ (r : ℝ) (x : ℝ) (z : ℂ),
      ((1 + x ^ 2) ^ (r / 2) * ‖z‖) ^ (2 : ℝ) = (1 + x ^ 2) ^ r * ‖z‖ ^ 2 := fun r x z ↦ by
    rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((1 + x ^ 2) ^ (r / 2)) 2,
      ← Real.rpow_mul (one_add_sq_pos _).le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have ha_sq : ∀ n, a n ^ (2 : ℝ) =
      (1 + (n : ℝ) ^ 2) ^ s * ‖fourierCoeffDist u (fun _ ↦ n)‖ ^ 2 := fun n ↦ hsq_eq s _ _
  have hb_sq : ∀ n, b n ^ (2 : ℝ) =
      (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s) * ‖fourierCoeffDist v (fun _ ↦ m - n)‖ ^ 2 :=
    fun n ↦ by
      dsimp [b]
      exact hsq_eq (-s) ((m - n : ℤ) : ℝ) (fourierCoeffDist v (fun _ ↦ m - n))
  have ha_sum : Summable fun n : ℤ ↦ a n ^ (2 : ℝ) := hu.summable.congr fun n ↦ (ha_sq n).symm
  let e : ℤ ≃ ℤ := ⟨fun n ↦ m - n, fun n ↦ m - n, fun n ↦ by ring, fun n ↦ by ring⟩
  have hb_sum : Summable fun n : ℤ ↦ b n ^ (2 : ℝ) :=
    (e.summable_iff.mpr hv.summable).congr fun n ↦ (hb_sq n).symm
  obtain ⟨hab_sum, hab_le⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two
    (fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (one_add_sq_rpow_nonneg _ _) (norm_nonneg _)) ha_sum hb_sum
  let K : ℝ := (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2)
  have hK : 0 ≤ K := by positivity
  have hpt : ∀ n : ℤ,
      ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ ≤
        K * (a n * b n) := fun n ↦ by
    have hwt : ((1 + (n : ℝ) ^ 2) ^ (-s / 2) / (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2)) ≤ K := by
      simpa only [K, abs_neg] using peetre_rpow_div_le (-s) m n
    have hid : ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ =
        ((1 + (n : ℝ) ^ 2) ^ (-s / 2) / (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2)) * (a n * b n) := by
      have hn1 : (1 + (n : ℝ) ^ 2) ^ (-s / 2) * (1 + (n : ℝ) ^ 2) ^ (s / 2) = 1 := by
        rw [← Real.rpow_add (one_add_sq_pos _), neg_div, neg_add_cancel, Real.rpow_zero]
      have hn2 : (1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2) *
          ((1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2))⁻¹ = 1 :=
        mul_inv_cancel₀ (one_add_sq_rpow_pos _ _).ne'
      rw [norm_mul, div_eq_mul_inv]; dsimp [a, b]
      calc ‖fourierCoeffDist u (fun _ ↦ n)‖ * ‖fourierCoeffDist v (fun _ ↦ m - n)‖
          = ((1 + (n : ℝ) ^ 2) ^ (-s / 2) * (1 + (n : ℝ) ^ 2) ^ (s / 2)) *
              ((1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2) *
                ((1 + ((m - n : ℤ) : ℝ) ^ 2) ^ (-s / 2))⁻¹) *
              (‖fourierCoeffDist u (fun _ ↦ n)‖ * ‖fourierCoeffDist v (fun _ ↦ m - n)‖) := by
            rw [hn1, hn2, one_mul, one_mul]
        _ = _ := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right hwt (mul_nonneg (mul_nonneg (one_add_sq_rpow_nonneg _ _)
      (norm_nonneg _)) (mul_nonneg (one_add_sq_rpow_nonneg _ _) (norm_nonneg _)))
  have hsum_norm : Summable fun n : ℤ ↦
      ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt (hab_sum.mul_left K)
  refine ⟨hsum_norm, (Summable.tsum_le_tsum hpt hsum_norm (hab_sum.mul_left K)).trans ?_⟩
  have htsum_b : (∑' n : ℤ, b n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = circleSobolevNorm (-s) v := by
    simp_rw [hb_sq, ← Real.sqrt_eq_rpow]
    exact congrArg Real.sqrt
      (e.tsum_eq (fun k : ℤ ↦ (1 + (k : ℝ) ^ 2) ^ (-s) * ‖fourierCoeffDist v (fun _ ↦ k)‖ ^ 2))
  have htsum_a : (∑' n : ℤ, a n ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = circleSobolevNorm s u := by
    simp_rw [ha_sq, ← Real.sqrt_eq_rpow]; rfl
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hab_le hK).trans_eq ?_
  rw [htsum_a, htsum_b]; dsimp [K]; ring

theorem summable_fourierCoeffDist_mul_of_memCircleSobolev {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) (m : ℤ) :
    Summable fun n : ℤ ↦
      ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ :=
  (summable_and_tsum_norm_fourierCoeffDist_mul_le hu hv m).1

theorem tsum_norm_fourierCoeffDist_mul_le {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) (m : ℤ) :
    ∑' n : ℤ, ‖fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ ≤
      (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
        circleSobolevNorm s u * circleSobolevNorm (-s) v :=
  (summable_and_tsum_norm_fourierCoeffDist_mul_le hu hv m).2

private lemma prodSobolev_temperate_fin1 {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    IsTemperateFourier (fun k : Fin 1 → ℤ ↦
      ∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ k 0 - n)) := by
  let k₀ : ℕ := Nat.ceil |s|
  have hC : 0 ≤ (2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u * circleSobolevNorm (-s) v := by
    positivity [circleSobolevNorm_nonneg s u, circleSobolevNorm_nonneg (-s) v]
  refine ⟨(2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u * circleSobolevNorm (-s) v, k₀, hC, ?_⟩
  intro k
  set m : ℤ := k 0
  rw [norm_intVec_fin1]
  have h1 := (norm_tsum_le_tsum_norm
    (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv m)).trans
    (tsum_norm_fourierCoeffDist_mul_le hu hv m)
  have hpow : (1 + (m : ℝ) ^ 2) ^ (|s| / 2) ≤ (1 + |(m : ℝ)|) ^ k₀ := by
    have ha := Real.rpow_le_rpow (one_add_sq_pos _).le (one_add_sq_le_one_add_abs_sq (m : ℝ))
      (by positivity : 0 ≤ |s| / 2)
    have hb : ((1 + |(m : ℝ)|) ^ 2) ^ (|s| / 2) = (1 + |(m : ℝ)|) ^ |s| := by
      rw [← Real.rpow_natCast (1 + |(m : ℝ)|) 2, Nat.cast_ofNat,
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |(m : ℝ)|)]; congr 1; ring
    have hc : (1 + |(m : ℝ)|) ^ |s| ≤ (1 + |(m : ℝ)|) ^ (k₀ : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (m : ℝ)]) (Nat.le_ceil |s|)
    exact ((ha.trans_eq hb).trans hc).trans_eq (Real.rpow_natCast _ _)
  exact (h1.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hpow hC)

/-- Distributional duality product $W^{s,2}(\mathbb{T}) \times W^{-s,2}(\mathbb{T}) \to
\mathcal{D}'(\mathbb{T}_{2\pi}^1; \mathbb{C})$ defined by Fourier convolution
$\widehat{u \cdot_s v}(m) = \sum_{n \in \mathbb{Z}} \hat{u}(n) \hat{v}(m - n)$. -/
def prodSobolev {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) : PeriodicDist 1 ℂ :=
  PeriodicDist.ofFourierCoeffs
    (fun k : Fin 1 → ℤ ↦
      ∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ k 0 - n))
    (prodSobolev_temperate_fin1 hu hv)

@[simp]
theorem fourierCoeffDist_prodSobolev {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) (m : ℤ) :
    fourierCoeffDist (prodSobolev hu hv) (fun _ ↦ m) =
      ∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n) :=
  fourierCoeffDist_ofFourierCoeffs _ _ (fun _ ↦ m)

theorem eq_prodSobolev_iff {s : ℝ} {u v w : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    w = prodSobolev hu hv ↔
      ∀ m : ℤ, fourierCoeffDist w (fun _ ↦ m) =
        ∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n) :=
  ⟨fun h m ↦ h ▸ fourierCoeffDist_prodSobolev hu hv m, fun h ↦
    PeriodicDist.ext_circleFourierCoeff fun m ↦
      (h m).trans (fourierCoeffDist_prodSobolev hu hv m).symm⟩

/-- Quantitative $C^{\lfloor |s| \rfloor + 2}$ seminorm continuity estimate for `prodSobolev`. -/
theorem exists_norm_prodSobolev_apply_le (s : ℝ) :
    ∃ C > 0, ∀ {u v : PeriodicDist 1 ℂ} (hu : MemCircleSobolevDist s u)
      (hv : MemCircleSobolevDist (-s) v) (ψ : SmoothTwoPiFun 1),
      ‖prodSobolev hu hv ψ‖ ≤
        C * circleSobolevNorm s u * circleSobolevNorm (-s) v *
          ∑ j ∈ Finset.range (Nat.floor |s| + 3), smoothSupNorm (smoothAngDeriv j ψ) := by
  let k : ℕ := Nat.floor |s|
  let p : ℝ := ((k : ℝ) + 2) - |s|
  have hp : 1 < p := by dsimp [p]; linarith [Nat.lt_floor_add_one |s|]
  let w : ℤ → ℝ := fun m ↦ if m = 0 then 1 else (2 : ℝ) ^ (|s| / 2) * |(m : ℝ)| ^ (-p)
  have hw_nonneg : ∀ m : ℤ, 0 ≤ w m := fun m ↦ by dsimp [w]; split_ifs <;> positivity
  have hw_sum : Summable w :=
    ((Real.summable_abs_int_rpow hp).mul_left ((2 : ℝ) ^ (|s| / 2))).congr_cofinite
      ((Filter.eventually_cofinite_ne 0).mono fun m hm ↦ by simp [w, hm])
  have hwt_pos : 0 < ∑' m : ℤ, w m :=
    lt_of_lt_of_le (by simp [w]) (hw_sum.le_tsum 0 (fun m _ ↦ hw_nonneg m))
  refine ⟨(2 : ℝ) ^ (|s| / 2) * ∑' m : ℤ, w m, by positivity, fun {u v} hu hv ψ ↦ ?_⟩
  let Sψ : ℝ := ∑ j ∈ Finset.range (k + 3), smoothSupNorm (smoothAngDeriv j ψ)
  have hSψ_nn : 0 ≤ Sψ := Finset.sum_nonneg fun j _ ↦ smoothSupNorm_nonneg _
  have hfc_bd : ∀ m : ℤ,
      (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ ≤
        w m * Sψ := fun m ↦ by
    by_cases hm : m = 0
    · subst hm
      have h0 : smoothSupNorm ψ ≤ Sψ := by
        simpa only [smoothAngDeriv_zero] using Finset.single_le_sum
          (fun j _ ↦ smoothSupNorm_nonneg (smoothAngDeriv j ψ))
          (Finset.mem_range.mpr (Nat.zero_lt_succ _))
      simpa [w] using (norm_fourierCoeff_circleFunOfSmooth_le_smoothSupNorm ψ 0).trans h0
    · have hm_pos : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      have hsq_le : 1 + (m : ℝ) ^ 2 ≤ 2 * |(m : ℝ)| ^ 2 := by
        have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm
        rw [← sq_abs (m : ℝ)]; nlinarith
      have h1 : (1 + (m : ℝ) ^ 2) ^ (|s| / 2) ≤ (2 : ℝ) ^ (|s| / 2) * |(m : ℝ)| ^ |s| := by
        refine (Real.rpow_le_rpow (one_add_sq_pos _).le hsq_le (by positivity)).trans_eq ?_
        rw [Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast |(m : ℝ)| 2,
          Nat.cast_ofNat, ← Real.rpow_mul hm_pos.le]; congr 2; ring
      have hk2 : smoothSupNorm (smoothAngDeriv (k + 2) ψ) ≤ Sψ :=
        Finset.single_le_sum (fun j _ ↦ smoothSupNorm_nonneg (smoothAngDeriv j ψ))
          (Finset.mem_range.mpr (Nat.lt_succ_self (k + 2)))
      have h2 : ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ ≤
          |(m : ℝ)| ^ (-((k : ℝ) + 2)) * Sψ := by
        have hpow := (pow_mul_norm_fourierCoeff_circleFunOfSmooth_le ψ (k + 2) (-m)).trans hk2
        rw [Int.cast_neg, abs_neg, ← Real.rpow_natCast |(m : ℝ)| (k + 2),
          Nat.cast_add, Nat.cast_ofNat] at hpow
        have hrpow_pos : 0 < |(m : ℝ)| ^ ((k : ℝ) + 2) := Real.rpow_pos_of_pos hm_pos _
        rw [Real.rpow_neg hm_pos.le, inv_mul_eq_div, le_div_iff₀ hrpow_pos]
        simpa [mul_comm] using hpow
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      have hexp : |(m : ℝ)| ^ |s| * |(m : ℝ)| ^ (-((k : ℝ) + 2)) = |(m : ℝ)| ^ (-p) := by
        rw [← Real.rpow_add hm_pos]; congr 1; dsimp [p]; ring
      refine hmul.trans_eq ?_; simp only [w, hm, ↓reduceIte]
      linear_combination Sψ * (2 : ℝ) ^ (|s| / 2) * hexp
  have hdom_sum : Summable fun m : ℤ ↦
      ((2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u * circleSobolevNorm (-s) v * Sψ) * w m :=
    hw_sum.mul_left _
  have hm_bound : ∀ m : ℤ,
      ‖fourierCoeffDist (prodSobolev hu hv) (fun _ ↦ m) *
          AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ ≤
        ((2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u * circleSobolevNorm (-s) v * Sψ) * w m :=
    fun m ↦ by
      rw [norm_mul, fourierCoeffDist_prodSobolev]
      have hcoeff := (norm_tsum_le_tsum_norm
        (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv m)).trans
        (tsum_norm_fourierCoeffDist_mul_le hu hv m)
      have hm1 := mul_le_mul hcoeff (hfc_bd m) (by positivity)
        (by positivity [circleSobolevNorm_nonneg s u, circleSobolevNorm_nonneg (-s) v])
      have hc_pos : 0 < (1 + (m : ℝ) ^ 2) ^ (|s| / 2) := one_add_sq_rpow_pos _ _
      refine le_of_mul_le_mul_left ?_ hc_pos
      calc (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * (‖∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) *
              fourierCoeffDist v (fun _ ↦ m - n)‖ *
            ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖)
          = ‖∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ m - n)‖ *
              ((1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
                ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖) := by ring
        _ ≤ (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * circleSobolevNorm s u *
              circleSobolevNorm (-s) v * (w m * Sψ) := hm1
        _ = (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * (((2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u *
              circleSobolevNorm (-s) v * Sψ) * w m) := by ring
  have hnorm_sum : Summable fun m : ℤ ↦
      ‖fourierCoeffDist (prodSobolev hu hv) (fun _ ↦ m) *
        AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hm_bound hdom_sum
  calc ‖prodSobolev hu hv ψ‖
      = ‖∑' m : ℤ, fourierCoeffDist (prodSobolev hu hv) (fun _ ↦ m) *
          AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ := by
        rw [PeriodicDist.apply_eq_tsum_fourierCoeffDist_circle (prodSobolev hu hv) ψ]
    _ ≤ ∑' m : ℤ, ‖fourierCoeffDist (prodSobolev hu hv) (fun _ ↦ m) *
          AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-m)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℤ, ((2 : ℝ) ^ (|s| / 2) * circleSobolevNorm s u *
          circleSobolevNorm (-s) v * Sψ) * w m := Summable.tsum_le_tsum hm_bound hnorm_sum hdom_sum
    _ = ((2 : ℝ) ^ (|s| / 2) * ∑' m : ℤ, w m) * circleSobolevNorm s u *
          circleSobolevNorm (-s) v * Sψ := by rw [tsum_mul_left]; ring

theorem prodSobolev_neg_left {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev hu.neg hv = -prodSobolev hu hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_neg, neg_mul, tsum_neg]

theorem prodSobolev_add_left {s : ℝ} {u₁ u₂ v : PeriodicDist 1 ℂ}
    (hu₁ : MemCircleSobolevDist s u₁) (hu₂ : MemCircleSobolevDist s u₂)
    (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev (hu₁.add hu₂) hv = prodSobolev hu₁ hv + prodSobolev hu₂ hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_add, add_mul]
    exact (summable_fourierCoeffDist_mul_of_memCircleSobolev hu₁ hv m).of_norm.tsum_add
      (summable_fourierCoeffDist_mul_of_memCircleSobolev hu₂ hv m).of_norm

theorem prodSobolev_sub_left {s : ℝ} {u₁ u₂ v : PeriodicDist 1 ℂ}
    (hu₁ : MemCircleSobolevDist s u₁) (hu₂ : MemCircleSobolevDist s u₂)
    (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev (hu₁.sub hu₂) hv = prodSobolev hu₁ hv - prodSobolev hu₂ hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_sub, sub_mul]
    exact (summable_fourierCoeffDist_mul_of_memCircleSobolev hu₁ hv m).of_norm.tsum_sub
      (summable_fourierCoeffDist_mul_of_memCircleSobolev hu₂ hv m).of_norm

theorem prodSobolev_smul_left {s : ℝ} (c : ℂ) {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev (hu.smul c) hv = c • prodSobolev hu hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_smul, smul_eq_mul, mul_assoc,
      tsum_mul_left]

theorem prodSobolev_neg_right {s : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev hu hv.neg = -prodSobolev hu hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_neg, mul_neg, tsum_neg]

theorem prodSobolev_add_right {s : ℝ} {u v₁ v₂ : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv₁ : MemCircleSobolevDist (-s) v₁)
    (hv₂ : MemCircleSobolevDist (-s) v₂) :
    prodSobolev hu (hv₁.add hv₂) = prodSobolev hu hv₁ + prodSobolev hu hv₂ :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_add, mul_add]
    exact (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv₁ m).of_norm.tsum_add
      (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv₂ m).of_norm

theorem prodSobolev_sub_right {s : ℝ} {u v₁ v₂ : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv₁ : MemCircleSobolevDist (-s) v₁)
    (hv₂ : MemCircleSobolevDist (-s) v₂) :
    prodSobolev hu (hv₁.sub hv₂) = prodSobolev hu hv₁ - prodSobolev hu hv₂ :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_sub, mul_sub]
    exact (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv₁ m).of_norm.tsum_sub
      (summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv₂ m).of_norm

theorem prodSobolev_smul_right {s : ℝ} (c : ℂ) {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    prodSobolev hu (hv.smul c) = c • prodSobolev hu hv :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by
    simp only [fourierCoeffDist_prodSobolev, fourierCoeffDist_smul, smul_eq_mul, mul_left_comm,
      tsum_mul_left]

theorem prodSobolev_congr_order {s₁ s₂ : ℝ} {u v : PeriodicDist 1 ℂ}
    (hu₁ : MemCircleSobolevDist s₁ u) (hv₁ : MemCircleSobolevDist (-s₁) v)
    (hu₂ : MemCircleSobolevDist s₂ u) (hv₂ : MemCircleSobolevDist (-s₂) v) :
    prodSobolev hu₁ hv₁ = prodSobolev hu₂ hv₂ :=
  PeriodicDist.ext_circleFourierCoeff fun m ↦ by simp

/-- Rapid Fourier coefficient decay against arbitrary $(1 + j^2)^r$ weights for
`α : SmoothTwoPiFun 1`. -/
theorem summable_norm_fourierCoeff_circleFunOfSmooth_mul_rpow (α : SmoothTwoPiFun 1) (r : ℝ) :
    Summable fun j : ℤ ↦
      ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ * (1 + (j : ℝ) ^ 2) ^ r := by
  let k : ℕ := Nat.ceil (max (2 * r) 0)
  have h2rk : 2 * r ≤ (k : ℝ) := (le_max_left (2 * r) 0).trans (Nat.le_ceil _)
  let C : ℝ := (2 : ℝ) ^ k * smoothSupNorm (smoothAngDeriv (k + 2) α)
  let g : ℤ → ℝ := fun j ↦
    if j = 0 then ‖AddCircle.fourierCoeff (circleFunOfSmooth α) 0‖ else C * |(j : ℝ)| ^ (-2 : ℝ)
  have hC : 0 ≤ C := by dsimp [C]; positivity [smoothSupNorm_nonneg (smoothAngDeriv (k + 2) α)]
  have hg_sum : Summable g :=
    ((Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2)).mul_left C).congr_cofinite
      ((Filter.eventually_cofinite_ne 0).mono fun j hj ↦ by simp [g, hj])
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun j ↦ ?_) hg_sum
  by_cases hj : j = 0
  · subst hj; simp [g]
  · have hj_pos : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj)
    have hj_ge1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hrpow_le : (1 + (j : ℝ) ^ 2) ^ r ≤ (2 : ℝ) ^ k * |(j : ℝ)| ^ k := by
      rcases le_or_gt 0 r with hr | hr
      · have h1 : (1 + (j : ℝ) ^ 2) ^ r ≤ ((1 + |(j : ℝ)|) ^ 2) ^ r :=
          Real.rpow_le_rpow (one_add_sq_pos _).le (one_add_sq_le_one_add_abs_sq _) hr
        have h2 : ((1 + |(j : ℝ)|) ^ 2) ^ r = (1 + |(j : ℝ)|) ^ (2 * r) := by
          rw [← Real.rpow_natCast (1 + |(j : ℝ)|) 2, Nat.cast_ofNat,
            ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + |(j : ℝ)|)]
        have h3 : (1 + |(j : ℝ)|) ^ (2 * r) ≤ (1 + |(j : ℝ)|) ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) h2rk
        exact ((h1.trans_eq h2).trans h3).trans_eq (Real.rpow_natCast _ _) |>.trans
          ((pow_le_pow_left₀ (by positivity) (by linarith) k).trans_eq (mul_pow _ _ _))
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (one_le_one_add_sq _) hr.le).trans
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hj_ge1))
    have hdiv : |(j : ℝ)| ^ k * ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ ≤
        smoothSupNorm (smoothAngDeriv (k + 2) α) * |(j : ℝ)| ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hj_pos.le,
        Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hj_pos)]
      calc |(j : ℝ)| ^ k * ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ * |(j : ℝ)| ^ 2
          = |(j : ℝ)| ^ (k + 2) * ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ := by
            rw [pow_add]; ring
        _ ≤ smoothSupNorm (smoothAngDeriv (k + 2) α) :=
            pow_mul_norm_fourierCoeff_circleFunOfSmooth_le α (k + 2) j
    simp only [g, hj, ↓reduceIte]
    calc ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ * (1 + (j : ℝ) ^ 2) ^ r
        ≤ ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖ * ((2 : ℝ) ^ k * |(j : ℝ)| ^ k) :=
          mul_le_mul_of_nonneg_left hrpow_le (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (|(j : ℝ)| ^ k * ‖AddCircle.fourierCoeff (circleFunOfSmooth α) j‖) := by
          ring
      _ ≤ (2 : ℝ) ^ k * (smoothSupNorm (smoothAngDeriv (k + 2) α) * |(j : ℝ)| ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (by positivity)
      _ = C * |(j : ℝ)| ^ (-2 : ℝ) := by dsimp [C]; ring

private lemma mulSmooth_memCircleSobolevDist_terms {s : ℝ} (φ : SmoothTwoPiFun 1)
    {u : PeriodicDist 1 ℂ} (hu : MemCircleSobolevDist s u) (m : ℤ) :
    let a : ℤ → ℝ := fun k ↦
      (2 : ℝ) ^ (|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (|s| / 2) *
        ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) k‖
    let b : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖
    Summable (fun n : ℤ ↦
        ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) * fourierCoeffDist u (fun _ ↦ n)‖) ∧
      (1 + (m : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m)‖ ^ 2 ≤
        (∑' k : ℤ, a k) * ∑' n : ℤ, a (m - n) * b n ^ 2 := by
  intro a b
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun _ ↦ by dsimp [a]; positivity
  have hb_nn : ∀ n : ℤ, 0 ≤ b n := fun _ ↦ by dsimp [b]; positivity
  have ha_sum : Summable a := by
    refine ((summable_norm_fourierCoeff_circleFunOfSmooth_mul_rpow φ (|s| / 2)).mul_left
      ((2 : ℝ) ^ (|s| / 2))).congr fun k ↦ ?_
    dsimp [a]; ring
  have hb_sq_sum : Summable fun n : ℤ ↦ b n ^ 2 :=
    hu.summable.congr fun n ↦ by
      dsimp [b]
      rw [mul_pow, ← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (s / 2)) 2,
        Nat.cast_ofNat, ← Real.rpow_mul (one_add_sq_pos _).le, div_mul_cancel₀ s two_ne_zero]
  let A : ℝ := ∑' k : ℤ, a k
  have hA_nn : 0 ≤ A := tsum_nonneg ha_nn
  have ha_shift : Summable fun n : ℤ ↦ a (m - n) := (Equiv.subLeft m).summable_iff.mpr ha_sum
  have hg_sum : Summable fun n : ℤ ↦ (Real.sqrt (a (m - n)) * b n) ^ (2 : ℝ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (hb_sq_sum.mul_left A)
    rw [Real.rpow_two, mul_pow, Real.sq_sqrt (ha_nn _)]
    exact mul_le_mul_of_nonneg_right (ha_sum.le_tsum (m - n) fun _ _ ↦ ha_nn _) (sq_nonneg _)
  obtain ⟨hfg_sum, hfg_le⟩ := Real.summable_and_inner_le_Lp_mul_Lq_tsum_of_nonneg
    Real.HolderConjugate.two_two (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (hb_nn _))
    (ha_shift.congr fun n ↦ by rw [Real.rpow_two, Real.sq_sqrt (ha_nn _)]) hg_sum
  have hab_sum : Summable fun n : ℤ ↦ a (m - n) * b n :=
    hfg_sum.congr fun n ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha_nn _)]
  have hpt : ∀ n : ℤ,
      (1 + (m : ℝ) ^ 2) ^ (s / 2) *
          ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) * fourierCoeffDist u (fun _ ↦ n)‖ ≤
        a (m - n) * b n := fun n ↦ by
    rw [norm_mul]
    have hp := mul_le_mul_of_nonneg_right (peetre_rpow_mul_le s m n)
      (mul_nonneg (norm_nonneg (AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n)))
        (norm_nonneg (fourierCoeffDist u (fun _ ↦ n))))
    refine hp.trans_eq ?_
    dsimp [a, b]; ring
  have hwt_pos : 0 < (1 + (m : ℝ) ^ 2) ^ (s / 2) := one_add_sq_rpow_pos _ _
  have hterm_sum : Summable fun n : ℤ ↦
      ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) * fourierCoeffDist u (fun _ ↦ n)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (hab_sum.mul_left ((1 + (m : ℝ) ^ 2) ^ (s / 2))⁻¹)
    rw [← div_eq_inv_mul, le_div_iff₀ hwt_pos, mul_comm _ ((1 + (m : ℝ) ^ 2) ^ (s / 2))]
    exact hpt n
  refine ⟨hterm_sum, ?_⟩
  have hlin : (1 + (m : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m)‖ ≤
      ∑' n : ℤ, a (m - n) * b n := by
    rw [fourierCoeffDist_mulSmooth_circle]
    calc
      (1 + (m : ℝ) ^ 2) ^ (s / 2) *
          ‖∑' n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) *
              fourierCoeffDist u (fun _ ↦ n)‖
          ≤ (1 + (m : ℝ) ^ 2) ^ (s / 2) *
              ∑' n : ℤ, ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) *
                  fourierCoeffDist u (fun _ ↦ n)‖ :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hterm_sum) hwt_pos.le
      _ = ∑' n : ℤ, (1 + (m : ℝ) ^ 2) ^ (s / 2) *
            ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - n) *
                fourierCoeffDist u (fun _ ↦ n)‖ := tsum_mul_left.symm
      _ ≤ ∑' n : ℤ, a (m - n) * b n :=
        Summable.tsum_le_tsum hpt (hterm_sum.mul_left _) hab_sum
  have hcs : (∑' n : ℤ, a (m - n) * b n) ^ 2 ≤ A * ∑' n : ℤ, a (m - n) * b n ^ 2 := by
    have hfg_eq1 : (∑' n : ℤ, Real.sqrt (a (m - n)) * (Real.sqrt (a (m - n)) * b n)) =
        ∑' n : ℤ, a (m - n) * b n :=
      tsum_congr fun n ↦ by rw [← mul_assoc, Real.mul_self_sqrt (ha_nn _)]
    have hfg_eq2 : (∑' n : ℤ, Real.sqrt (a (m - n)) ^ (2 : ℝ)) = A := by
      simp_rw [Real.rpow_two, Real.sq_sqrt (ha_nn _)]
      exact (Equiv.subLeft m).tsum_eq a
    have hfg_eq3 : (∑' n : ℤ, (Real.sqrt (a (m - n)) * b n) ^ (2 : ℝ)) =
        ∑' n : ℤ, a (m - n) * b n ^ 2 :=
      tsum_congr fun n ↦ by rw [Real.rpow_two, mul_pow, Real.sq_sqrt (ha_nn _)]
    rw [hfg_eq1, hfg_eq2, hfg_eq3] at hfg_le
    have hsq := pow_le_pow_left₀ (tsum_nonneg fun n ↦ mul_nonneg (ha_nn _) (hb_nn _)) hfg_le 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hA_nn, Real.sq_sqrt (tsum_nonneg fun n ↦ mul_nonneg (ha_nn _) (sq_nonneg _))]
  have hlhs_sq : (1 + (m : ℝ) ^ 2) ^ s * ‖fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m)‖ ^ 2 =
      ((1 + (m : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist (u.mulSmooth φ) (fun _ ↦ m)‖) ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 + (m : ℝ) ^ 2) ^ (s / 2)) 2, Nat.cast_ofNat,
      ← Real.rpow_mul (one_add_sq_pos _).le, div_mul_cancel₀ s two_ne_zero]
  rw [hlhs_sq]
  exact (pow_le_pow_left₀ (by positivity) hlin 2).trans hcs

/-- Smooth multiplication preserves `MemCircleSobolevDist s`. -/
theorem memCircleSobolevDist_mulSmooth {s : ℝ} (φ : SmoothTwoPiFun 1) {u : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) : MemCircleSobolevDist s (u.mulSmooth φ) := by
  rw [memCircleSobolevDist_iff]
  let a : ℤ → ℝ := fun k ↦
    (2 : ℝ) ^ (|s| / 2) * (1 + (k : ℝ) ^ 2) ^ (|s| / 2) *
      ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) k‖
  let b : ℤ → ℝ := fun n ↦ (1 + (n : ℝ) ^ 2) ^ (s / 2) * ‖fourierCoeffDist u (fun _ ↦ n)‖
  have ha_nn : ∀ k : ℤ, 0 ≤ a k := fun _ ↦ by dsimp [a]; positivity
  have ha_sum : Summable a := by
    refine ((summable_norm_fourierCoeff_circleFunOfSmooth_mul_rpow φ (|s| / 2)).mul_left
      ((2 : ℝ) ^ (|s| / 2))).congr fun k ↦ by dsimp [a]; ring
  have hb_sq_sum : Summable fun n : ℤ ↦ b n ^ 2 := hu.summable.congr fun n ↦ by
    dsimp [b]
    rw [mul_pow, ← Real.rpow_natCast ((1 + (n : ℝ) ^ 2) ^ (s / 2)) 2,
      Nat.cast_ofNat, ← Real.rpow_mul (one_add_sq_pos _).le, div_mul_cancel₀ s two_ne_zero]
  have hprod_base : Summable fun p : ℤ × ℤ ↦ a p.1 * b p.2 ^ 2 := by
    refine (summable_prod_of_nonneg fun p ↦ mul_nonneg (ha_nn p.1) (sq_nonneg (b p.2))).mpr
      ⟨fun k ↦ hb_sq_sum.mul_left (a k), ?_⟩
    simp_rw [tsum_mul_left]; exact ha_sum.mul_right (∑' n : ℤ, b n ^ 2)
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 - p.2, p.2), fun q ↦ (q.1 + q.2, q.2),
      fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
  have hconv_sum : Summable fun m : ℤ ↦ ∑' n : ℤ, a (m - n) * b n ^ 2 :=
    ((summable_prod_of_nonneg fun p ↦ mul_nonneg (ha_nn (p.1 - p.2)) (sq_nonneg (b p.2))).mp
      (e.summable_iff.mpr hprod_base)).2
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (fun m ↦ (mulSmooth_memCircleSobolevDist_terms φ hu m).2)
    (hconv_sum.mul_left (∑' k : ℤ, a k))

/-- Associativity of smooth multiplication with `prodSobolev`. -/
theorem mulSmooth_prodSobolev {s : ℝ} (φ : SmoothTwoPiFun 1) {u v : PeriodicDist 1 ℂ}
    (hu : MemCircleSobolevDist s u) (hv : MemCircleSobolevDist (-s) v) :
    (prodSobolev hu hv).mulSmooth φ = prodSobolev (memCircleSobolevDist_mulSmooth φ hu) hv := by
  refine PeriodicDist.ext_circleFourierCoeff fun m ↦ ?_
  let G : ℤ × ℤ → ℂ := fun p ↦
    AddCircle.fourierCoeff (circleFunOfSmooth φ) p.1 * fourierCoeffDist u (fun _ ↦ p.2) *
      fourierCoeffDist v (fun _ ↦ m - p.1 - p.2)
  have hG_norm_sum : Summable fun p : ℤ × ℤ ↦ ‖G p‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun a ↦ ?_, ?_⟩
    · refine ((summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv (m - a)).mul_left
        ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖).congr fun n ↦ ?_
      dsimp [G]; rw [norm_mul, norm_mul, norm_mul, sub_sub, add_comm a n, ← sub_sub]; ring
    · let C : ℝ := (2 : ℝ) ^ |s| * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
        circleSobolevNorm s u * circleSobolevNorm (-s) v
      have hC_nn : 0 ≤ C := by
        positivity [circleSobolevNorm_nonneg s u, circleSobolevNorm_nonneg (-s) v]
      have hdom : Summable fun a : ℤ ↦
          C * (‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ * (1 + (a : ℝ) ^ 2) ^ (|s| / 2)) :=
        (summable_norm_fourierCoeff_circleFunOfSmooth_mul_rpow φ (|s| / 2)).mul_left C
      refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun a ↦ ?_) hdom
      have hrow : ∑' n : ℤ, ‖G (a, n)‖ =
          ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ *
            ∑' n : ℤ, ‖fourierCoeffDist u (fun _ ↦ n) *
              fourierCoeffDist v (fun _ ↦ (m - a) - n)‖ := by
        rw [← tsum_mul_left]; refine tsum_congr fun n ↦ ?_
        dsimp [G]; rw [norm_mul, norm_mul, norm_mul, sub_sub, add_comm a n, ← sub_sub]; ring
      have hpe : (1 + ((m - a : ℤ) : ℝ) ^ 2) ^ (|s| / 2) ≤
          (2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * (1 + (a : ℝ) ^ 2) ^ (|s| / 2) := by
        have hp := one_add_add_sq_rpow_le |s| (m : ℝ) (-(a : ℝ))
        have hadd : (m : ℝ) + -(a : ℝ) = ((m - a : ℤ) : ℝ) := by push_cast; ring
        rwa [hadd, abs_of_nonneg (abs_nonneg s), neg_sq] at hp
      have h2eq : (2 : ℝ) ^ (|s| / 2) * (2 : ℝ) ^ (|s| / 2) = (2 : ℝ) ^ |s| := by
        rw [← Real.rpow_add zero_lt_two, add_halves]
      calc ∑' n : ℤ, ‖G (a, n)‖
          ≤ ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ *
              ((2 : ℝ) ^ (|s| / 2) * (1 + ((m - a : ℤ) : ℝ) ^ 2) ^ (|s| / 2) *
                circleSobolevNorm s u * circleSobolevNorm (-s) v) := by
            rw [hrow]; exact mul_le_mul_of_nonneg_left
              (tsum_norm_fourierCoeffDist_mul_le hu hv (m - a)) (norm_nonneg _)
        _ ≤ ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ *
              ((2 : ℝ) ^ (|s| / 2) * ((2 : ℝ) ^ (|s| / 2) * (1 + (m : ℝ) ^ 2) ^ (|s| / 2) *
                (1 + (a : ℝ) ^ 2) ^ (|s| / 2)) *
                circleSobolevNorm s u * circleSobolevNorm (-s) v) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpe (by positivity))
              (circleSobolevNorm_nonneg s u)) (circleSobolevNorm_nonneg (-s) v)) (norm_nonneg _)
        _ = C * (‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ *
              (1 + (a : ℝ) ^ 2) ^ (|s| / 2)) := by
            dsimp [C]
            linear_combination (1 + (m : ℝ) ^ 2) ^ (|s| / 2) * (1 + (a : ℝ) ^ 2) ^ (|s| / 2) *
              circleSobolevNorm s u * circleSobolevNorm (-s) v *
              ‖AddCircle.fourierCoeff (circleFunOfSmooth φ) a‖ * h2eq
  have hG_sum : Summable G := hG_norm_sum.of_norm
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    ⟨fun p ↦ (p.1 - p.2, p.2), fun q ↦ (q.1 + q.2, q.2),
      fun ⟨_, _⟩ ↦ by ext <;> simp, fun ⟨_, _⟩ ↦ by ext <;> simp⟩
  have hGe_sum : Summable (G ∘ e) := e.summable_iff.mpr hG_sum
  have hlhs : fourierCoeffDist ((prodSobolev hu hv).mulSmooth φ) (fun _ ↦ m) =
      ∑' p : ℤ × ℤ, G p := by
    rw [fourierCoeffDist_mulSmooth_circle]; simp_rw [fourierCoeffDist_prodSobolev]
    have h1 : (∑' k : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - k) *
          ∑' n : ℤ, fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ k - n)) =
        ∑' k : ℤ, ∑' n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - k) *
          (fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ k - n)) :=
      tsum_congr fun k ↦
        ((summable_fourierCoeffDist_mul_of_memCircleSobolev hu hv k).of_norm.tsum_mul_left _).symm
    have h2 : (∑' k : ℤ, ∑' n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (m - k) *
          (fourierCoeffDist u (fun _ ↦ n) * fourierCoeffDist v (fun _ ↦ k - n))) =
        ∑' k : ℤ, ∑' n : ℤ, G (m - k, n) :=
      tsum_congr fun k ↦ tsum_congr fun n ↦ by dsimp [G]; rw [mul_assoc, sub_sub_cancel]
    exact ((h1.trans h2).trans ((Equiv.subLeft m).tsum_eq fun a : ℤ ↦ ∑' n : ℤ, G (a, n))).trans
      hG_sum.tsum_prod.symm
  have hrhs :
      fourierCoeffDist (prodSobolev (memCircleSobolevDist_mulSmooth φ hu) hv) (fun _ ↦ m) =
        ∑' p : ℤ × ℤ, G p := by
    rw [fourierCoeffDist_prodSobolev]; simp_rw [fourierCoeffDist_mulSmooth_circle]
    have h1 : (∑' l : ℤ, (∑' n : ℤ, AddCircle.fourierCoeff (circleFunOfSmooth φ) (l - n) *
            fourierCoeffDist u (fun _ ↦ n)) * fourierCoeffDist v (fun _ ↦ m - l)) =
        ∑' l : ℤ, ∑' n : ℤ, (G ∘ e) (l, n) := by
      refine tsum_congr fun l ↦ ?_
      rw [← ((mulSmooth_memCircleSobolevDist_terms φ hu l).1.of_norm.tsum_mul_right _)]
      refine tsum_congr fun n ↦ ?_
      dsimp [G, e]; rw [show m - (l - n) - n = m - l by ring]
    exact (h1.trans hGe_sum.tsum_prod.symm).trans (e.tsum_eq G)
  exact hlhs.trans hrhs.symm

/-- Convergence in `circleSobolevNorm s` implies weak-$\ast$ convergence of `prodSobolev`. -/
theorem tendstoInDist_prodSobolev_of_tendsto_circleSobolevNorm_left {α : Type*} {s : ℝ}
    {u : α → PeriodicDist 1 ℂ} {u₀ v : PeriodicDist 1 ℂ} {l : Filter α}
    (hu : ∀ i, MemCircleSobolevDist s (u i)) (hu₀ : MemCircleSobolevDist s u₀)
    (hv : MemCircleSobolevDist (-s) v)
    (hlim : Filter.Tendsto (fun i ↦ circleSobolevNorm s (u i - u₀)) l (𝓝 0)) :
    PeriodicDist.TendstoInDist (fun i ↦ prodSobolev (hu i) hv) l (prodSobolev hu₀ hv) := by
  obtain ⟨C, -, hbd⟩ := exists_norm_prodSobolev_apply_le s
  rw [PeriodicDist.tendstoInDist_iff]; intro ψ; rw [tendsto_iff_norm_sub_tendsto_zero]
  let Sψ : ℝ := ∑ j ∈ Finset.range (Nat.floor |s| + 3), smoothSupNorm (smoothAngDeriv j ψ)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_)
    (by simpa using hlim.const_mul (C * circleSobolevNorm (-s) v * Sψ))
  have hsub : prodSobolev (hu i) hv ψ - prodSobolev hu₀ hv ψ =
      prodSobolev ((hu i).sub hu₀) hv ψ := by
    rw [prodSobolev_sub_left (hu i) hu₀ hv, PeriodicDist.sub_apply]
  rw [hsub]; exact (hbd ((hu i).sub hu₀) hv ψ).trans_eq (by dsimp [Sψ]; ring)

/-- Every $L^2(\mathbb{T})$ function defines a distribution in $W^{0,2}(\mathbb{T})$. -/
theorem memCircleSobolevDist_zero_of_memLp {f : UnitAddCircle → ℂ}
    (hf : MemLp f 2 (AddCircle.haarAddCircle (T := 1))) :
    MemCircleSobolevDist 0 (PeriodicDist.ofCircleIntegrable (hf.integrable one_le_two)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [memCircleSobolevDist_iff]
  simp only [Real.rpow_zero, one_mul, fourierCoeffDist_ofCircleIntegrable]
  exact (AddCircle.hasSum_sq_fourierCoeff (hf.toLp f)).summable.congr fun n ↦ by
    rw [AddCircle.fourierCoeff_congr_ae hf.coeFn_toLp]

/-- On $L^2(\mathbb{T}) \times L^2(\mathbb{T})$, `prodSobolev` agrees with the $L^1(\mathbb{T})$
pointwise product distribution. -/
theorem prodSobolev_eq_ofCircleIntegrable_mul {f g : UnitAddCircle → ℂ}
    (hf : MemLp f 2 (AddCircle.haarAddCircle (T := 1)))
    (hg : MemLp g 2 (AddCircle.haarAddCircle (T := 1))) :
    prodSobolev (memCircleSobolevDist_zero_of_memLp hf)
        ((memCircleSobolevDist_zero_of_memLp hg).mono (le_of_eq neg_zero)) =
      PeriodicDist.ofCircleIntegrable (hf.integrable_mul hg) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine PeriodicDist.ext_circleFourierCoeff fun m ↦ ?_
  rw [fourierCoeffDist_prodSobolev, fourierCoeffDist_ofCircleIntegrable]
  simp_rw [fourierCoeffDist_ofCircleIntegrable]
  exact (MeasureTheory.MemLp.hasSum_fourierCoeff_mul hf hg m).tsum_eq

/-! ### 4. Analytic Hardy Space Embedding and Hardy--Sobolev Bounds ($0 < p \le 2$) -/

private lemma diskTaylorCoeff_temperate_fin1 {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) :
    IsTemperateFourier (fun k : Fin 1 → ℤ ↦
      if 0 ≤ k 0 then Complex.diskTaylorCoeff φ (k 0).toNat else 0) := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_norm_diskTaylorCoeff_le p
  let k₀ : ℕ := Nat.ceil (1 / p)
  have hC0 : 0 ≤ C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ :=
    mul_nonneg hC.le (Complex.DiskHardySpace.norm_nonneg_of_pos _)
  refine ⟨C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖, k₀, hC0, fun k ↦ ?_⟩
  set n : ℤ := k 0
  rw [norm_intVec_fin1]; dsimp only; split_ifs with hn
  · have hpow : ((n.toNat : ℝ) + 1) ^ (1 / p) ≤ (1 + |(n : ℝ)|) ^ k₀ := by
      rw [show (n.toNat : ℝ) = (n : ℝ) from by exact_mod_cast Int.toNat_of_nonneg hn,
        abs_of_nonneg (by exact_mod_cast hn : (0 : ℝ) ≤ (n : ℝ)), add_comm, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [(by exact_mod_cast hn : (0 : ℝ) ≤ n)])
        (Nat.le_ceil _)
    exact (hbd φ hφ n.toNat).trans <|
      (by ring : C * ((n.toNat : ℝ) + 1) ^ (1 / p) * _ = _).trans_le
        (mul_le_mul_of_nonneg_left hpow hC0)
  · rw [norm_zero]; exact mul_nonneg hC0 (pow_nonneg (by linarith [abs_nonneg (n : ℝ)]) k₀)

/-- Canonical boundary distribution in `PeriodicDist 1 ℂ` of a Hardy function `φ ∈ H^p(𝔻)`
($0 < p < \infty$). -/
def PeriodicDist.ofDiskHardySpace {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) : PeriodicDist 1 ℂ :=
  PeriodicDist.ofFourierCoeffs
    (fun k : Fin 1 → ℤ ↦ if 0 ≤ k 0 then Complex.diskTaylorCoeff φ (k 0).toNat else 0)
    (diskTaylorCoeff_temperate_fin1 hφ)

theorem fourierCoeffDist_ofDiskHardySpace {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) (n : ℤ) :
    fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ n) =
      if 0 ≤ n then Complex.diskTaylorCoeff φ n.toNat else 0 :=
  fourierCoeffDist_ofFourierCoeffs _ _ (fun _ ↦ n)

@[simp]
theorem fourierCoeffDist_ofDiskHardySpace_natCast {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) (n : ℕ) :
    fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ (n : ℤ)) =
      Complex.diskTaylorCoeff φ n := by
  simp [fourierCoeffDist_ofDiskHardySpace]

@[simp]
theorem fourierCoeffDist_ofDiskHardySpace_neg {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) {n : ℤ} (hn : n < 0) :
    fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ n) = 0 := by
  simp [fourierCoeffDist_ofDiskHardySpace, hn.not_ge]

private lemma fourierCoeff_radialSlice_diskTaylor {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℤ) :
    AddCircle.fourierCoeff (circleFunOfSmooth (radialSlice hφ hr0 hr1)) n =
      if 0 ≤ n then (r : ℂ) ^ n.toNat * Complex.diskTaylorCoeff φ n.toNat else 0 := by
  rw [fourierCoeff_radialSlice hφ hr0 hr1 n]
  split_ifs with hn
  · rw [Complex.diskTaylorCoeff_def, div_eq_inv_mul, mul_comm ((n.toNat.factorial : ℂ)⁻¹)]
  · rfl

/-- Radial slices $t \mapsto \varphi(r e^{2\pi i t})$ of `φ ∈ H^p(𝔻)` converge distributionally in
`PeriodicDist 1 ℂ` to `PeriodicDist.ofDiskHardySpace hφ` as $r \to 1^-$. -/
theorem tendstoInDist_ofDiskHardySpace_radialSlice {φ : ℂ → ℂ} {p : ℝ}
    (hφ : Complex.MemDiskHardySpace φ p) :
    PeriodicDist.TendstoInDist
      (fun r : ℝ ↦
        if h : 0 ≤ r ∧ r < 1 then
          PeriodicDist.ofCircleIntegrable
            (integrable_circleFunOfSmooth (radialSlice hφ.differentiableOn h.1 h.2))
        else 0)
      (𝓝[<] (1 : ℝ)) (PeriodicDist.ofDiskHardySpace hφ) := by
  rw [PeriodicDist.tendstoInDist_iff]
  intro ψ
  let term : ℝ → ℤ → ℂ := fun r n ↦
    if 0 ≤ n then
      (r : ℂ) ^ n.toNat * Complex.diskTaylorCoeff φ n.toNat *
        AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)
    else 0
  let target : ℤ → ℂ := fun n ↦
    fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ n) *
      AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)
  let bound : ℤ → ℝ := fun n ↦ ‖target n‖
  obtain ⟨C, k, _, hbd⟩ := isTemperateFourier_fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ)
  have hbound_sum : Summable bound := by
    have hdec : Summable fun n : ℤ ↦
        C * (‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)‖ * (1 + (n : ℝ) ^ 2) ^ (k : ℝ)) :=
      (((Equiv.neg ℤ).summable_iff.mpr
        (summable_norm_fourierCoeff_circleFunOfSmooth_mul_rpow ψ (k : ℝ))).mul_left C).congr
        fun n ↦ by simp
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdec
    dsimp [bound, target]
    have hbdn := hbd (fun _ ↦ n)
    rw [norm_intVec_fin1] at hbdn
    have h1n : (1 + |(n : ℝ)|) ^ k ≤ (1 + (n : ℝ) ^ 2) ^ (k : ℝ) := by
      have hle : |(n : ℝ)| ≤ (n : ℝ) ^ 2 := by
        by_cases hn0 : n = 0
        · subst hn0; simp
        · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
          nlinarith [sq_abs (n : ℝ), abs_nonneg (n : ℝ)]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg k)
    rw [norm_mul]
    calc ‖fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ n)‖ *
          ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)‖
        ≤ (C * (1 + |(n : ℝ)|) ^ k) * ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)‖ :=
          mul_le_mul_of_nonneg_right hbdn (norm_nonneg _)
      _ ≤ (C * (1 + (n : ℝ) ^ 2) ^ (k : ℝ)) *
            ‖AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1n (by linarith [hbd (fun _ ↦ 0)])) (norm_nonneg _)
      _ = _ := by ring
  have ht_lim : ∀ n : ℤ,
      Filter.Tendsto (fun r : ℝ ↦ term r n) (𝓝[<] (1 : ℝ)) (𝓝 (target n)) := fun n ↦ by
    by_cases hn : 0 ≤ n
    · have hcont : Continuous fun r : ℝ ↦
          (r : ℂ) ^ n.toNat * Complex.diskTaylorCoeff φ n.toNat *
            AddCircle.fourierCoeff (circleFunOfSmooth ψ) (-n) := by fun_prop
      have h1 := (hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      refine h1.congr' (Filter.Eventually.of_forall fun r ↦ by simp [term, hn]) |>.trans_eq ?_
      simp [target, fourierCoeffDist_ofDiskHardySpace, hn]
    · simp only [term, target, fourierCoeffDist_ofDiskHardySpace, hn, ↓reduceIte, zero_mul]
      exact tendsto_const_nhds
  have ht_bd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ n : ℤ, ‖term r n‖ ≤ bound n := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr n
    dsimp [term, bound, target]; split_ifs with hn
    · simp only [fourierCoeffDist_ofDiskHardySpace, hn, ↓reduceIte, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      rw [mul_assoc]; exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ hr.1.le hr.2.le)
    · rw [norm_zero]; exact norm_nonneg _
  have hlim := tendsto_tsum_of_dominated_convergence hbound_sum ht_lim ht_bd
  rw [((PeriodicDist.ofDiskHardySpace hφ).apply_eq_tsum_fourierCoeffDist_circle ψ).symm] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have hmem : 0 ≤ r ∧ r < 1 := ⟨hr.1.le, hr.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hmem), PeriodicDist.apply_eq_tsum_fourierCoeffDist_circle]
  refine tsum_congr fun n ↦ ?_
  rw [fourierCoeffDist_ofCircleIntegrable,
    fourierCoeff_radialSlice_diskTaylor hφ.differentiableOn hmem.1 hmem.2]
  dsimp [term]; split_ifs <;> simp

/-- Compatibility between `PeriodicDist.ofDiskHardySpace` and `PeriodicDist.ofCircleIntegrable`
for `x : TauCeti.HardySpace` via its analytic disc extension `x.diskFunction`. -/
theorem ofDiskHardySpace_diskFunction_eq_ofCircleIntegrable (x : TauCeti.HardySpace) :
    PeriodicDist.ofDiskHardySpace (Complex.memDiskHardySpace_diskFunction x) =
      PeriodicDist.ofCircleIntegrable
        ((MeasureTheory.Lp.memLp (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))).integrable
          one_le_two) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine PeriodicDist.ext_circleFourierCoeff fun n ↦ ?_
  rw [fourierCoeffDist_ofCircleIntegrable]
  rcases lt_or_ge n 0 with hn | hn
  · rw [fourierCoeffDist_ofDiskHardySpace_neg _ hn, TauCeti.HardySpace.fourierCoeff_eq_zero x hn]
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [fourierCoeffDist_ofDiskHardySpace_natCast]
    have hfps := TauCeti.HardySpace.hasFPowerSeriesOnBall_diskFunction x
    have hsmul := hfps.factorial_smul 1 m
    rw [← iteratedDeriv_eq_iteratedFDeriv, FormalMultilinearSeries.ofScalars_apply_eq,
      one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hsmul
    rw [Complex.diskTaylorCoeff_def, ← hsmul]
    have hm0 : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm0]

/-- **Hardy--Sobolev embedding ($0 < p \le 2$):** every `φ ∈ H^p(𝔻)` embeds into
$W^{-(1/p - 1/2), 2}(\mathbb{T})$ with `circleSobolevNorm` controlled by
`C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖`. -/
theorem exists_circleSobolevNorm_ofDiskHardySpace_le {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) :
    ∃ C > 0, ∀ (φ : ℂ → ℂ) (hφ : Complex.MemDiskHardySpace φ p),
      MemCircleSobolevDist (-(1 / p - 1 / 2)) (PeriodicDist.ofDiskHardySpace hφ) ∧
        circleSobolevNorm (-(1 / p - 1 / 2)) (PeriodicDist.ofDiskHardySpace hφ) ≤
          C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖ := by
  obtain ⟨C, hC, hbd⟩ := Complex.exists_hardy_taylor_sobolev_bound hp₀ hp₂
  refine ⟨C, hC, fun φ hφ ↦ ?_⟩
  obtain ⟨hsum_nat, hnorm_le⟩ := hbd φ hφ
  let s : ℝ := 1 / p - 1 / 2
  let f : ℤ → ℝ := fun n ↦
    (1 + (n : ℝ) ^ 2) ^ (-s) *
      ‖fourierCoeffDist (PeriodicDist.ofDiskHardySpace hφ) (fun _ ↦ n)‖ ^ 2
  have hsupp : ∀ n : ℤ, n ∉ Set.range (Nat.cast : ℕ → ℤ) → f n = 0 := fun n hn ↦ by
    have hlt : n < 0 := by
      by_contra hge; push Not at hge
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hge; exact hn ⟨m, rfl⟩
    dsimp [f]; rw [fourierCoeffDist_ofDiskHardySpace_neg hφ hlt, norm_zero, zero_pow two_ne_zero,
      mul_zero]
  have hhasSum : HasSum f (∑' m : ℕ, f m) :=
    (Nat.cast_injective.hasSum_iff hsupp).mp (hsum_nat.congr fun m ↦ by simp [f, s]).hasSum
  refine ⟨hhasSum.summable, ?_⟩
  rw [circleSobolevNorm_def]
  have htsum : (∑' n : ℤ, f n) =
      ∑' m : ℕ, (1 + (m : ℝ) ^ 2) ^ (-s) * ‖Complex.diskTaylorCoeff φ m‖ ^ 2 := by
    rw [hhasSum.tsum_eq]; exact tsum_congr fun m ↦ by simp [f]
  change Real.sqrt (∑' n : ℤ, f n) ≤ C * ‖Complex.DiskHardySpace.ofMemDiskHardySpace hφ‖
  rw [htsum]; exact hnorm_le

theorem memCircleSobolevDist_ofDiskHardySpace {p : ℝ} (hp₂ : p ≤ 2) {φ : ℂ → ℂ}
    (hφ : Complex.MemDiskHardySpace φ p) :
    MemCircleSobolevDist (-(1 / p - 1 / 2)) (PeriodicDist.ofDiskHardySpace hφ) :=
  let ⟨_, _, hC⟩ := exists_circleSobolevNorm_ofDiskHardySpace_le hφ.pos hp₂
  (hC φ hφ).1

end Fourier

/-! ### 5. Direct `Complex.DiskHardySpace` to `MeasureTheory.PeriodicSobolev` Embedding -/

namespace Complex

namespace DiskHardySpace

private lemma memDiskHardySpace_of_diskHardySpace {p : ℝ} (hp₀ : 0 < p) (f : DiskHardySpace p) :
    MemDiskHardySpace f p := by
  refine ⟨f.differentiableOn, hp₀, ‖f‖, norm_nonneg_of_pos f, fun r hr ↦ ?_⟩
  have heq : diskIntegralMeanLp p r f = radialMean p f r ^ (1 / p) := by
    rw [diskIntegralMeanLp_def, radialMean_eq_intervalIntegral,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    congr 3; ext θ; rw [mul_comm (θ : ℂ) Complex.I]
  rw [heq]
  exact (Real.rpow_le_rpow (radialMean_nonneg p f r) (radialMean_le_norm_rpow_of_pos hp₀ f hr)
    (one_div_pos.mpr hp₀).le).trans_eq (by
    rw [← Real.rpow_mul (norm_nonneg_of_pos f), mul_one_div_cancel hp₀.ne', Real.rpow_one])

/-- Embed `f : Complex.DiskHardySpace p` ($0 < p \le 2$) into
`MeasureTheory.PeriodicSobolev 1 (-(1 / p - 1 / 2))`. -/
def toPeriodicSobolev {p : ℝ} (hp₀ : 0 < p) (hp₂ : p ≤ 2) (f : DiskHardySpace p) :
    MeasureTheory.PeriodicSobolev 1 (-(1 / p - 1 / 2)) :=
  (Fourier.memCircleSobolevDist_ofDiskHardySpace hp₂
    (memDiskHardySpace_of_diskHardySpace hp₀ f)).toPeriodicSobolev

end DiskHardySpace

end Complex

end
