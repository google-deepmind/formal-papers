/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HigherOrderElliptic.HalfSpaceCorrector
public import PaperLib.Analysis.HigherOrderElliptic.PoissonMultiplier

/-!
# Tangential Slice Trace Sources and Poisson Multiplier `L^p` Bounds

This module defines the tangential trace-source Schwartz operator `traceSourceSchwartz` arising
from the fundamental-theorem-of-calculus boundary trace representation on `(0, ∞)` and proves
scale-invariant tangential `L^p(ℝ^d)` estimates (`1 < p < ∞`) uniformly in `μ > 0` for both
`d ≥ 1` (via the Hörmander–Mikhlin theorem `mihlinLpCLM`) and `d = 0` (direct scalar kernel
bounds):

1. `HigherOrderElliptic.exists_const_eLpNorm_traceSourceSchwartz_le`: bounds the `L^p(ℝ^d)` norm
   of `traceSourceSchwartz d m μ j v s` by the weighted Sobolev slice sum
   `∑_{|γ| ≤ 2m} μ^{2m - |γ|} ‖∂^γ v(·, s)‖_{L^p(ℝ^d)}`.
2. `HigherOrderElliptic.exists_const_eLpNorm_poissonTraceMultiplier_apply_le`: bounds the
   `L^p(ℝ^d)` norm of the tangential Fourier multiplier `poissonTraceMultiplier` by
   `C_P / (t + s) · ‖ψ‖_{L^p(ℝ^d)}` uniformly in `μ, t, s > 0`.

All proofs use standard Lean axioms.

## Main declarations

* `HigherOrderElliptic.hasTemperateGrowth_freqScale_pow`.
* `HigherOrderElliptic.traceSourceSchwartz`,
  `HigherOrderElliptic.fourier_traceSourceSchwartz_apply`.
* `HigherOrderElliptic.exists_const_eLpNorm_traceSourceSchwartz_le`.
* `HigherOrderElliptic.exists_const_eLpNorm_poissonTraceMultiplier_apply_le`.

## References

* Jakub Siemianowski, *Brezis--Kato Type Regularity Results for Higher Order Elliptic
  Operators*, arXiv:2202.11408 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace HigherOrderElliptic

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal FourierTransform NNReal Real SchwartzMap Topology

private lemma hasTemperateGrowth_tangentialCoordMul {d : ℕ} (i : Fin d) :
    Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) :=
  (Function.HasTemperateGrowth.const _).mul
    (Complex.ofRealCLM.comp (EuclideanSpace.proj i)).hasTemperateGrowth

private lemma freqScale_eq_two_pi_mul_bessel {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) :
    (freqScale ξ' μ : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) *
        ((((μ / (2 * Real.pi)) ^ 2 + ‖ξ'‖ ^ 2) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul]; congr 1
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [freqScale_def, ← Real.sqrt_eq_rpow, norm_smul, Real.norm_of_nonneg h2π.le]
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
  rw [mul_pow (2 * Real.pi) (Real.sqrt _), Real.sq_sqrt (by positivity)]
  field_simp; ring

private lemma freqScale_decomposition {d : ℕ} (ξ' : EuclideanSpace ℝ (Fin d))
    {μ : ℝ} (hμ : 0 < μ) :
    (freqScale ξ' μ : ℂ) =
      (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
          besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') +
      ∑ i : Fin d, ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) *
        ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
          besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') := by
  have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  have hρ_ne : (freqScale ξ' μ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (freqScale_pos_of_pos ξ' hμ).ne'
  have hbd0 : ((μ / (2 * Real.pi) : ℝ) : ℂ) * besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' =
      (μ : ℂ) / (freqScale ξ' μ : ℂ) := by
    rw [besselDerivMultiplier_def, coordFourierMonomial_zero, Nat.cast_one,
      freqScale_eq_two_pi_mul_bessel ξ' hμ]
    push_cast; field_simp
  have hbdi : ∀ i : Fin d, (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ' =
      -((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) / (freqScale ξ' μ : ℂ) := fun i ↦ by
    rw [besselDerivMultiplier_def, coordFourierMonomial_def, monomialSymbol_def,
      MultiIndex.degree_single, pow_one, Nat.cast_one, freqScale_eq_two_pi_mul_bessel ξ' hμ]
    have hprod : ∏ k : Fin d, (ξ' k) ^ ((Pi.single i (1 : ℕ) : MultiIndex d) k) = ξ' i := by
      rw [Finset.prod_eq_single i]
      · simp
      · intro k _ hk; simp [Pi.single_eq_of_ne hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hprod]; push_cast; field_simp
  rw [hbd0]
  simp_rw [hbdi]
  have hsq : (freqScale ξ' μ : ℂ) ^ 2 =
      (μ : ℂ) ^ 2 + ∑ i : Fin d, ((2 * Real.pi : ℂ) * (ξ' i : ℂ)) ^ 2 := by
    rw [← Complex.ofReal_pow, freqScale_sq, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    push_cast; rw [add_comm]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast; ring
  have hsum : ∑ i : Fin d, (2 * Real.pi * Complex.I * (ξ' i : ℂ)) *
        (-(2 * Real.pi * Complex.I * (ξ' i : ℂ)) / (freqScale ξ' μ : ℂ)) =
      (∑ i : Fin d, ((2 * Real.pi : ℂ) * (ξ' i : ℂ)) ^ 2) / (freqScale ξ' μ : ℂ) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp
    rw [Complex.I_sq]; ring
  rw [hsum, ← mul_div_assoc, ← sq, ← add_div, ← hsq, sq, mul_div_cancel_right₀ _ hρ_ne]

/-- Every nonnegative integer power of the tangential frequency scale `ρ(ξ', μ)` has temperate
growth when `μ > 0`. -/
theorem hasTemperateGrowth_freqScale_pow {d : ℕ} {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      ((freqScale ξ' μ : ℝ) : ℂ) ^ n) := by
  have h1 : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
      (freqScale ξ' μ : ℂ)) := by
    have heq : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ (freqScale ξ' μ : ℂ)) =
        fun ξ' ↦ (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
            besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') +
          ∑ i : Fin d, ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) *
            ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') :=
      funext fun ξ' ↦ freqScale_decomposition ξ' hμ
    rw [heq]
    have hμ' : 0 < μ / (2 * Real.pi) := by positivity
    refine ((Function.HasTemperateGrowth.const _).mul
      ((Function.HasTemperateGrowth.const _).mul
        (hasTemperateGrowth_besselDerivMultiplier hμ' 0 1))).add ?_
    have hsum : ∀ s : Finset (Fin d), Function.HasTemperateGrowth
        (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
          ∑ i ∈ s, (2 * Real.pi * Complex.I * (ξ' i : ℂ)) *
            (-((2 * Real.pi : ℝ)⁻¹ : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => simp [Function.HasTemperateGrowth.const]
      | @insert i s hi ih =>
        have hfn : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            ∑ k ∈ insert i s, (2 * Real.pi * Complex.I * (ξ' k : ℂ)) *
              (-((2 * Real.pi : ℝ)⁻¹ : ℂ) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single k 1) 1 ξ')) =
            fun ξ' ↦ (2 * Real.pi * Complex.I * (ξ' i : ℂ)) *
              (-((2 * Real.pi : ℝ)⁻¹ : ℂ) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') +
              ∑ k ∈ s, (2 * Real.pi * Complex.I * (ξ' k : ℂ)) *
                (-((2 * Real.pi : ℝ)⁻¹ : ℂ) *
                  besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single k 1) 1 ξ') :=
          funext fun ξ' ↦ Finset.sum_insert hi
        rw [hfn]
        exact ((hasTemperateGrowth_tangentialCoordMul i).mul
          ((Function.HasTemperateGrowth.const _).mul
            (hasTemperateGrowth_besselDerivMultiplier hμ' (Pi.single i 1) 1))).add ih
    exact hsum Finset.univ
  exact h1.pow n

/-- Tangential trace-source Schwartz function at normal height `s`, combining
`ρ(ξ', μ)^{2m - j} ∂_n^j v(·, s)` and `-ρ(ξ', μ)^{2m - j - 1} ∂_n^{j+1} v(·, s)`. -/
def traceSourceSchwartz (d m : ℕ) (μ : ℝ) (j : Fin m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (s : ℝ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val))
    (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)) -
  SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1))
    (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) (j.val + 1)) v))

/-- Tangential Fourier transform of `traceSourceSchwartz`. -/
theorem fourier_traceSourceSchwartz_apply {d m : ℕ} {μ : ℝ} (hμ : 0 < μ) (j : Fin m)
    (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (s : ℝ) (ξ' : EuclideanSpace ℝ (Fin d)) :
    𝓕 (traceSourceSchwartz d m μ j v s) ξ' =
      ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val) *
        𝓕 (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) j.val) v)) ξ' -
      ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * m - j.val - 1) *
        𝓕 (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) (j.val + 1)) v)) ξ'
      := by
  have h1 : ∀ (n : ℕ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      𝓕 (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ n) ψ) ξ' =
      ((freqScale ξ' μ : ℝ) : ℂ) ^ n * 𝓕 ψ ξ' := fun n ψ ↦ by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourier_coe, SchwartzMap.fourierInv_coe,
      Continuous.fourier_fourierInv_eq (SchwartzMap.continuous _) (SchwartzMap.integrable _)
        (by rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.integrable _),
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_freqScale_pow hμ n), smul_eq_mul]
  rw [traceSourceSchwartz, ← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub, sub_apply,
    SchwartzMap.fourierTransformCLM_apply, SchwartzMap.fourierTransformCLM_apply, h1, h1]

private lemma fourierMultiplier_tangentialCoord_slice {d : ℕ} (s : ℝ) (i : Fin d)
    (w : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    SchwartzMap.fourierMultiplierCLM ℂ
      (fun ξ' ↦ (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) (sliceSchwartz d s w) =
    sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1) w) := by
  have hline := SchwartzMap.lineDeriv_eq_fourierMultiplierCLM
    (EuclideanSpace.single i (1 : ℝ)) (sliceSchwartz d s w)
  have htg_in : Function.HasTemperateGrowth
      (fun ξ' : EuclideanSpace ℝ (Fin d) ↦ inner ℝ ξ' (EuclideanSpace.single i (1 : ℝ))) :=
    ((innerSL ℝ).flip (EuclideanSpace.single i (1 : ℝ))).hasTemperateGrowth
  have hsym : (2 * Real.pi * Complex.I) • SchwartzMap.fourierMultiplierCLM ℂ
        (inner ℝ · (EuclideanSpace.single i (1 : ℝ))) (sliceSchwartz d s w) =
      SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ' ↦ (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) (sliceSchwartz d s w) := by
    rw [SchwartzMap.fourierMultiplierCLM_apply, SchwartzMap.fourierMultiplierCLM_apply,
      SchwartzMap.fourierInv_apply_eq, SchwartzMap.fourierInv_apply_eq,
      ← SchwartzMap.fourierTransformCLM_apply ℂ, ← SchwartzMap.fourierTransformCLM_apply ℂ,
      ← map_smul, ← map_smul]
    congr 2; ext ξ'
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply htg_in,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_tangentialCoordMul i)]
    simp [EuclideanSpace.inner_single_right, Complex.real_smul, mul_assoc]
  rw [← hsym, ← hline]
  ext y'
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, sliceSchwartz_apply,
    coordMultiDerivSchwartz_apply, coordMultiDeriv_def, multiIndexCoordList_single_one,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  have hcomp_s : (sliceSchwartz d s w : _ → ℂ) =
      (w : _ → ℂ) ∘ (fun z' ↦ appendCoord z' s) := funext fun z' ↦ sliceSchwartz_apply d s w z'
  have haff : HasFDerivAt (fun z' : EuclideanSpace ℝ (Fin d) ↦ appendCoord z' s)
      ((appendCoordCLE d).toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin d)) ℝ)) y' := by
    have heq_a : (fun z' : EuclideanSpace ℝ (Fin d) ↦ appendCoord z' s) =
        fun z' ↦ appendCoordCLE d (z', 0) + appendCoordCLE d (0, s) := funext fun z' ↦ by
      ext r; refine Fin.lastCases (by simp [appendCoord_last])
        (fun k ↦ by simp [appendCoord_castSucc]) r
    rw [heq_a]
    exact (((appendCoordCLE d).toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ _ _)).hasFDerivAt (x := y')).add_const _
  rw [hcomp_s,
    (((w.smooth 1).differentiable one_ne_zero _).hasFDerivAt.comp y' haff).fderiv,
    ContinuousLinearMap.comp_apply]
  congr 1; ext r
  refine Fin.lastCases (by simp [appendCoord_last]) (fun k ↦ by
    simp [appendCoord_castSucc, Fin.castSucc_inj]) r

private lemma exists_const_eLpNorm_bessel_unit_le {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ {μ : ℝ}, 0 < μ → ∀ (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
        (fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
          besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') ψ) p volume ≤
        ENNReal.ofReal C_B * eLpNorm ψ p volume ∧
      ∀ (i : Fin d),
        eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') ψ) p volume ≤
          ENNReal.ofReal C_B * eLpNorm ψ p volume := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun {μ} hμ ψ ↦ ⟨?_, fun i ↦ Fin.elim0 i⟩⟩
    have hconst : (fun ξ' : EuclideanSpace ℝ (Fin 0) ↦
        ((μ / (2 * Real.pi) : ℝ) : ℂ) *
          besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') = fun _ ↦ (1 : ℂ) := by
      funext ξ'
      have h0 : ‖ξ'‖ = 0 := by simp [Subsingleton.elim ξ' 0]
      rw [besselDerivMultiplier_def, coordFourierMonomial_zero, Nat.cast_one, h0,
        zero_pow two_ne_zero, add_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity),
        Complex.ofReal_div]
      have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
      have h2π : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
      push_cast; field_simp
    rw [hconst, SchwartzMap.fourierMultiplierCLM_const, one_smul, ContinuousLinearMap.id_apply,
      ENNReal.ofReal_one, one_mul]
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
    obtain ⟨C_M, hC_M⟩ := exists_const_opNorm_mihlinLpCLM_le (N := d) hd1 hp1 hp_top
    obtain ⟨A₀, hA₀⟩ := exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le
      (N := d) (α := 0) (j := 1) (by simp) d
    choose! Ai hAi using fun i : Fin d ↦ exists_const_norm_iteratedFDeriv_besselDerivMultiplier_le
      (N := d) (α := Pi.single i 1) (j := 1) (by simp) d
    let A_tot : ℝ := (A₀ : ℝ) + ∑ i : Fin d, (Ai i : ℝ) / (2 * Real.pi)
    refine ⟨(C_M : ℝ) * A_tot + 1, by positivity, fun {μ} hμ ψ ↦ ?_⟩
    have hμ' : 0 < μ / (2 * Real.pi) := by positivity
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hsmul_bound : ∀ {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm_tg : m.HasTemperateGrowth)
        (a : ℂ) {A : ℝ≥0}
        (hmA : ∀ k ≤ d, ∀ ξ' ≠ 0, ‖iteratedFDeriv ℝ k m ξ'‖ ≤ (A : ℝ) / ‖ξ'‖ ^ k),
        eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ a * m ξ') ψ) p volume ≤
          ENNReal.ofReal ((C_M : ℝ) * (‖a‖ * (A : ℝ))) * eLpNorm ψ p volume := by
      intro m hm_tg a A hmA
      have htg' : (fun ξ' ↦ a * m ξ').HasTemperateGrowth :=
        (Function.HasTemperateGrowth.const a).mul hm_tg
      let A' : ℝ≥0 := ‖a‖₊ * A
      have hmA' : ∀ k ≤ d, ∀ ξ' ≠ 0,
          ‖iteratedFDeriv ℝ k (fun ξ' ↦ a * m ξ') ξ'‖ ≤ (A' : ℝ) / ‖ξ'‖ ^ k :=
        fun k hk ξ' hξ' ↦ by
        have heq : (fun ξ' ↦ a * m ξ') = a • m := rfl
        rw [heq, iteratedFDeriv_const_smul_apply ((hm_tg.1.of_le (by simp)).contDiffAt), norm_smul]
        calc ‖a‖ * ‖iteratedFDeriv ℝ k m ξ'‖ ≤ ‖a‖ * ((A : ℝ) / ‖ξ'‖ ^ k) :=
              mul_le_mul_of_nonneg_left (hmA k hk ξ' hξ') (norm_nonneg a)
          _ = (A' : ℝ) / ‖ξ'‖ ^ k := by simp [A', mul_div_assoc]
      have hlp := mihlinLpCLM_toLp_schwartz hd1 hp1 hp_top htg' hmA' ψ
      have hnorm : ‖(SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ a * m ξ') ψ).toLp p‖ ≤
          (C_M : ℝ) * (A' : ℝ) * ‖ψ.toLp p‖ := by
        rw [← hlp]
        exact (ContinuousLinearMap.le_opNorm _ _).trans <|
          mul_le_mul_of_nonneg_right (hC_M _ htg' A' hmA') (norm_nonneg _)
      rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at hnorm
      have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
      have hfin1 : eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ a * m ξ') ψ) p volume ≠
          ⊤ :=
        ((SchwartzMap.fourierMultiplierCLM ℂ (fun ξ' ↦ a * m ξ') ψ).memLp p hp0
          volume).eLpNorm_lt_top.ne
      have hfin2 : eLpNorm ψ p volume ≠ ⊤ := (ψ.memLp p hp0 volume).eLpNorm_lt_top.ne
      rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa [A', mul_assoc] using hnorm)
    refine ⟨?_, fun i ↦ ?_⟩
    · have hA0_μ : ∀ k ≤ d, ∀ ξ' : EuclideanSpace ℝ (Fin d), ξ' ≠ 0 →
          ‖iteratedFDeriv ℝ k (besselDerivMultiplier (μ / (2 * Real.pi)) 0 1) ξ'‖ ≤
            ((A₀ * Real.toNNReal ((μ / (2 * Real.pi))⁻¹) : ℝ≥0) : ℝ) / ‖ξ'‖ ^ k :=
        fun k hk ξ' hξ' ↦ by
        have h := hA₀ hμ' k hk ξ' hξ'
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (inv_pos.2 hμ').le]
        simpa [zpow_neg_one] using h
      refine (hsmul_bound (hasTemperateGrowth_besselDerivMultiplier hμ' 0 1)
        ((μ / (2 * Real.pi) : ℝ) : ℂ) hA0_μ).trans ?_
      gcongr
      rw [Complex.norm_real, Real.norm_of_nonneg hμ'.le, NNReal.coe_mul,
        Real.coe_toNNReal _ (inv_pos.2 hμ').le]
      have hcancel : (C_M : ℝ) * (μ / (2 * Real.pi) * ((A₀ : ℝ) * (μ / (2 * Real.pi))⁻¹)) =
          (C_M : ℝ) * (A₀ : ℝ) := by
        have hne : μ / (2 * Real.pi) ≠ 0 := hμ'.ne'
        field_simp
      rw [hcancel]
      have hle : (A₀ : ℝ) ≤ A_tot := by
        dsimp only [A_tot]
        have : 0 ≤ ∑ i : Fin d, (Ai i : ℝ) / (2 * Real.pi) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
      nlinarith [C_M.coe_nonneg]
    · have hAi_μ : ∀ k ≤ d, ∀ ξ' : EuclideanSpace ℝ (Fin d), ξ' ≠ 0 →
          ‖iteratedFDeriv ℝ k (besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1) ξ'‖ ≤
            (Ai i : ℝ) / ‖ξ'‖ ^ k := fun k hk ξ' hξ' ↦ by
        have h := hAi i hμ' k hk ξ' hξ'
        simpa [MultiIndex.degree_single] using h
      refine (hsmul_bound (hasTemperateGrowth_besselDerivMultiplier hμ' (Pi.single i 1) 1)
        (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) hAi_μ).trans ?_
      gcongr
      rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2π.le, inv_mul_eq_div]
      have hle : (Ai i : ℝ) / (2 * Real.pi) ≤ A_tot := by
        dsimp only [A_tot]
        have h1 : (Ai i : ℝ) / (2 * Real.pi) ≤ ∑ r : Fin d, (Ai r : ℝ) / (2 * Real.pi) :=
          Finset.single_le_sum (f := fun r : Fin d ↦ (Ai r : ℝ) / (2 * Real.pi))
            (fun r _ ↦ by positivity) (Finset.mem_univ i)
        linarith [A₀.coe_nonneg]
      nlinarith [C_M.coe_nonneg]

private lemma eLpNorm_rhoPow_even_le {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) :
    ∃ C_e : ℝ, 0 < C_e ∧ ∀ {μ : ℝ}, 0 < μ →
      ∀ (β : MultiIndex (d + 1)), MultiIndex.degree β + 2 * k ≤ 2 * m →
      ∀ (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (s : ℝ),
        ENNReal.ofReal (μ ^ (2 * m - (MultiIndex.degree β + 2 * k))) *
          eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v))) p volume ≤
          ENNReal.ofReal C_e *
            ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
              ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume := by
  induction k with
  | zero =>
    refine ⟨1, one_pos, fun {μ} _ β hβ v s ↦ ?_⟩
    simp only [mul_zero, add_zero, pow_zero, SchwartzMap.fourierMultiplierCLM_const, one_smul,
      ContinuousLinearMap.id_apply, ENNReal.ofReal_one, one_mul]
    exact Finset.single_le_sum (f := fun γ ↦ ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
      eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume)
      (fun _ _ ↦ zero_le) (mem_multiIndicesLe.2 hβ)
  | succ k' ih =>
    obtain ⟨C, hC, hih⟩ := ih
    refine ⟨((d : ℝ) + 1) * C, by positivity, fun {μ} hμ β hβ v s ↦ ?_⟩
    have hsq_fn : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
          ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * (k' + 1))) =
        fun ξ' ↦ ((μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) +
          ∑ i : Fin d, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') := by
      funext ξ'
      have hsq : (freqScale ξ' μ : ℂ) ^ 2 =
          (μ : ℂ) ^ 2 + ∑ i : Fin d, -(((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) := by
        rw [← Complex.ofReal_pow, freqScale_sq, norm_smul, Real.norm_of_nonneg (by positivity),
          mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        push_cast; rw [add_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]; push_cast
        calc (2 * Real.pi : ℂ) ^ 2 * (ξ' i : ℂ) ^ 2
            = -((2 * Real.pi : ℂ) ^ 2 * (Complex.I : ℂ) ^ 2 * (ξ' i : ℂ) ^ 2) := by
              rw [Complex.I_sq]; ring
          _ = -((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2 := by ring
      rw [show 2 * (k' + 1) = 2 + 2 * k' by omega, pow_add, hsq, add_mul, Finset.sum_mul]
    have htg_2k : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) := hasTemperateGrowth_freqScale_pow hμ (2 * k')
    have htg_i : ∀ i : Fin d, Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
          ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) := fun i ↦
      (((hasTemperateGrowth_tangentialCoordMul i).pow 2).neg).mul htg_2k
    have hsplit : SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * (k' + 1)))
          (sliceSchwartz d s (coordMultiDerivSchwartz β v)) =
        ((μ : ℂ) ^ 2) • SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
          (sliceSchwartz d s (coordMultiDerivSchwartz β v)) +
        ∑ i : Fin d, (-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
          (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)) := by
      rw [hsq_fn]
      have hsum_tg : ∀ t : Finset (Fin d), Function.HasTemperateGrowth
          (fun ξ' ↦ ∑ i ∈ t, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) := by
        intro t; classical
        induction t using Finset.induction_on with
        | empty => simp [Function.HasTemperateGrowth.const]
        | @insert a t ha iht =>
          have : (fun ξ' ↦ ∑ i ∈ insert a t,
              (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) =
              fun ξ' ↦ (-((2 * Real.pi * Complex.I) * (ξ' a : ℂ)) ^ 2) *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') +
                ∑ i ∈ t, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
                  ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') := funext fun ξ' ↦ Finset.sum_insert ha
          rw [this]; exact (htg_i a).add iht
      have hadd := SchwartzMap.fourierMultiplierCLM_sum (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
        (s := ({0, 1} : Finset (Fin 2)))
        (g := fun r ξ' ↦ if r = 0 then (μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')
          else ∑ i : Fin d, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
        (fun r _ ↦ by
          split_ifs
          · exact (Function.HasTemperateGrowth.const _).mul htg_2k
          · exact hsum_tg Finset.univ)
      have h1 : SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ (μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') +
              ∑ i : Fin d, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) =
          ((μ : ℂ) ^ 2) • SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) +
          ∑ i : Fin d, SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
              ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) := by
        have hpair : (fun ξ' ↦ (μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') +
            ∑ i : Fin d, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
              ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) =
            fun ξ' ↦ ∑ r ∈ ({0, 1} : Finset (Fin 2)),
              if r = 0 then (μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')
              else ∑ i : Fin d, (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k') := funext fun ξ' ↦ by simp
        rw [hpair, hadd, Finset.sum_pair (by decide)]
        simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        rw [SchwartzMap.fourierMultiplierCLM_sum (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
            (s := Finset.univ) (fun i _ ↦ htg_i i),
          show (fun ξ' ↦ (μ : ℂ) ^ 2 * ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) =
            ((μ : ℂ) ^ 2) • (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) from rfl,
          SchwartzMap.fourierMultiplierCLM_smul htg_2k]
      rw [h1, add_apply, smul_apply, sum_apply]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htg_sq : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
          ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) :=
        (hasTemperateGrowth_tangentialCoordMul i).pow 2
      have hcomp : SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
              ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v)) =
          (-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2)
              (sliceSchwartz d s (coordMultiDerivSchwartz β v))) := by
        have hfun : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
              (-((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) =
            (-1 : ℂ) • ((fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k')) *
              (fun ξ' ↦ ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2)) :=
          funext fun ξ' ↦ by simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]; ring
        rw [hfun, SchwartzMap.fourierMultiplierCLM_smul (htg_2k.mul htg_sq), smul_apply,
          ← SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply htg_2k htg_sq]
      rw [hcomp]; congr 2
      have hsq' : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)) ^ 2) =
          (fun ξ' ↦ (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) *
            (fun ξ' ↦ (2 * Real.pi * Complex.I) * (ξ' i : ℂ)) := funext fun ξ' ↦ sq _
      rw [hsq', ← SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply
        (hasTemperateGrowth_tangentialCoordMul i) (hasTemperateGrowth_tangentialCoordMul i),
        fourierMultiplier_tangentialCoord_slice s i, fourierMultiplier_tangentialCoord_slice s i,
        ← coordMultiDerivSchwartz_add, ← coordMultiDerivSchwartz_add]
      have hmi : Pi.single i.castSucc (1 : ℕ) + Pi.single i.castSucc 1 + β =
          Pi.single i.castSucc 2 + β := by
        ext r; by_cases hr : r = i.castSucc <;> simp [hr]
      rw [hmi]
    rw [hsplit]
    have htri : eLpNorm (((μ : ℂ) ^ 2) • SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v)) +
          ∑ i : Fin d, (-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)))
          p volume ≤
        ENNReal.ofReal (μ ^ 2) * eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v))) p volume +
        ∑ i : Fin d, eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
            (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)))
            p volume := by
      refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ ?_)
      · rw [show (⇑(((μ : ℂ) ^ 2) • SchwartzMap.fourierMultiplierCLM ℂ _ _) : _ → ℂ) =
            ((μ : ℂ) ^ 2) • (⇑(SchwartzMap.fourierMultiplierCLM ℂ _ _) : _ → ℂ) from rfl,
          eLpNorm_const_smul, ← ofReal_norm, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hμ.le]
      · have hsum_le : ∀ t : Finset (Fin d), eLpNorm (fun y' ↦ ∑ i ∈ t,
            ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v))) y')
            p volume ≤
            ∑ i ∈ t, eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)))
              p volume := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha iht =>
            have hfn : (fun y' ↦ ∑ i ∈ insert a t,
                ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
                  (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
                  (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)))
                  y') =
                (fun y' ↦ ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
                  (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
                  (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single a.castSucc 2 + β) v)))
                  y') +
                (fun y' ↦ ∑ i ∈ t, ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
                  (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
                  (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v)))
                  y') := funext fun y' ↦ Finset.sum_insert ha
            rw [hfn, Finset.sum_insert ha]
            refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ iht)
            rw [show (fun y' ↦ ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ _ _) y') =
                (-1 : ℂ) • (⇑(SchwartzMap.fourierMultiplierCLM ℂ _ _) : _ → ℂ) from rfl,
              eLpNorm_const_smul, eNorm_neg, eNorm_one, one_mul]
        have hsum_fn : (⇑(∑ i : Fin d, (-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v))) :
              _ → ℂ) = fun y' ↦ ∑ i : Fin d, ((-1 : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k'))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 2 + β) v))) y' :=
          funext fun y' ↦ sum_apply Finset.univ _ y'
        rw [hsum_fn]
        exact hsum_le Finset.univ
    let S := ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
      ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
        eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume
    calc ENNReal.ofReal (μ ^ (2 * m - (MultiIndex.degree β + 2 * (k' + 1)))) * eLpNorm _ p volume
        ≤ ENNReal.ofReal (μ ^ (2 * m - (MultiIndex.degree β + 2 * (k' + 1)))) *
            (ENNReal.ofReal (μ ^ 2) * eLpNorm _ p volume +
              ∑ i : Fin d, eLpNorm _ p volume) := mul_le_mul_right htri _
      _ = ENNReal.ofReal (μ ^ (2 * m - (MultiIndex.degree β + 2 * k'))) * eLpNorm _ p volume +
          ∑ i : Fin d, ENNReal.ofReal (μ ^ (2 * m -
            (MultiIndex.degree (Pi.single i.castSucc 2 + β) + 2 * k'))) * eLpNorm _ p volume := by
          rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_add,
            show 2 * m - (MultiIndex.degree β + 2 * (k' + 1)) + 2 =
              2 * m - (MultiIndex.degree β + 2 * k') by omega, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [MultiIndex.degree_add, MultiIndex.degree_single,
            show 2 * m - (MultiIndex.degree β + 2 * (k' + 1)) =
              2 * m - (2 + MultiIndex.degree β + 2 * k') by omega]
      _ ≤ ENNReal.ofReal C * S + ∑ _i : Fin d, ENNReal.ofReal C * S := by
          refine add_le_add (hih hμ β (by omega) v s) (Finset.sum_le_sum fun i _ ↦ ?_)
          exact hih hμ (Pi.single i.castSucc 2 + β)
            (by rw [MultiIndex.degree_add, MultiIndex.degree_single]; omega) v s
      _ = ENNReal.ofReal (((d : ℝ) + 1) * C) * S := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← one_add_mul (d : ℝ≥0∞) (ENNReal.ofReal C * S), ← mul_assoc,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one,
            ENNReal.ofReal_natCast, ENNReal.ofReal_one, add_comm (1 : ℝ≥0∞)]

private lemma eLpNorm_rhoPow_exact_le {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (n ℓ : ℕ) (hsum : n + ℓ = 2 * m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {μ : ℝ}, 0 < μ →
      ∀ (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (s : ℝ),
        eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ n)
          (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single (Fin.last d) ℓ) v))) p volume ≤
          ENNReal.ofReal C *
            ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
              ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨C, hC, he⟩ := eLpNorm_rhoPow_even_le (d := d) (m := m) (p := p) k
    refine ⟨C, hC, fun {μ} hμ v s ↦ ?_⟩
    have h := he hμ (Pi.single (Fin.last d) ℓ) (by simp; omega) v s
    have h0 : 2 * m - (MultiIndex.degree (Pi.single (Fin.last d) ℓ : MultiIndex (d + 1)) + 2 * k) =
        0 := by simp; omega
    rw [h0, pow_zero, ENNReal.ofReal_one, one_mul] at h
    exact h
  · obtain ⟨C_B, hC_B, hB⟩ := exists_const_eLpNorm_bessel_unit_le (d := d) hp1 hp_top
    obtain ⟨C_e, hC_e, he⟩ := eLpNorm_rhoPow_even_le (d := d) (m := m) (p := p) k
    refine ⟨((d : ℝ) + 1) * C_B * C_e, by positivity, fun {μ} hμ v s ↦ ?_⟩
    let β : MultiIndex (d + 1) := Pi.single (Fin.last d) ℓ
    let S := ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
      ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
        eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume
    have hμ' : 0 < μ / (2 * Real.pi) := by positivity
    have htg_2k : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k)) := hasTemperateGrowth_freqScale_pow hμ (2 * k)
    have htg_T0 : Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        ((μ / (2 * Real.pi) : ℝ) : ℂ) * besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') :=
      (Function.HasTemperateGrowth.const _).mul (hasTemperateGrowth_besselDerivMultiplier hμ' 0 1)
    have htg_Ti : ∀ i : Fin d, Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
        (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
          besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') := fun i ↦
      (Function.HasTemperateGrowth.const _).mul
        (hasTemperateGrowth_besselDerivMultiplier hμ' (Pi.single i 1) 1)
    have hsplit : SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k + 1))
          (sliceSchwartz d s (coordMultiDerivSchwartz β v)) =
        (μ : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
            besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ')
          (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v))) +
        ∑ i : Fin d, SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
          (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v))) := by
      have hdecomp_pow : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k + 1)) =
          fun ξ' ↦ (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' *
              ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k)) +
            ∑ i : Fin d, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
              (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                ((2 * Real.pi * Complex.I) * (ξ' i : ℂ))) := funext fun ξ' ↦ by
        rw [pow_succ', freqScale_decomposition ξ' hμ, add_mul, Finset.sum_mul, mul_assoc]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hdecomp_pow]
      have htg_term : ∀ i : Fin d, Function.HasTemperateGrowth (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
          ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
            (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
              ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)))) := fun i ↦
        (htg_Ti i).mul (htg_2k.mul (hasTemperateGrowth_tangentialCoordMul i))
      have hsum_tg : ∀ t : Finset (Fin d), Function.HasTemperateGrowth (fun ξ' ↦
          ∑ i ∈ t, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
            (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
              ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)))) := by
        intro t; classical
        induction t using Finset.induction_on with
        | empty => simp [Function.HasTemperateGrowth.const]
        | @insert a t ha iht =>
          have : (fun ξ' ↦ ∑ i ∈ insert a t,
              ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
                (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                  ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)))) =
              fun ξ' ↦ ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single a 1) 1 ξ') *
                (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                  ((2 * Real.pi * Complex.I) * (ξ' a : ℂ))) +
                ∑ i ∈ t, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                  besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
                  (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                    ((2 * Real.pi * Complex.I) * (ξ' i : ℂ))) :=
            funext fun ξ' ↦ Finset.sum_insert ha
          rw [this]; exact (htg_term a).add iht
      have hadd := SchwartzMap.fourierMultiplierCLM_sum (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
        (s := ({0, 1} : Finset (Fin 2)))
        (g := fun r ξ' ↦ if r = 0 then (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
            besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' *
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
          else ∑ i : Fin d, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
            (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
              ((2 * Real.pi * Complex.I) * (ξ' i : ℂ))))
        (fun r _ ↦ by
          split_ifs
          · exact (Function.HasTemperateGrowth.const _).mul (htg_T0.mul htg_2k)
          · exact hsum_tg Finset.univ)
      have hpair : (fun ξ' ↦ (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' *
              ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k)) +
            ∑ i : Fin d, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
              (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)))) =
          fun ξ' ↦ ∑ r ∈ ({0, 1} : Finset (Fin 2)),
            if r = 0 then (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
                besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' *
                ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            else ∑ i : Fin d, ((-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
              (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                ((2 * Real.pi * Complex.I) * (ξ' i : ℂ))) := funext fun ξ' ↦ by simp
      rw [hpair, hadd, Finset.sum_pair (by decide)]
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, add_apply]
      congr 1
      · rw [show (fun ξ' ↦ (μ : ℂ) * (((μ / (2 * Real.pi) : ℝ) : ℂ) *
            besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ' *
            ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))) =
            (μ : ℂ) • ((fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ') *
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))) from rfl,
          SchwartzMap.fourierMultiplierCLM_smul (htg_T0.mul htg_2k),
          smul_apply,
          SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply htg_T0 htg_2k]
      · rw [SchwartzMap.fourierMultiplierCLM_sum (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)
            (s := Finset.univ) (fun i _ ↦ htg_term i),
          sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmul1 : (fun ξ' : EuclideanSpace ℝ (Fin d) ↦
              (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ' *
                (((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k) *
                  ((2 * Real.pi * Complex.I) * (ξ' i : ℂ)))) =
            (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ') *
              ((fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k)) *
                (fun ξ' ↦ (2 * Real.pi * Complex.I) * (ξ' i : ℂ))) := rfl
        rw [hmul1, ← SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply (htg_Ti i)
            (htg_2k.mul (hasTemperateGrowth_tangentialCoordMul i)),
          ← SchwartzMap.fourierMultiplierCLM_fourierMultiplierCLM_apply htg_2k
            (hasTemperateGrowth_tangentialCoordMul i),
          fourierMultiplier_tangentialCoord_slice s i, ← coordMultiDerivSchwartz_add]
    rw [hsplit]
    have htri : eLpNorm ((μ : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ')
            (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
              (sliceSchwartz d s (coordMultiDerivSchwartz β v))) +
          ∑ i : Fin d, SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
            (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v))))
          p volume ≤
        ENNReal.ofReal μ * eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
              besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ')
            (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
              (sliceSchwartz d s (coordMultiDerivSchwartz β v)))) p volume +
        ∑ i : Fin d, eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
              besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
            (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v))))
            p volume := by
      refine (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add ?_ ?_)
      · rw [show (⇑((μ : ℂ) • SchwartzMap.fourierMultiplierCLM ℂ _ _) : _ → ℂ) =
            (μ : ℂ) • (⇑(SchwartzMap.fourierMultiplierCLM ℂ _ _) : _ → ℂ) from rfl,
          eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hμ.le]
      · let g : Fin d → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := fun i ↦
            SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
              (SchwartzMap.fourierMultiplierCLM ℂ
                (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
                (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v)))
        have hsum_le : ∀ t : Finset (Fin d),
            eLpNorm (fun y' ↦ ∑ i ∈ t, g i y') p volume ≤
              ∑ i ∈ t, eLpNorm (g i) p volume := by
          intro t; classical
          induction t using Finset.induction_on with
          | empty => simp
          | @insert a t ha iht =>
            have hfn : (fun y' ↦ ∑ i ∈ insert a t, g i y') =
                (fun y' ↦ g a y') + (fun y' ↦ ∑ i ∈ t, g i y') :=
              funext fun y' ↦ Finset.sum_insert ha
            rw [hfn, Finset.sum_insert ha]
            exact (eLpNorm_add_le (Fact.out : 1 ≤ p)).trans (add_le_add le_rfl iht)
        have hsum_fn : (⇑(∑ i : Fin d, g i) : _ → ℂ) = fun y' ↦ ∑ i : Fin d, g i y' :=
          funext fun y' ↦ sum_apply Finset.univ _ y'
        rw [show (⇑(∑ i : Fin d, SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
                besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
              (SchwartzMap.fourierMultiplierCLM ℂ
                (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
                (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v)))) :
              _ → ℂ) = ⇑(∑ i : Fin d, g i) from rfl, hsum_fn]
        exact hsum_le Finset.univ
    refine htri.trans ?_
    have h0 : ENNReal.ofReal μ * eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ ((μ / (2 * Real.pi) : ℝ) : ℂ) *
            besselDerivMultiplier (μ / (2 * Real.pi)) 0 1 ξ')
          (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            (sliceSchwartz d s (coordMultiDerivSchwartz β v)))) p volume ≤
        ENNReal.ofReal (C_B * C_e) * S := by
      calc _ ≤ ENNReal.ofReal μ * (ENNReal.ofReal C_B * eLpNorm
              (SchwartzMap.fourierMultiplierCLM ℂ
                (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
                (sliceSchwartz d s (coordMultiDerivSchwartz β v))) p volume) :=
            mul_le_mul_right (hB hμ _).1 _
        _ = ENNReal.ofReal C_B * (ENNReal.ofReal (μ ^ (2 * m - (MultiIndex.degree β + 2 * k))) *
              eLpNorm _ p volume) := by
            rw [show 2 * m - (MultiIndex.degree β + 2 * k) = 1 by simp [β]; omega, pow_one,
              mul_left_comm]
        _ ≤ ENNReal.ofReal C_B * (ENNReal.ofReal C_e * S) :=
            mul_le_mul_right (he hμ β (by simp [β]; omega) v s) _
        _ = ENNReal.ofReal (C_B * C_e) * S := by
            rw [← mul_assoc, ENNReal.ofReal_mul hC_B.le]
    have hi_le : ∀ i : Fin d, eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
          (fun ξ' ↦ (-((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
            besselDerivMultiplier (μ / (2 * Real.pi)) (Pi.single i 1) 1 ξ')
          (SchwartzMap.fourierMultiplierCLM ℂ
            (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
            (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v))))
          p volume ≤ ENNReal.ofReal (C_B * C_e) * S := fun i ↦ by
      have hdeg_i : MultiIndex.degree (Pi.single i.castSucc 1 + β) + 2 * k = 2 * m := by
        rw [MultiIndex.degree_add, MultiIndex.degree_single]; simp [β]; omega
      calc _ ≤ ENNReal.ofReal C_B * eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
              (fun ξ' ↦ ((freqScale ξ' μ : ℝ) : ℂ) ^ (2 * k))
              (sliceSchwartz d s (coordMultiDerivSchwartz (Pi.single i.castSucc 1 + β) v)))
              p volume := (hB hμ _).2 i
        _ = ENNReal.ofReal C_B * (ENNReal.ofReal
              (μ ^ (2 * m - (MultiIndex.degree (Pi.single i.castSucc 1 + β) + 2 * k))) *
              eLpNorm _ p volume) := by
            rw [hdeg_i, Nat.sub_self, pow_zero, ENNReal.ofReal_one, one_mul]
        _ ≤ ENNReal.ofReal C_B * (ENNReal.ofReal C_e * S) :=
            mul_le_mul_right (he hμ (Pi.single i.castSucc 1 + β) hdeg_i.le v s) _
        _ = ENNReal.ofReal (C_B * C_e) * S := by
            rw [← mul_assoc, ENNReal.ofReal_mul hC_B.le]
    calc _ ≤ ENNReal.ofReal (C_B * C_e) * S + ∑ _i : Fin d, ENNReal.ofReal (C_B * C_e) * S :=
          add_le_add h0 (Finset.sum_le_sum fun i _ ↦ hi_le i)
      _ = ENNReal.ofReal (((d : ℝ) + 1) * C_B * C_e) * S := by
          have hof : ENNReal.ofReal (((d : ℝ) + 1) * C_B * C_e) =
              (1 + (d : ℝ≥0∞)) * ENNReal.ofReal (C_B * C_e) := by
            rw [mul_assoc ((d : ℝ) + 1), ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add (Nat.cast_nonneg d) zero_le_one, ENNReal.ofReal_natCast,
              ENNReal.ofReal_one, add_comm (1 : ℝ≥0∞)]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← one_add_mul (d : ℝ≥0∞) (ENNReal.ofReal (C_B * C_e) * S), ← mul_assoc, hof]

/-- Scale-invariant tangential `L^p(ℝ^d)` estimate for the trace-source function
`traceSourceSchwartz d m μ j v s` uniformly in `μ > 0`, `v`, and `s`. -/
theorem exists_const_eLpNorm_traceSourceSchwartz_le {d m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (j : Fin m) :
    ∃ C_src : ℝ, 0 < C_src ∧ ∀ {μ : ℝ}, 0 < μ →
      ∀ (v : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (s : ℝ),
        eLpNorm (traceSourceSchwartz d m μ j v s) p volume ≤
          ENNReal.ofReal C_src *
            ∑ γ ∈ multiIndicesLe (d + 1) (2 * m),
              ENNReal.ofReal (μ ^ (2 * m - MultiIndex.degree γ)) *
                eLpNorm (sliceSchwartz d s (coordMultiDerivSchwartz γ v)) p volume := by
  obtain ⟨C₁, hC₁, h1⟩ := eLpNorm_rhoPow_exact_le (d := d) (m := m) hp1 hp_top
    (2 * m - j.val) j.val (by omega)
  obtain ⟨C₂, hC₂, h2⟩ := eLpNorm_rhoPow_exact_le (d := d) (m := m) hp1 hp_top
    (2 * m - j.val - 1) (j.val + 1) (by omega)
  refine ⟨C₁ + C₂, by positivity, fun {μ} hμ v s ↦ ?_⟩
  rw [traceSourceSchwartz]
  refine (eLpNorm_sub_le (Fact.out : 1 ≤ p)).trans ?_
  calc _ ≤ ENNReal.ofReal C₁ * _ + ENNReal.ofReal C₂ * _ := add_le_add (h1 hμ v s) (h2 hμ v s)
    _ = ENNReal.ofReal (C₁ + C₂) * _ := by rw [← add_mul, ENNReal.ofReal_add hC₁.le hC₂.le]

/-- Scale-invariant tangential `L^p(ℝ^d)` multiplier bound for `poissonTraceMultiplier` with
Hardy–Hilbert decay factor `C_P / (t + s)`, uniform in `μ, t, s > 0` for all `d ≥ 0`. -/
theorem exists_const_eLpNorm_poissonTraceMultiplier_apply_le {d m : ℕ} (hm : 1 ≤ m)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ⊤)
    {c : MultiIndex (d + 1) → ℂ} (hc : IsStronglyEllipticOn Set.univ m (fun α _ ↦ c α))
    {α : MultiIndex (d + 1)} (hα : MultiIndex.degree α ≤ 2 * m) (j : Fin m) :
    ∃ C_P : ℝ, 0 < C_P ∧ ∀ {μ t s : ℝ}, 0 < μ → 0 < t → 0 < s →
      ∀ (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
        eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
          (poissonTraceMultiplier hm c hc μ α j t s) ψ) p volume ≤
          ENNReal.ofReal (C_P / (t + s)) * eLpNorm ψ p volume := by
  by_cases hd : d = 0
  · subst hd
    obtain ⟨C₀, c₁, hC₀, hc₁, hbound⟩ :=
      norm_iteratedDeriv_poissonKernelSymbol_le hm hc (α (Fin.last 0))
    let cmin : ℝ := min c₁ 1
    have hcmin : 0 < cmin := lt_min hc₁ one_pos
    refine ⟨C₀ / cmin, by positivity, fun {μ t s} hμ ht hs ψ ↦ ?_⟩
    have hconst : poissonTraceMultiplier hm c hc μ α j t s =
        fun _ ↦ poissonTraceMultiplier hm c hc μ α j t s 0 :=
      funext fun ξ' ↦ by rw [Subsingleton.elim ξ' 0]
    rw [hconst, SchwartzMap.fourierMultiplierCLM_const, smul_apply,
      ContinuousLinearMap.id_apply,
      show (⇑(poissonTraceMultiplier hm c hc μ α j t s 0 • ψ) : _ → ℂ) =
        poissonTraceMultiplier hm c hc μ α j t s 0 • (⇑ψ : _ → ℂ) from rfl,
      eLpNorm_const_smul, ← ofReal_norm]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [poissonTraceMultiplier_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, pow_zero, Finset.prod_empty, mul_one,
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hμ.le]
    have hdeg : MultiIndex.degree α = α (Fin.last 0) := by
      rw [MultiIndex.degree_def, Fin.sum_univ_one]; rfl
    have hρ0 : freqScale (0 : EuclideanSpace ℝ (Fin 0)) μ = μ := by
      rw [freqScale_def, smul_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq hμ.le]
    rw [hρ0, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le]
    have hker := hbound 0 hμ j ht.le
    rw [hρ0] at hker
    have hexp_mul : Real.exp (-c₁ * t * μ) * Real.exp (-s * μ) ≤
        Real.exp (-cmin * (t + s) * μ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by
        have h1 : cmin * (t * μ) ≤ c₁ * (t * μ) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        have h2 : cmin * (s * μ) ≤ 1 * (s * μ) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        linarith)
    have hxe : (t + s) * μ * Real.exp (-cmin * (t + s) * μ) ≤ 1 / cmin := by
      have h1 := Real.add_one_le_exp (cmin * ((t + s) * μ))
      have h2 : cmin * ((t + s) * μ) ≤ Real.exp (cmin * ((t + s) * μ)) := by linarith
      rw [show -cmin * (t + s) * μ = -(cmin * ((t + s) * μ)) by ring, Real.exp_neg,
        ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
        le_div_iff₀ hcmin]
      nlinarith
    have hpow : μ ^ (2 * m - MultiIndex.degree α) * μ ^ ((α (Fin.last 0) : ℤ) - (j.val : ℤ)) *
        μ ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) = μ := by
      rw [← Real.rpow_natCast μ, ← Real.rpow_intCast μ, ← Real.rpow_add hμ, ← Real.rpow_add hμ]
      have hexp_eq : ((2 * m - MultiIndex.degree α : ℕ) : ℝ) +
          (((α (Fin.last 0) : ℤ) - (j.val : ℤ) : ℤ) : ℝ) +
          -(2 * (m : ℝ) - (j.val : ℕ) - 1) = 1 := by
        rw [hdeg]
        have hle : α (Fin.last 0) ≤ 2 * m := by rwa [← hdeg]
        rw [Nat.cast_sub hle]; push_cast; ring
      rw [hexp_eq, Real.rpow_one]
    calc μ ^ (2 * m - MultiIndex.degree α) *
            ‖iteratedDeriv (α (Fin.last 0)) (poissonKernelSymbol hm c hc 0 μ j) t‖ *
            (μ ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * μ))
        ≤ μ ^ (2 * m - MultiIndex.degree α) *
            (C₀ * μ ^ ((α (Fin.last 0) : ℤ) - (j.val : ℤ)) * Real.exp (-c₁ * t * μ)) *
            (μ ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1)) * Real.exp (-s * μ)) := by gcongr
      _ = C₀ * (μ ^ (2 * m - MultiIndex.degree α) * μ ^ ((α (Fin.last 0) : ℤ) - (j.val : ℤ)) *
            μ ^ (-(2 * (m : ℝ) - (j.val : ℕ) - 1))) *
            (Real.exp (-c₁ * t * μ) * Real.exp (-s * μ)) := by ring
      _ = C₀ * μ * (Real.exp (-c₁ * t * μ) * Real.exp (-s * μ)) := by rw [hpow]
      _ ≤ C₀ * μ * Real.exp (-cmin * (t + s) * μ) := by gcongr
      _ ≤ (C₀ / cmin) / (t + s) := by
          rw [le_div_iff₀ (by linarith)]
          calc C₀ * μ * Real.exp (-cmin * (t + s) * μ) * (t + s)
              = C₀ * ((t + s) * μ * Real.exp (-cmin * (t + s) * μ)) := by ring
            _ ≤ C₀ * (1 / cmin) := mul_le_mul_of_nonneg_left hxe hC₀.le
            _ = C₀ / cmin := by ring
  · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
    obtain ⟨C_M, hC_M⟩ := exists_const_opNorm_mihlinLpCLM_le (N := d) hd1 hp1 hp_top
    obtain ⟨C_K, hC_K⟩ := exists_mihlin_bound_poissonTraceMultiplier hm hc d hα j
    refine ⟨(C_M : ℝ) * (C_K : ℝ) + 1, by positivity, fun {μ t s} hμ ht hs ψ ↦ ?_⟩
    let A : ℝ≥0 := C_K / Real.toNNReal (t + s)
    have hA_coe : (A : ℝ) = (C_K : ℝ) / (t + s) := by
      dsimp only [A]; rw [NNReal.coe_div, Real.coe_toNNReal _ (by linarith)]
    have hmA : ∀ k ≤ d, ∀ ξ' : EuclideanSpace ℝ (Fin d), ξ' ≠ 0 →
        ‖iteratedFDeriv ℝ k (poissonTraceMultiplier hm c hc μ α j t s) ξ'‖ ≤
          (A : ℝ) / ‖ξ'‖ ^ k := fun k hk ξ' hξ' ↦ by
      rw [hA_coe]; exact hC_K hμ ht hs k hk ξ' hξ'
    have htg := hasTemperateGrowth_poissonTraceMultiplier hm hc hα j hμ ht hs
    have hlp := mihlinLpCLM_toLp_schwartz hd1 hp1 hp_top htg hmA ψ
    have hnorm : ‖(SchwartzMap.fourierMultiplierCLM ℂ
          (poissonTraceMultiplier hm c hc μ α j t s) ψ).toLp p‖ ≤
        ((C_M : ℝ) * (C_K : ℝ) + 1) / (t + s) * ‖ψ.toLp p‖ := by
      rw [← hlp]
      refine (ContinuousLinearMap.le_opNorm _ _).trans <|
        mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      refine (hC_M _ htg A hmA).trans ?_
      rw [hA_coe, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at hnorm
    have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
    have hfin1 : eLpNorm (SchwartzMap.fourierMultiplierCLM ℂ
        (poissonTraceMultiplier hm c hc μ α j t s) ψ) p volume ≠ ⊤ :=
      ((SchwartzMap.fourierMultiplierCLM ℂ _ ψ).memLp p hp0 volume).eLpNorm_lt_top.ne
    have hfin2 : eLpNorm ψ p volume ≠ ⊤ := (ψ.memLp p hp0 volume).eLpNorm_lt_top.ne
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hnorm

end HigherOrderElliptic

end
