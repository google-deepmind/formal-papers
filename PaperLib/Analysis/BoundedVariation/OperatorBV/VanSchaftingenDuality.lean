/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BoundedVariation.OperatorBV.VanSchaftingenSlice

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.IteratedFDeriv.Homogeneous
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LittlewoodPaley
import TauCeti.Analysis.Fourier.MihlinHormander
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Truncated Fourier Parametrix and $L^{d/(d-1)}$ Norming Duality

For finite-dimensional real inner product spaces `E`, `V`, `W` with `d = dim_ℝ E ≥ 2` and an
`ℝ`-elliptic, cancelling homogeneous first-order symbol `A : E →L[ℝ] (V →L[ℝ] W)`, this module
completes the proof of Van Schaftingen's limiting $L^1 \to L^{d/(d-1)}$ Sobolev inequality under
standard Lean axioms:

1. **Uniform Mihlin bounds for dyadically truncated symbols**
   (`PaperLib.OperatorBV.exists_mihlin_bound_littlewoodPaley_trunc`): for any smooth bump `φ₀` and
   `0`-homogeneous smooth symbol `m : E → ℂ` on `{0}ᶜ`, the Littlewood--Paley partial-sum cutoffs
   `(φ₀ (2^{-n} • ξ) - φ₀ (2^n • ξ)) • m ξ` satisfy Mihlin's derivative bound uniformly in `n`.
2. **Dual $L^d$ test-field pairing bound**
   (`PaperLib.OperatorBV.exists_enorm_integral_inner_testFunction_le`): testing `A(D)u` against
   dyadically truncated elliptic Fourier parametrices of `ψ ∈ 𝓓(⊤, V)` and combining the
   Mihlin--Hörmander multiplier theorem at exponent `d ∈ (1, ∞)` with Plancherel's theorem and
   dominated convergence yields `‖∫ ⟪u, ψ⟫‖ₑ ≤ C ‖A(D)u‖_{L¹} ‖ψ‖_{L^d}`.
3. **Limiting $L^1 \to L^{d/(d-1)}$ Sobolev inequality**
   (`PaperLib.OperatorBV.exists_eLpNorm_sobolev_le_of_cancelling`): compact ball truncation,
   normalized bump mollification, and $L^p$ norming duality yield
   `‖u‖_{L^{d/(d-1)}(E)} ≤ C ‖A(D)u‖_{L¹(E)}` for all `u ∈ 𝓓(⊤, V)`.

## Main results

* `PaperLib.OperatorBV.exists_mihlin_bound_littlewoodPaley_trunc`
* `PaperLib.OperatorBV.exists_enorm_integral_inner_testFunction_le`
* `PaperLib.OperatorBV.exists_eLpNorm_sobolev_le_of_cancelling`

## References

* J. Van Schaftingen, *Limiting Sobolev inequalities for vector fields and canceling linear
  differential operators*, J. Eur. Math. Soc. (JEMS) 15 (2013), no. 3, 877–921.
* Pascal Steinke, *Inequalities for $\mathrm{BV}^{\mathbb{A}} $-Functions*, arXiv:2112.06019
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter FourierTransform MeasureTheory Metric OperatorBV Set
  TopologicalSpace TauCeti
open scoped ComplexInnerProductSpace ContDiff Convolution Distributions ENNReal FourierTransform
  InnerProductSpace LineDeriv NNReal Real SchwartzMap Topology

namespace PaperLib.OperatorBV

/-! ### Section 1: Uniform Mihlin Bounds for Dyadically Truncated Homogeneous Symbols -/

section TruncatedMihlin

private theorem exists_norm_iteratedFDeriv_bump_scale_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ₀ : ContDiffBump (0 : E)) (s : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ s (fun ζ : E ↦ φ₀ (r • ζ)) ξ‖ ≤ B / ‖ξ‖ ^ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · refine ⟨1, zero_le_one, fun {r} _ ξ _ ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (φ₀.nonneg (x := r • ξ)), pow_zero, div_one]
    exact φ₀.le_one
  · have hcont : Continuous (iteratedFDeriv ℝ s (φ₀ : E → ℝ)) :=
      (φ₀.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedFDeriv (by simp)
    have hcs : HasCompactSupport (iteratedFDeriv ℝ s (φ₀ : E → ℝ)) :=
      φ₀.hasCompactSupport.iteratedFDeriv s
    obtain ⟨M, hM⟩ := hcs.exists_bound_of_continuous hcont
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine ⟨φ₀.rOut ^ s * M, mul_nonneg (pow_nonneg φ₀.rOut_pos.le s) hM0, fun {r} hr ξ hξ ↦ ?_⟩
    have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    by_cases hball : ‖r • ξ‖ ≤ φ₀.rOut
    · have hr_le : r ≤ φ₀.rOut / ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hr.le] at hball
        exact (le_div_iff₀ hnξ).mpr hball
      rw [TauCeti.iteratedFDeriv_comp_const_smul_apply (φ₀ : E → ℝ) r ξ s, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hr.le s)]
      calc r ^ s * ‖iteratedFDeriv ℝ s (φ₀ : E → ℝ) (r • ξ)‖
          ≤ (φ₀.rOut / ‖ξ‖) ^ s * M :=
            mul_le_mul (pow_le_pow_left₀ hr.le hr_le s) (hM (r • ξ)) (norm_nonneg _)
              (pow_nonneg (div_nonneg φ₀.rOut_pos.le hnξ.le) s)
        _ = (φ₀.rOut ^ s * M) / ‖ξ‖ ^ s := by rw [div_pow, div_mul_eq_mul_div]
    · rw [not_le] at hball
      have hopen : IsOpen {ζ : E | φ₀.rOut < ‖r • ζ‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.const_smul r))
      have hev : (fun ζ : E ↦ φ₀ (r • ζ)) =ᶠ[𝓝 ξ] (fun _ ↦ (0 : ℝ)) := by
        filter_upwards [hopen.mem_nhds hball] with ζ hζ
        exact φ₀.zero_of_le_dist (by rw [dist_zero_right]; exact hζ.le)
      rw [hev.iteratedFDeriv ℝ s |>.eq_of_nhds, iteratedFDeriv_const_of_ne hs_pos.ne',
        Pi.zero_apply, norm_zero]
      exact div_nonneg (mul_nonneg (pow_nonneg φ₀.rOut_pos.le s) hM0) (pow_nonneg hnξ.le s)

/-- **Uniform Mihlin bound for Littlewood--Paley cutoff multipliers.**
For any smooth bump `φ₀ : ContDiffBump (0 : E)` and any `0`-homogeneous smooth symbol `m : E → ℂ`
on `{0}ᶜ`, the dyadic truncations `(φ₀ (2^{-n} • ξ) - φ₀ (2^n • ξ)) • m ξ` satisfy Mihlin's
derivative estimate of order `N` with a constant `A` independent of `n : ℕ`. -/
theorem exists_mihlin_bound_littlewoodPaley_trunc {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (φ₀ : ContDiffBump (0 : E)) {m : E → ℂ}
    (hm : ContDiffOn ℝ ∞ m {0}ᶜ) (hhom : ∀ t : ℝ, 0 < t → ∀ ξ : E, m (t • ξ) = m ξ) (N : ℕ) :
    ∃ A : ℝ≥0, ∀ (n : ℕ), ∀ k ≤ N, ∀ ξ : E, ξ ≠ 0 →
      ‖iteratedFDeriv ℝ k
          (fun ζ ↦ (φ₀ (((2 : ℝ) ^ (n : ℤ))⁻¹ • ζ) -
            φ₀ (((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ζ)) • m ζ) ξ‖ ≤
        A / ‖ξ‖ ^ k := by
  choose B hB0 hB using exists_norm_iteratedFDeriv_bump_scale_le φ₀
  obtain ⟨M₀, hM₀⟩ := TauCeti.exists_norm_iteratedFDeriv_le_div_pow_of_smul_eq (N := N)
    (hm.of_le (by simp)) hhom
  let c_k : ℕ → ℝ := fun k ↦
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (2 * B i) * (M₀ : ℝ)
  have hc0 (k : ℕ) : 0 ≤ c_k k := Finset.sum_nonneg fun i _ ↦ by
    have := hB0 i; positivity
  let A_tot : ℝ := ∑ k ∈ Finset.range (N + 1), c_k k
  have hA_nonneg : 0 ≤ A_tot := Finset.sum_nonneg fun k _ ↦ hc0 k
  refine ⟨⟨A_tot, hA_nonneg⟩, fun n k hk ξ hξ ↦ ?_⟩
  have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let r₁ : ℝ := ((2 : ℝ) ^ (n : ℤ))⁻¹
  let r₂ : ℝ := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹
  have hr₁ : 0 < r₁ := inv_pos.mpr (zpow_pos two_pos _)
  have hr₂ : 0 < r₂ := inv_pos.mpr (zpow_pos two_pos _)
  let χ_n : E → ℝ := fun ζ ↦ φ₀ (r₁ • ζ) - φ₀ (r₂ • ζ)
  have hχ_cd : ContDiff ℝ ∞ χ_n :=
    (φ₀.contDiff.comp (contDiff_id.const_smul r₁)).sub
      (φ₀.contDiff.comp (contDiff_id.const_smul r₂))
  have hχ_bd (i : ℕ) : ‖iteratedFDeriv ℝ i χ_n ξ‖ ≤ (2 * B i) / ‖ξ‖ ^ i := by
    have hf1 : ContDiffAt ℝ i (fun ζ : E ↦ φ₀ (r₁ • ζ)) ξ :=
      ((φ₀.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul r₁)).contDiffAt.of_le (by simp)
    have hf2 : ContDiffAt ℝ i (fun ζ : E ↦ φ₀ (r₂ • ζ)) ξ :=
      ((φ₀.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.const_smul r₂)).contDiffAt.of_le (by simp)
    dsimp only [χ_n]
    rw [show (fun ζ : E ↦ φ₀ (r₁ • ζ) - φ₀ (r₂ • ζ)) =
        (fun ζ : E ↦ φ₀ (r₁ • ζ)) - (fun ζ : E ↦ φ₀ (r₂ • ζ)) from rfl,
      iteratedFDeriv_sub_apply hf1 hf2]
    calc ‖iteratedFDeriv ℝ i (fun ζ ↦ φ₀ (r₁ • ζ)) ξ -
            iteratedFDeriv ℝ i (fun ζ ↦ φ₀ (r₂ • ζ)) ξ‖
        ≤ ‖iteratedFDeriv ℝ i (fun ζ ↦ φ₀ (r₁ • ζ)) ξ‖ +
            ‖iteratedFDeriv ℝ i (fun ζ ↦ φ₀ (r₂ • ζ)) ξ‖ := norm_sub_le _ _
      _ ≤ B i / ‖ξ‖ ^ i + B i / ‖ξ‖ ^ i := add_le_add (hB i hr₁ ξ hξ) (hB i hr₂ ξ hξ)
      _ = (2 * B i) / ‖ξ‖ ^ i := by ring
  have hU : IsOpen ({0}ᶜ : Set E) := isOpen_compl_singleton
  have hξU : ξ ∈ ({0}ᶜ : Set E) := hξ
  have hleib := norm_iteratedFDerivWithin_smul_le hχ_cd.contDiffOn hm hU.uniqueDiffOn hξU
    (n := k) (mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU hξU] at hleib
  change ‖iteratedFDeriv ℝ k (fun ζ ↦ χ_n ζ • m ζ) ξ‖ ≤ (A_tot / ‖ξ‖ ^ k)
  refine hleib.trans ?_
  calc ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_n ξ‖ * ‖iteratedFDeriv ℝ (k - i) m ξ‖
      ≤ ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * ((2 * B i) / ‖ξ‖ ^ i) * ((M₀ : ℝ) / ‖ξ‖ ^ (k - i)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine mul_le_mul (mul_le_mul_of_nonneg_left (hχ_bd i) (Nat.cast_nonneg _))
          (hM₀ (k - i) ((Nat.sub_le _ _).trans hk) ξ hξ) (norm_nonneg _) ?_
        have := hB0 i; positivity
    _ = c_k k / ‖ξ‖ ^ k := by
        dsimp only [c_k]; rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hpow : ‖ξ‖ ^ i * ‖ξ‖ ^ (k - i) = ‖ξ‖ ^ k := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, ← hpow, mul_inv]; ring
    _ ≤ A_tot / ‖ξ‖ ^ k := by
        gcongr
        exact Finset.single_le_sum (fun q _ ↦ hc0 q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

end TruncatedMihlin

/-! ### Section 2: Dual $L^d$ Test-Field Pairing Bound -/

section TestFieldPairing

private def coordSchwartz {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : E → H} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : H) : 𝓢(E, ℂ) :=
  (hc.comp_left (g := fun y : H ↦ ((⟪y, w⟫_ℝ : ℝ) : ℂ)) (by simp)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hf.inner ℝ contDiff_const))

private theorem coordSchwartz_apply {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : E → H} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (w : H) (x : E) :
    coordSchwartz hf hc w x = ((⟪f x, w⟫_ℝ : ℝ) : ℂ) := rfl

private theorem lineDerivOp_coordSchwartz_apply {E V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : E → V} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : V) (e x : E) :
    (∂_{e} (coordSchwartz hf hc v)) x = ((⟪fderiv ℝ f x e, v⟫_ℝ : ℝ) : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  set L : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSLFlip ℝ v)
  have hfun : (coordSchwartz hf hc v : E → ℂ) = ⇑L ∘ f := by
    ext y; simp [L, coordSchwartz_apply]
  rw [hfun, (L.hasFDerivAt.comp x (hf.differentiable (by simp) x).hasFDerivAt).fderiv]
  simp [L]

private theorem fourier_coordSchwartz_firstOrderApply {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : E →L[ℝ] (V →L[ℝ] W)) {u : E → V} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u)
    (j : Fin (Module.finrank ℝ W)) (ξ : E) :
    𝓕 (coordSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc)
      (stdOrthonormalBasis ℝ W j)) ξ =
      (2 * (Real.pi : ℂ) * Complex.I) *
        ∑ l : Fin (Module.finrank ℝ V),
          ((⟪A ξ (stdOrthonormalBasis ℝ V l), stdOrthonormalBasis ℝ W j⟫_ℝ : ℝ) : ℂ) *
            𝓕 (coordSchwartz hu hc (stdOrthonormalBasis ℝ V l)) ξ := by
  set bE := stdOrthonormalBasis ℝ E
  set bV := stdOrthonormalBasis ℝ V
  set bW := stdOrthonormalBasis ℝ W
  set uS : Fin (Module.finrank ℝ V) → 𝓢(E, ℂ) := fun l ↦ coordSchwartz hu hc (bV l)
  set fS : 𝓢(E, ℂ) :=
    coordSchwartz (contDiff_firstOrderApply A hu) (hasCompactSupport_firstOrderApply A hc) (bW j)
  have hf_eq : fS = ∑ r, ∑ l, ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ) • (∂_{bE r} (uS l)) := by
    ext x
    simp only [fS, uS, coordSchwartz_apply, _root_.sum_apply, _root_.smul_apply,
      lineDerivOp_coordSchwartz_apply, smul_eq_mul]
    rw [firstOrderApply_def, sum_inner]; push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs => rw [← bV.sum_repr' (fderiv ℝ u x (bE r))]
    simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]; push_cast
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm (bV l)]; ring
  change (SchwartzMap.fourierTransformCLM ℂ fS) ξ = _
  rw [hf_eq, map_sum, _root_.sum_apply]
  have hrow (r : Fin (Module.finrank ℝ E)) :
      (SchwartzMap.fourierTransformCLM ℂ
        (∑ l, ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ) • ∂_{bE r} (uS l))) ξ =
      ∑ l, (2 * (Real.pi : ℂ) * Complex.I) *
        (((⟪ξ, bE r⟫_ℝ : ℝ) : ℂ) * ((⟪A (bE r) (bV l), bW j⟫_ℝ : ℝ) : ℂ)) * 𝓕 (uS l) ξ := by
    rw [map_sum, _root_.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, _root_.smul_apply, smul_eq_mul]
    change _ * 𝓕 (∂_{bE r} (uS l)) ξ = _
    rw [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]; ring
  simp_rw [hrow]; rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hAξ : ⟪A ξ (bV l), bW j⟫_ℝ = ∑ r, ⟪ξ, bE r⟫_ℝ * ⟪A (bE r) (bV l), bW j⟫_ℝ := by
    conv_lhs => rw [← bE.sum_repr' ξ]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm (bE r) ξ]
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hAξ
  push_cast at hcast
  rw [hcast, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private theorem schwartz_inner_plancherel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (f g : 𝓢(E, ℂ)) :
    ∫ x, starRingEnd ℂ (f x) * g x = ∫ ξ, starRingEnd ℂ (𝓕 f ξ) * 𝓕 g ξ := by
  simpa [Complex.inner, mul_comm] using (SchwartzMap.integral_inner_fourier_fourier f g).symm

private theorem eLpNorm_fderiv_re_basis_sum_le {E W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    (bE : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W)
    (g : Fin (Module.finrank ℝ W) → 𝓢(E, ℂ))
    (Φ : 𝓢(E, W)) (hΦ : ∀ x, Φ x = ∑ j, (g j x).re • bW j) :
    eLpNorm (fderiv ℝ (Φ : E → W)) p volume ≤
      ∑ i, ∑ j, eLpNorm (⇑(∂_{bE i} (g j) : 𝓢(E, ℂ))) p volume := by
  let L_re (j : Fin (Module.finrank ℝ W)) : ℂ →L[ℝ] W :=
    (ContinuousLinearMap.toSpanSingleton ℝ (bW j)).comp Complex.reCLM
  have hpt_fderiv (x : E) :
      ‖fderiv ℝ (Φ : E → W) x‖ ≤ ∑ i, ∑ j, ‖(∂_{bE i} (g j)) x‖ := by
    set DΦ : E →L[ℝ] W := fderiv ℝ (Φ : E → W) x
    have hop : ‖DΦ‖ ≤ ∑ i, ‖DΦ (bE i)‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
      conv_lhs => rw [← bE.sum_repr' v]
      rw [map_sum, Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [map_smul, norm_smul, Real.norm_eq_abs, mul_comm ‖DΦ (bE i)‖ ‖v‖]
      have hin : |⟪bE i, v⟫_ℝ| ≤ ‖v‖ := by
        have h1 := abs_real_inner_le_norm (bE i) v
        rwa [bE.orthonormal.1 i, one_mul] at h1
      exact mul_le_mul_of_nonneg_right hin (norm_nonneg _)
    refine hop.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hfd_Φ : HasFDerivAt (Φ : E → W)
        (∑ j, (L_re j).comp (fderiv ℝ (g j : E → ℂ) x)) x := by
      have hΦ_eq : (Φ : E → W) = fun y ↦ ∑ j, L_re j (g j y) := by
        ext y; simp [hΦ y, L_re]
      rw [hΦ_eq]
      exact HasFDerivAt.fun_sum fun j _ ↦
        (L_re j).hasFDerivAt.comp x (((g j).smooth ⊤).differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ (Φ : E → W) x (bE i)‖ ≤ _
    rw [hfd_Φ.fderiv, _root_.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, L_re, ContinuousLinearMap.toSpanSingleton_apply,
      Complex.reCLM_apply, norm_smul, bW.orthonormal.1 j, mul_one, Real.norm_eq_abs,
      ← SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact Complex.abs_re_le_norm _
  let hC (i : Fin (Module.finrank ℝ E)) (j : Fin (Module.finrank ℝ W)) : E → ℂ :=
    fun x ↦ ((‖(∂_{bE i} (g j)) x‖ : ℝ) : ℂ)
  calc eLpNorm (fderiv ℝ (Φ : E → W)) p volume
      ≤ eLpNorm (∑ i, ∑ j, hC i j) p volume := by
        refine eLpNorm_mono (((Φ.smooth ⊤).continuous_fderiv (by simp)).aestronglyMeasurable)
          fun x ↦ ?_
        have hval : (∑ i, ∑ j, hC i j) x =
            ((∑ i, ∑ j, ‖(∂_{bE i} (g j)) x‖ : ℝ) : ℂ) := by
          simp [hC]
        rw [hval, Complex.norm_real, Real.norm_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        exact hpt_fderiv x
    _ ≤ ∑ i, eLpNorm (∑ j, hC i j) p volume := eLpNorm_sum_le hp1
    _ ≤ ∑ i, ∑ j, eLpNorm (hC i j) p volume :=
        Finset.sum_le_sum fun _ _ ↦ eLpNorm_sum_le hp1
    _ ≤ ∑ i, ∑ j, eLpNorm (⇑(∂_{bE i} (g j) : 𝓢(E, ℂ))) p volume :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          eLpNorm_mono
            (Complex.continuous_ofReal.comp (∂_{bE i} (g j)).continuous.norm).aestronglyMeasurable
            fun x ↦ by simp [hC]

/-- **Dual $L^d$ test-field pairing bound.**
For `dim_ℝ E ≥ 2` and any `ℝ`-elliptic, cancelling symbol `A : E →L[ℝ] (V →L[ℝ] W)`, there exists
`C > 0` such that `‖∫ ⟪u x, ψ x⟫_ℝ dx‖ₑ ≤ C * ‖A(D)u‖_{L¹(E)} * ‖ψ‖_{L^d(E)}` for all
`u, ψ ∈ 𝓓(⊤, V)`. -/
theorem exists_enorm_integral_inner_testFunction_le {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA_ell : IsEllipticSymbol A) (hA_canc : IsCancellingSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u ψ : 𝓓((⊤ : Opens E), V)),
      ‖∫ x, ⟪(u : E → V) x, (ψ : E → V) x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal C *
          eLpNorm (firstOrderApply A (u : E → V)) 1 volume *
          eLpNorm (ψ : E → V) (Module.finrank ℝ E : ℝ≥0∞) volume := by
  classical
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le zero_lt_two hE)
  set d := Module.finrank ℝ E
  obtain ⟨C_S, hCS_pos, hSchwartz⟩ :=
    exists_enorm_integral_inner_firstOrderApply_schwartz_le hE hA_ell hA_canc
  set bE := stdOrthonormalBasis ℝ E
  set bV := stdOrthonormalBasis ℝ V
  set bW := stdOrthonormalBasis ℝ W
  set N : ℕ := d + 1
  have hp1 : 1 < (d : ℝ≥0∞) := by exact_mod_cast (show 1 < d by omega)
  have hp_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
  obtain ⟨C_MH, hMH⟩ :=
    SchwartzMap.exists_eLpNorm_fourierMultiplierCLM_le_of_norm_iteratedFDeriv_le
      (V := E) (F := ℂ) (N := N) (show Module.finrank ℝ E < 2 * N by dsimp [N, d]; omega)
      hp1 hp_top
  let φ₀ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by positivity, by norm_num⟩
  let μ_sym (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (ξ : E) : ℂ :=
    -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ((⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ : ℝ) : ℂ)
  let m_rec (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (ξ : E) : ℂ :=
    -(((⟪gradRecoverySymbol hA_ell (bE i) ξ (bW j), bV l⟫_ℝ : ℝ) : ℂ))
  have hm_μ (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) :
      ContDiffOn ℝ ∞ (μ_sym j l) {0}ᶜ :=
    contDiffOn_const.mul <| Complex.ofRealCLM.contDiff.comp_contDiffOn <|
      (((ContinuousLinearMap.apply ℝ V (bW j)).contDiff.comp_contDiffOn
        (contDiffOn_parametrixSymbol hA_ell)).inner ℝ contDiffOn_const)
  have hm_rec (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) :
      ContDiffOn ℝ ∞ (m_rec i j l) {0}ᶜ :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn <|
      (((ContinuousLinearMap.apply ℝ V (bW j)).contDiff.comp_contDiffOn
        (contDiffOn_gradRecoverySymbol hA_ell (bE i))).inner ℝ contDiffOn_const)).neg
  have hhom_rec (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V))
      (t : ℝ) (ht : 0 < t) (ξ : E) : m_rec i j l (t • ξ) = m_rec i j l ξ := by
    simp [m_rec, gradRecoverySymbol_smul hA_ell (bE i) ht]
  have hMih (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) :=
    exists_mihlin_bound_littlewoodPaley_trunc φ₀ (hm_rec i j l) (hhom_rec i j l) N
  choose A_rec hA_rec using hMih
  set B_MH : ℝ≥0 := ∑ i, ∑ j, ∑ l, C_MH * A_rec i j l
  refine ⟨C_S * ((B_MH : ℝ) + 1), by positivity, fun u ψ ↦ ?_⟩
  let uS : Fin (Module.finrank ℝ V) → 𝓢(E, ℂ) :=
    fun l ↦ coordSchwartz u.contDiff u.hasCompactSupport (bV l)
  let ψS : Fin (Module.finrank ℝ V) → 𝓢(E, ℂ) :=
    fun l ↦ coordSchwartz ψ.contDiff ψ.hasCompactSupport (bV l)
  let f : E → W := firstOrderApply A (u : E → V)
  let fS : Fin (Module.finrank ℝ W) → 𝓢(E, ℂ) := fun j ↦
    coordSchwartz (contDiff_firstOrderApply A u.contDiff)
      (hasCompactSupport_firstOrderApply A u.hasCompactSupport) (bW j)
  let χ_fun (n : ℕ) (ξ : E) : ℝ :=
    φ₀ (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ) - φ₀ (((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
  let τ_S (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (n : ℕ) : 𝓢(E, ℂ) :=
    ∑ r ∈ Finset.Ioc (-(n : ℤ)) (n : ℤ), φ₀.littlewoodPaleyPiece (hm_μ j l) r
  let σ_S (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (n : ℕ) :
      𝓢(E, ℂ) :=
    ∑ r ∈ Finset.Ioc (-(n : ℤ)) (n : ℤ), φ₀.littlewoodPaleyPiece (hm_rec i j l) r
  have hτ_apply (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (n : ℕ) (ξ : E) :
      τ_S j l n ξ = χ_fun n ξ • μ_sym j l ξ := by
    simp only [τ_S, _root_.sum_apply]
    exact φ₀.sum_littlewoodPaleyPiece_Ioc (hm_μ j l) (by omega) ξ
  have hσ_apply (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V))
      (n : ℕ) (ξ : E) : σ_S i j l n ξ = χ_fun n ξ • m_rec i j l ξ := by
    simp only [σ_S, _root_.sum_apply]
    exact φ₀.sum_littlewoodPaleyPiece_Ioc (hm_rec i j l) (by omega) ξ
  have h2piI_ne : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hsym_deriv (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V))
      (n : ℕ) (ξ : E) :
      ((2 * (Real.pi : ℂ) * Complex.I) * ((⟪ξ, bE i⟫_ℝ : ℝ) : ℂ)) * τ_S j l n ξ =
        σ_S i j l n ξ := by
    rw [hτ_apply, hσ_apply]
    simp only [Complex.real_smul, μ_sym, m_rec, gradRecoverySymbol_def, real_inner_smul_left,
      smul_apply]
    push_cast
    calc (2 * ↑Real.pi * Complex.I * ↑⟪ξ, bE i⟫_ℝ) *
          (↑(χ_fun n ξ) * (-(2 * ↑Real.pi * Complex.I)⁻¹ *
            ↑⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ))
        = -(((2 * ↑Real.pi * Complex.I) * (2 * ↑Real.pi * Complex.I)⁻¹) *
            (↑(χ_fun n ξ) * (↑⟪ξ, bE i⟫_ℝ * ↑⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ))) := by
          ring
      _ = ↑(χ_fun n ξ) * -(↑⟪ξ, bE i⟫_ℝ * ↑⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ) := by
          rw [mul_inv_cancel₀ h2piI_ne, one_mul]; ring
  let g_S (j : Fin (Module.finrank ℝ W)) (n : ℕ) : 𝓢(E, ℂ) :=
    ∑ l, SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l)
  let L_re (j : Fin (Module.finrank ℝ W)) : ℂ →L[ℝ] W :=
    (ContinuousLinearMap.toSpanSingleton ℝ (bW j)).comp Complex.reCLM
  let Φ_S (n : ℕ) : 𝓢(E, W) := ∑ j, SchwartzMap.postcompCLM (𝕜 := ℝ) (L_re j) (g_S j n)
  have hΦ_apply (n : ℕ) (x : E) : Φ_S n x = ∑ j, (g_S j n x).re • bW j := by
    simp [Φ_S, L_re]
  -- Fourier-multiplier identity for directional derivatives of `g_S j n`
  have hderiv_g (i : Fin d) (j : Fin (Module.finrank ℝ W)) (l : Fin (Module.finrank ℝ V)) (n : ℕ) :
      ∂_{bE i} (SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l)) =
        SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l) := by
    have hF : 𝓕 (∂_{bE i} (SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l))) =
        𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l)) := by
      ext ξ
      rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourierMultiplierCLM_apply,
        SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply (τ_S j l n).hasTemperateGrowth,
        SchwartzMap.smulLeftCLM_apply_apply (σ_S i j l n).hasTemperateGrowth,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsym_deriv]
    simpa only [FourierTransform.fourierInv_fourier_eq] using
      congrArg (FourierTransform.fourierInv : 𝓢(E, ℂ) → 𝓢(E, ℂ)) hF
  -- Uniform `L^d` gradient bound on `Φ_S n`
  have hgrad_Φ (n : ℕ) :
      eLpNorm (fderiv ℝ (Φ_S n : E → W)) (d : ℝ≥0∞) volume ≤
        ENNReal.ofReal ((B_MH : ℝ) + 1) * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
    have hcoord_bd (i : Fin d) (j : Fin (Module.finrank ℝ W)) :
        eLpNorm (⇑(∂_{bE i} (g_S j n) : 𝓢(E, ℂ))) (d : ℝ≥0∞) volume ≤
          ((∑ l, C_MH * A_rec i j l : ℝ≥0) : ℝ≥0∞) * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
      have hlin_sum : ∂_{bE i} (g_S j n) =
          ∑ l, SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l) := by
        ext x
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, _root_.sum_apply]
        have hfd : HasFDerivAt (g_S j n : E → ℂ)
            (∑ l, fderiv ℝ
              (SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l) : E → ℂ) x) x := by
          have hg_eq : (g_S j n : E → ℂ) = fun y ↦ ∑ l,
              SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l) y := by
            ext y; simp [g_S, _root_.sum_apply]
          rw [hg_eq]
          exact HasFDerivAt.fun_sum fun l _ ↦
            (((SchwartzMap.fourierMultiplierCLM ℂ
              (τ_S j l n : E → ℂ) (ψS l)).smooth ⊤).differentiable (by simp) x).hasFDerivAt
        rw [hfd.fderiv, _root_.sum_apply]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [← SchwartzMap.lineDerivOp_apply_eq_fderiv, hderiv_g i j l n]
      rw [hlin_sum]
      calc eLpNorm (⇑(∑ l, SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l)))
              (d : ℝ≥0∞) volume
          ≤ ∑ l, eLpNorm (⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l)))
              (d : ℝ≥0∞) volume := by
            rw [show (⇑(∑ l, SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l)) :
                E → ℂ) = ∑ l, ⇑(SchwartzMap.fourierMultiplierCLM ℂ (σ_S i j l n : E → ℂ) (ψS l))
              from by ext x; simp [_root_.sum_apply]]
            exact eLpNorm_sum_le hp1.le
        _ ≤ ∑ l, (C_MH : ℝ≥0∞) * (A_rec i j l : ℝ≥0∞) *
              eLpNorm (ψS l : E → ℂ) (d : ℝ≥0∞) volume := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            refine hMH (σ_S i j l n).hasTemperateGrowth (fun k hk ξ hξ ↦ ?_) (ψS l)
            rw [funext (hσ_apply i j l n)]
            exact hA_rec i j l n k hk ξ hξ
        _ ≤ ∑ l, (C_MH : ℝ≥0∞) * (A_rec i j l : ℝ≥0∞) *
              eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
            refine Finset.sum_le_sum fun l _ ↦ ?_; gcongr
            refine eLpNorm_mono (ψS l).continuous.aestronglyMeasurable fun x ↦ ?_
            rw [coordSchwartz_apply, Complex.norm_real, Real.norm_eq_abs]
            simpa [bV.orthonormal.1 l] using abs_real_inner_le_norm ((ψ : E → V) x) (bV l)
        _ = ((∑ l, C_MH * A_rec i j l : ℝ≥0) : ℝ≥0∞) *
              eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
            rw [← Finset.sum_mul]
            exact congrArg (· * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume) (by push_cast; rfl)
    calc eLpNorm (fderiv ℝ (Φ_S n : E → W)) (d : ℝ≥0∞) volume
        ≤ ∑ i, ∑ j, eLpNorm (⇑(∂_{bE i} (g_S j n) : 𝓢(E, ℂ))) (d : ℝ≥0∞) volume :=
          eLpNorm_fderiv_re_basis_sum_le hp1.le bE bW (fun j ↦ g_S j n) (Φ_S n) (hΦ_apply n)
      _ ≤ ∑ i, ∑ j, ((∑ l, C_MH * A_rec i j l : ℝ≥0) : ℝ≥0∞) *
            eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcoord_bd i j
      _ = (B_MH : ℝ≥0∞) * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
          rw [← Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _, ← Finset.sum_mul]
          exact congrArg (· * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume)
            (by simp only [B_MH]; push_cast; rfl)
      _ ≤ ENNReal.ofReal ((B_MH : ℝ) + 1) * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
          gcongr; rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by linarith)
  -- Uniform pairing bound for every `n : ℕ`
  have hpair_n (n : ℕ) :
      ‖∫ x, ⟪f x, Φ_S n x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (C_S * ((B_MH : ℝ) + 1)) *
          eLpNorm f 1 volume * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
    calc ‖∫ x, ⟪f x, Φ_S n x⟫_ℝ‖ₑ
        ≤ ENNReal.ofReal C_S * eLpNorm f 1 volume *
            eLpNorm (fderiv ℝ (Φ_S n : E → W)) (d : ℝ≥0∞) volume := hSchwartz u (Φ_S n)
      _ ≤ ENNReal.ofReal C_S * eLpNorm f 1 volume *
            (ENNReal.ofReal ((B_MH : ℝ) + 1) * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume) := by
          gcongr; exact hgrad_Φ n
      _ = ENNReal.ofReal (C_S * ((B_MH : ℝ) + 1)) *
            eLpNorm f 1 volume * eLpNorm (ψ : E → V) (d : ℝ≥0∞) volume := by
          rw [ENNReal.ofReal_mul hCS_pos.le]; ring
  -- Plancherel identity for `∫ x, ⟪f x, Φ_S n x⟫_ℝ`
  have hint_F_pair (f₁ f₂ : 𝓢(E, ℂ)) :
      Integrable (fun ξ ↦ starRingEnd ℂ (𝓕 f₁ ξ) * 𝓕 f₂ ξ) volume := by
    obtain ⟨M₁, _, hM₁⟩ := (𝓕 f₁).decay 0 0
    refine ((𝓕 f₂).integrable.norm.const_mul M₁).mono'
      ((continuous_star.comp (𝓕 f₁).continuous).mul (𝓕 f₂).continuous).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj]
    have h1 : ‖𝓕 f₁ ξ‖ ≤ M₁ := by simpa using hM₁ ξ
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hplanch_n (n : ℕ) :
      ∫ x, ⟪f x, Φ_S n x⟫_ℝ =
        ∑ l, (∫ ξ, (χ_fun n ξ : ℂ) * starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ).re := by
    have hpt (x : E) : ⟪f x, Φ_S n x⟫_ℝ =
        ∑ j, (starRingEnd ℂ (fS j x) * g_S j n x).re := by
      rw [hΦ_apply, inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, coordSchwartz_apply, Complex.conj_ofReal, Complex.re_ofReal_mul,
        mul_comm]
    simp_rw [hpt]
    have hint_fg (j : Fin (Module.finrank ℝ W)) :
        Integrable (fun x ↦ starRingEnd ℂ (fS j x) * g_S j n x) volume := by
      have hc : Continuous (fun x ↦ starRingEnd ℂ (fS j x) * g_S j n x) :=
        (continuous_star.comp (fS j).continuous).mul (g_S j n).continuous
      have hcs : HasCompactSupport (fun x ↦ starRingEnd ℂ (fS j x) * g_S j n x) :=
        ((hasCompactSupport_firstOrderApply A u.hasCompactSupport).comp_left
          (g := fun y : W ↦ starRingEnd ℂ ((⟪y, bW j⟫_ℝ : ℝ) : ℂ)) (by simp)).mul_right
      exact hc.integrable_of_hasCompactSupport hcs
    have hint_fg_re (j : Fin (Module.finrank ℝ W)) :
        Integrable (fun x ↦ (starRingEnd ℂ (fS j x) * g_S j n x).re) volume :=
      Complex.reCLM.integrable_comp (hint_fg j)
    have hsum_F : ∑ j, ∫ x, (starRingEnd ℂ (fS j x) * g_S j n x).re =
        ∑ j, (∫ ξ, starRingEnd ℂ (𝓕 (fS j) ξ) * 𝓕 (g_S j n) ξ).re :=
      Finset.sum_congr rfl fun j _ ↦ by
        simp only [← Complex.reCLM_apply]
        rw [Complex.reCLM.integral_comp_comm (hint_fg j), schwartz_inner_plancherel]
    rw [integral_finsetSum _ fun j _ ↦ hint_fg_re j, hsum_F]
    have hFour_g (j : Fin (Module.finrank ℝ W)) (ξ : E) :
        𝓕 (g_S j n) ξ = ∑ l, (χ_fun n ξ : ℂ) * μ_sym j l ξ * 𝓕 (ψS l) ξ := by
      change (SchwartzMap.fourierTransformCLM ℂ (g_S j n)) ξ = _
      dsimp only [g_S]
      rw [map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change 𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (τ_S j l n : E → ℂ) (ψS l)) ξ = _
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply (τ_S j l n).hasTemperateGrowth, hτ_apply,
        smul_eq_mul, Complex.real_smul]
    -- Combine sum over `j` on the Fourier side away from `ξ = 0`
    rw [← Complex.re_sum, ← integral_finsetSum _ fun j _ ↦
      hint_F_pair (fS j) (g_S j n)]
    have hFour_f (j : Fin (Module.finrank ℝ W)) (ξ : E) :
        𝓕 (fS j) ξ = (2 * (Real.pi : ℂ) * Complex.I) *
          ∑ l : Fin (Module.finrank ℝ V),
            ((⟪A ξ (bV l), bW j⟫_ℝ : ℝ) : ℂ) * 𝓕 (uS l) ξ :=
      fourier_coordSchwartz_firstOrderApply A u.contDiff u.hasCompactSupport j ξ
    have hae_eq : (fun ξ ↦ ∑ j, starRingEnd ℂ (𝓕 (fS j) ξ) * 𝓕 (g_S j n) ξ) =ᵐ[volume]
        fun ξ ↦ ∑ l, (χ_fun n ξ : ℂ) * starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ := by
      filter_upwards [Measure.ae_ne (volume : Measure E) 0] with ξ hξ
      simp_rw [hFour_f, hFour_g]
      have hconj_2piI : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) *
          (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹) = 1 := by
        have hc : starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) =
            -(2 * (Real.pi : ℂ) * Complex.I) := by simp [map_ofNat]
        rw [hc, neg_mul_neg, mul_inv_cancel₀ h2piI_ne]
      have hmat (l' l : Fin (Module.finrank ℝ V)) :
          ∑ j, ((⟪A ξ (bV l'), bW j⟫_ℝ : ℝ) : ℂ) *
              ((⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ : ℝ) : ℂ) =
            if l' = l then 1 else 0 := by
        have hreal : ∑ j, ⟪A ξ (bV l'), bW j⟫_ℝ * ⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ =
            if l' = l then 1 else 0 := by
          have hsumW : ∑ j, ⟪A ξ (bV l'), bW j⟫_ℝ * ⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ =
              ⟪parametrixSymbol hA_ell ξ (A ξ (bV l')), bV l⟫_ℝ := by
            conv_rhs => rw [← bW.sum_repr' (A ξ (bV l'))]
            simp only [map_sum, map_smul, sum_inner, real_inner_smul_left]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (bW j)]
          rw [hsumW]
          have hleft := congrArg (fun L : V →L[ℝ] V ↦ L (bV l'))
            (parametrixSymbol_comp_symbol hA_ell hξ)
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hleft
          rw [hleft]
          by_cases hll : l' = l
          · subst hll; simp [bV.orthonormal.1 l']
          · simp [bV.orthonormal.2 hll, hll]
        have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal
        push_cast at hcast
        split_ifs at hcast ⊢ <;> simpa using hcast
      -- Algebraic rearrangement of the finite triple sum over `j, l', l`
      have hterm_j (j : Fin (Module.finrank ℝ W)) :
          starRingEnd ℂ ((2 * (Real.pi : ℂ) * Complex.I) *
              ∑ l', ((⟪A ξ (bV l'), bW j⟫_ℝ : ℝ) : ℂ) * 𝓕 (uS l') ξ) *
            ∑ l, (χ_fun n ξ : ℂ) * μ_sym j l ξ * 𝓕 (ψS l) ξ =
          ∑ l', ∑ l, starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) *
            (((⟪A ξ (bV l'), bW j⟫_ℝ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 (uS l') ξ)) *
            ((χ_fun n ξ : ℂ) * μ_sym j l ξ * 𝓕 (ψS l) ξ) := by
        rw [map_mul, map_sum, Finset.mul_sum]
        conv_lhs => arg 2; ext l; rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [map_mul, Complex.conj_ofReal]
      simp_rw [hterm_j]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l'; rw [Finset.sum_comm]
      have hcollapse (l' l : Fin (Module.finrank ℝ V)) :
          ∑ j, starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I) *
              (((⟪A ξ (bV l'), bW j⟫_ℝ : ℝ) : ℂ) * starRingEnd ℂ (𝓕 (uS l') ξ)) *
              ((χ_fun n ξ : ℂ) * μ_sym j l ξ * 𝓕 (ψS l) ξ) =
            (if l' = l then 1 else 0) *
              ((χ_fun n ξ : ℂ) * starRingEnd ℂ (𝓕 (uS l') ξ) * 𝓕 (ψS l) ξ) := by
        dsimp only [μ_sym]
        calc _ = (starRingEnd ℂ (2 * ↑Real.pi * Complex.I) * -(2 * ↑Real.pi * Complex.I)⁻¹) *
              (∑ j, (↑⟪A ξ (bV l'), bW j⟫_ℝ : ℂ) * ↑⟪parametrixSymbol hA_ell ξ (bW j), bV l⟫_ℝ) *
              ((χ_fun n ξ : ℂ) * starRingEnd ℂ (𝓕 (uS l') ξ) * 𝓕 (ψS l) ξ) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = _ := by rw [hconj_2piI, one_mul, hmat l' l]
      simp_rw [hcollapse]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l (fun l' _ hne ↦ by simp [hne]) (by simp)]
      simp
    have hint_χ (l : Fin (Module.finrank ℝ V)) :
        Integrable (fun ξ ↦ (χ_fun n ξ : ℂ) * starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ)
          volume := by
      have hχ_bdd (ξ : E) : ‖(χ_fun n ξ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 := φ₀.nonneg (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
        have h2 := φ₀.le_one (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
        have h3 := φ₀.nonneg (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
        have h4 := φ₀.le_one (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have hχ_cont : Continuous (fun ξ ↦ (χ_fun n ξ : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((φ₀.contDiff (n := 1)).continuous.comp (continuous_id.const_smul _)).sub
            ((φ₀.contDiff (n := 1)).continuous.comp (continuous_id.const_smul _)))
      refine (hint_F_pair (uS l) (ψS l)).mono
        ((hχ_cont.mul (continuous_star.comp (𝓕 (uS l)).continuous)).mul
          (𝓕 (ψS l)).continuous).aestronglyMeasurable
        (.of_forall fun ξ ↦ ?_)
      rw [mul_assoc, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_bdd ξ)
    rw [integral_congr_ae hae_eq, integral_finsetSum _ fun l _ ↦ hint_χ l, Complex.re_sum]
  -- Pass `n → ∞` via dominated convergence on each coordinate `l`
  have htendsto_pair :
      Tendsto (fun n : ℕ ↦ ∫ x, ⟪f x, Φ_S n x⟫_ℝ) atTop
        (𝓝 (∫ x, ⟪(u : E → V) x, (ψ : E → V) x⟫_ℝ)) := by
    simp_rw [hplanch_n]
    have htarget : ∫ x, ⟪(u : E → V) x, (ψ : E → V) x⟫_ℝ =
        ∑ l, (∫ ξ, starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ).re := by
      have hpt_uψ (x : E) : ⟪(u : E → V) x, (ψ : E → V) x⟫_ℝ =
          ∑ l, (starRingEnd ℂ (uS l x) * ψS l x).re := by
        have hreal := bV.sum_inner_mul_inner ((u : E → V) x) ((ψ : E → V) x)
        rw [← hreal]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp [uS, ψS, coordSchwartz_apply, real_inner_comm]
      simp_rw [hpt_uψ]
      have hint_uψ (l : Fin (Module.finrank ℝ V)) :
          Integrable (fun x ↦ starRingEnd ℂ (uS l x) * ψS l x) volume :=
        ((continuous_star.comp (uS l).continuous).mul
          (ψS l).continuous).integrable_of_hasCompactSupport
          ((u.hasCompactSupport.comp_left
            (g := fun y : V ↦ starRingEnd ℂ ((⟪y, bV l⟫_ℝ : ℝ) : ℂ)) (by simp)).mul_right)
      have hint_uψ_re (l : Fin (Module.finrank ℝ V)) :
          Integrable (fun x ↦ (starRingEnd ℂ (uS l x) * ψS l x).re) volume :=
        Complex.reCLM.integrable_comp (hint_uψ l)
      rw [integral_finsetSum _ fun l _ ↦ hint_uψ_re l]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [← Complex.reCLM_apply]
      rw [Complex.reCLM.integral_comp_comm (hint_uψ l), schwartz_inner_plancherel]
    rw [htarget]
    refine tendsto_finsetSum _ fun l _ ↦ Complex.continuous_re.continuousAt.tendsto.comp ?_
    have hMaj : Integrable (fun ξ ↦ ‖starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ‖) volume :=
      (hint_F_pair (uS l) (ψS l)).norm
    refine tendsto_integral_of_dominated_convergence
      (fun ξ ↦ ‖starRingEnd ℂ (𝓕 (uS l) ξ) * 𝓕 (ψS l) ξ‖) (fun n ↦ ?_) hMaj (fun n ↦ ?_) ?_
    · have hχ_cont : Continuous (fun ξ ↦ (χ_fun n ξ : ℂ)) :=
        Complex.continuous_ofReal.comp
          (((φ₀.contDiff (n := 1)).continuous.comp (continuous_id.const_smul _)).sub
            ((φ₀.contDiff (n := 1)).continuous.comp (continuous_id.const_smul _)))
      exact ((hχ_cont.mul (continuous_star.comp (𝓕 (uS l)).continuous)).mul
        (𝓕 (ψS l)).continuous).aestronglyMeasurable
    · refine .of_forall fun ξ ↦ ?_
      rw [mul_assoc, norm_mul]
      have hχ_bdd : ‖(χ_fun n ξ : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]
        have h1 := φ₀.nonneg (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
        have h2 := φ₀.le_one (x := ((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ)
        have h3 := φ₀.nonneg (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
        have h4 := φ₀.le_one (x := ((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      exact mul_le_of_le_one_left (norm_nonneg _) hχ_bdd
    · filter_upwards [Measure.ae_ne (volume : Measure E) 0] with ξ hξ
      have hnξ : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (2 * ‖ξ‖) one_lt_two
      obtain ⟨N₂, hN₂⟩ := pow_unbounded_of_one_lt (‖ξ‖⁻¹) one_lt_two
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (max N₁ N₂)] with n hn
      have hn1 : (2 : ℝ) ^ N₁ ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ one_le_two ((le_max_left N₁ N₂).trans hn)
      have hn2 : (2 : ℝ) ^ N₂ ≤ (2 : ℝ) ^ n :=
        pow_le_pow_right₀ one_le_two ((le_max_right N₁ N₂).trans hn)
      have hlow1 : φ₀ (((2 : ℝ) ^ (n : ℤ))⁻¹ • ξ) = 1 := by
        refine φ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
        rw [norm_smul, zpow_natCast, Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
        change ((2 : ℝ) ^ n)⁻¹ * ‖ξ‖ ≤ 1 / 2
        rw [inv_mul_le_iff₀ (by positivity)]
        linarith
      have hhigh0 : φ₀ (((2 : ℝ) ^ (-(n : ℤ)))⁻¹ • ξ) = 0 := by
        refine φ₀.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, zpow_neg, zpow_natCast, inv_inv,
          Real.norm_of_nonneg (by positivity)]
        change (1 : ℝ) ≤ (2 : ℝ) ^ n * ‖ξ‖
        have hgt : ‖ξ‖⁻¹ < (2 : ℝ) ^ n := hN₂.trans_le hn2
        have hmul := mul_lt_mul_of_pos_right hgt hnξ
        rw [inv_mul_cancel₀ hnξ.ne'] at hmul
        exact hmul.le
      dsimp only [χ_fun]; rw [hlow1, hhigh0]; simp
  exact le_of_tendsto ((ENNReal.continuous_coe.comp continuous_nnNorm).continuousAt.tendsto.comp
      htendsto_pair)
    (Eventually.of_forall hpair_n)

end TestFieldPairing

/-! ### Section 3: Limiting $L^1 \to L^{d/(d-1)}$ Sobolev Estimate via $L^p$ Norming Duality -/

section NormingDuality

/-- **Limiting $L^1 \to L^{d/(d-1)}$ Sobolev inequality for cancelling elliptic symbols.**
For `dim_ℝ E ≥ 2` and any `ℝ`-elliptic, cancelling symbol `A : E →L[ℝ] (V →L[ℝ] W)`, there exists
`C > 0` such that `‖u‖_{L^{d/(d-1)}(E)} ≤ C * ‖A(D)u‖_{L¹(E)}` for every `u ∈ 𝓓(⊤, V)`. -/
theorem exists_eLpNorm_sobolev_le_of_cancelling {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)}
    (hA_ell : IsEllipticSymbol A) (hA_canc : IsCancellingSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓((⊤ : Opens E), V),
      eLpNorm (u : E → V)
        ((Module.finrank ℝ E : ℝ≥0∞) / ((Module.finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume := by
  obtain ⟨C, hC_pos, hTest⟩ := exists_enorm_integral_inner_testFunction_le hE hA_ell hA_canc
  set d := Module.finrank ℝ E
  let q : ℝ≥0∞ := (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)
  let q' : ℝ≥0∞ := (d : ℝ≥0∞)
  have hq_conj : ENNReal.HolderConjugate q q' := by
    rw [ENNReal.holderConjugate_iff]
    have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have hd1_0 : ((d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show d - 1 ≠ 0 by omega)
    have hd1_top : ((d - 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top (d - 1)
    dsimp only [q, q']
    rw [ENNReal.inv_div (.inl hd1_top) (.inl hd1_0)]
    calc ((d - 1 : ℕ) : ℝ≥0∞) / (d : ℝ≥0∞) + ((d : ℝ≥0∞))⁻¹
        = (((d - 1 : ℕ) : ℝ≥0∞) + 1) / (d : ℝ≥0∞) := by
          symm; rw [div_eq_mul_inv, div_eq_mul_inv, add_mul, one_mul]
      _ = (d : ℝ≥0∞) / (d : ℝ≥0∞) := by
          congr 1; exact_mod_cast (show (d - 1) + 1 = d by omega)
      _ = 1 := ENNReal.div_self hd0 hd_top
  let _ : ENNReal.HolderConjugate q q' := hq_conj
  have : Fact (1 ≤ q') := ⟨hq_conj.symm.one_le⟩
  have hq'_ne_top : q' ≠ ⊤ := ENNReal.natCast_ne_top d
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  refine u.continuous.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le
    (𝕜 := ℝ) (q := q) (q' := q') fun g _ _ _ hg_top ↦ ?_
  obtain ⟨R₀, hR₀⟩ := u.hasCompactSupport.isCompact.isBounded.subset_ball (0 : E)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hu_sub_R : tsupport (u : E → V) ⊆ ball (0 : E) R :=
    hR₀.trans (ball_subset_ball (le_max_left R₀ 1))
  let g_R : E → V := (ball (0 : E) R).indicator g
  have hint_eq : ∫ x, ⟪(u : E → V) x, g x⟫_ℝ = ∫ x, ⟪(u : E → V) x, g_R x⟫_ℝ := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ ball (0 : E) R
    · simp [g_R, Set.indicator_of_mem hx]
    · have hu0 : (u : E → V) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hu_sub_R hm)
      simp [hu0]
  have hgR_le : eLpNorm g_R q' volume ≤ eLpNorm g q' volume :=
    eLpNorm_indicator_le g (measurableSet_ball (x := (0 : E)) (ε := R)).nullMeasurableSet
  have hgR_top : MemLp g_R ⊤ volume :=
    hg_top.indicator (measurableSet_ball (x := (0 : E)) (ε := R)).nullMeasurableSet
  have hgR_q' : MemLp g_R q' volume :=
    hgR_top.mono_exponent_of_measure_support_ne_top
      (fun x hx ↦ Set.indicator_of_notMem hx _) measure_ball_lt_top.ne le_top
  have hgR_int : Integrable g_R volume :=
    memLp_one_iff_integrable.mp <|
      hgR_top.mono_exponent_of_measure_support_ne_top
        (fun x hx ↦ Set.indicator_of_notMem hx _) measure_ball_lt_top.ne le_top
  have hgR_cs : HasCompactSupport g_R :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun x hx ↦
      ball_subset_closedBall (by by_contra h; exact hx (Set.indicator_of_notMem h _))
  let ρ_seq : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  let ψ_fun (k : ℕ) : E → V :=
    (ρ_seq k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g_R
  have hψ_cd (k : ℕ) : ContDiff ℝ ∞ (ψ_fun k) :=
    ((ρ_seq k).hasCompactSupport_normed (μ := volume)).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ_seq k).contDiff_normed hgR_int.locallyIntegrable
  have hψ_cs (k : ℕ) : HasCompactSupport (ψ_fun k) :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E) (ρ_seq k).rOut).add hgR_cs.isCompact)
      (subset_closure.trans ((ρ_seq k).tsupport_normed_convolution_subset))
  let ψ_test (k : ℕ) : 𝓓((⊤ : Opens E), V) :=
    ⟨ψ_fun k, hψ_cd k, hψ_cs k, fun _ _ ↦ Opens.mem_top _⟩
  have hψ_bd (k : ℕ) :
      ‖∫ x, ⟪(u : E → V) x, ψ_fun k x⟫_ℝ‖ₑ ≤
        (ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume) *
          eLpNorm g q' volume := by
    calc ‖∫ x, ⟪(u : E → V) x, ψ_fun k x⟫_ℝ‖ₑ
        ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume *
            eLpNorm (ψ_test k : E → V) q' volume := hTest u (ψ_test k)
      _ ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume *
            eLpNorm g_R q' volume := by
          gcongr
          exact TauCeti.eLpNorm_normed_convolution_le hq'_ne_top (ρ_seq k) hgR_q'
      _ ≤ ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : E → V)) 1 volume *
            eLpNorm g q' volume := by gcongr
  have hu_int : Integrable (u : E → V) volume :=
    u.contDiff.continuous.integrable_of_hasCompactSupport u.hasCompactSupport
  have htendsto := ContinuousLinearMap.tendsto_integral_bilin_normed_convolution_top
    (innerSL ℝ (E := V)) (ContDiffBump.tendsto_rOut_shrinking one_pos) hu_int hgR_top
  rw [hint_eq]
  exact le_of_tendsto ((ENNReal.continuous_coe.comp continuous_nnNorm).continuousAt.tendsto.comp
      htendsto)
    (Eventually.of_forall hψ_bd)

end NormingDuality

end PaperLib.OperatorBV
