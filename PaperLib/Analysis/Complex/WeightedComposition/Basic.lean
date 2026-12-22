/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
public import PaperLib.Analysis.Fourier.HardyComposition
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import TauCeti.Analysis.Fourier.Hardy.Multiplier
public import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Analytic Toeplitz Operators, Weighted Composition, and Iterated Spectral Containment on `H²`

This module develops analytic Toeplitz operators `T_ψ` and weighted composition operators
`W_{ψ, φ} = T_ψ ∘L C_φ` on the boundary Hardy Hilbert space `TauCeti.HardySpace` (`H²`) of the open
unit disk `Metric.ball (0 : ℂ) 1` under standard Lean axioms. It establishes their exact operator
norm, reproducing-kernel adjoints, isometric correspondence with boundary Toeplitz multipliers in
`TauCeti.hardyMultiplierAlgebra`, intertwining and unitary rotational conjugation laws,
invertibility rigidity, and the Cowen–Ko–Thompson–Tian spectral containment chain under uniformly
convergent iteration.

## Main definitions

- `PaperLib.HardySpace.analyticToeplitz`: the bounded analytic Toeplitz operator
  `T_ψ : HardySpace →L[ℂ] HardySpace` for a bounded holomorphic symbol `ψ ∈ H^∞(ball 0 1)`.
- `PaperLib.HardySpace.weightedCompositionOp`: the weighted composition operator
  `W_{ψ, φ} = T_ψ ∘L C_φ : HardySpace →L[ℂ] HardySpace` for `ψ ∈ H^∞(ball 0 1)` and a holomorphic
  self-map `φ` of `ball 0 1`.

## Main results

- `PaperLib.Complex.IsBoundedHolomorphicOn.comp_mapsTo`,
  `PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate`: closure of bounded holomorphic functions
  under precomposition with holomorphic maps and their iterates.
- `PaperLib.HardySpace.diskFunction_analyticToeplitz`,
  `PaperLib.HardySpace.eq_analyticToeplitz_iff`,
  `PaperLib.HardySpace.commute_analyticToeplitz`,
  `PaperLib.HardySpace.adjoint_analyticToeplitz_reproducingKernel`,
  `PaperLib.HardySpace.norm_analyticToeplitz_eq`: commutative algebra homomorphism laws, Szegő
  reproducing-kernel adjoints, and exact operator norm `‖T_ψ‖ = sSup ((fun z ↦ ‖ψ z‖) '' ball 0 1)`.
- `PaperLib.HardySpace.isBoundedHolomorphicOn_diskFunction_toeplitz`,
  `PaperLib.HardySpace.analyticToeplitz_diskFunction_toeplitz`,
  `PaperLib.HardySpace.existsUnique_hardyMultiplierAlgebra_toeplitz_eq_analyticToeplitz`,
  `PaperLib.HardySpace.compositionOp_comp_analyticToeplitz`: two-way bridge between
  `analyticToeplitz` and `TauCeti.toeplitz` on `TauCeti.hardyMultiplierAlgebra`, and the
  intertwining law `C_φ ∘L T_ψ = T_{ψ ∘ φ} ∘L C_φ`.
- `PaperLib.HardySpace.diskFunction_weightedCompositionOp`,
  `PaperLib.HardySpace.adjoint_weightedCompositionOp_reproducingKernel`,
  `PaperLib.HardySpace.norm_weightedCompositionOp_le`,
  `PaperLib.HardySpace.compositionOpRotation_conj_compositionOp`,
  `PaperLib.HardySpace.compositionOpRotation_conj_weightedCompositionOp`,
  `PaperLib.HardySpace.spectrum_compositionOp_rotation_conj`,
  `PaperLib.HardySpace.essentialSpectrum_compositionOp_rotation_conj`,
  `PaperLib.HardySpace.spectrum_weightedCompositionOp_rotation_conj`,
  `PaperLib.HardySpace.essentialSpectrum_weightedCompositionOp_rotation_conj`: disk-function
  evaluation, kernel adjoints, Littlewood-type norm bound, and unitary rotational conjugation of
  symbols, spectra, and Fredholm essential spectra.
- `PaperLib.HardySpace.isUnit_compositionOp_iff`,
  `PaperLib.HardySpace.isUnit_weightedCompositionOp_iff`,
  `PaperLib.HardySpace.zero_mem_spectrum_compositionOp_of_tendstoUniformlyOn`,
  `PaperLib.HardySpace.zero_mem_spectrum_weightedCompositionOp_of_tendstoUniformlyOn`,
  `PaperLib.HardySpace.spectrum_weightedCompositionOp_union_zero_eq_iterate`,
  `PaperLib.HardySpace.spectrum_weightedCompositionOp_subset`,
  `PaperLib.HardySpace.pointSpectrum_smul_compositionOp_subset_approximatePointSpectrum`,
  `PaperLib.HardySpace.cowenKoThompsonTian_uci_spectra`,
  `PaperLib.HardySpace.spectrum_weightedCompositionOp_eq_of_closure_pointSpectrum_eq`:
  biholomorphic automorphism characterization of invertible `C_φ`, non-invertibility under
  uniformly convergent iteration, unconditional spectral containment
  `σ(W_{ψ, φ}) ⊆ σ(ψ(a) • C_φ)`, and the Cowen–Ko–Thompson–Tian four-term spectral containment
  chain.

## References

- Carl C. Cowen (1988), *Linear fractional composition operators on H²*, Integral Equations and
  Operator Theory **11**, 151–160, `doi:10.1007/bf01272115`.
- Barbara D. MacCluer and Joel H. Shapiro (1986), *Angular derivatives and compact composition
  operators on the Hardy and Bergman spaces*, Canadian Journal of Mathematics **38** (4), 878–906,
  `doi:10.4153/cjm-1986-043-4`.
- Paul S. Bourdon, E. E. Fry, Christopher Hammond, and C. H. Spofford (2003), *Norms of
  linear-fractional composition operators*, Transactions of the American Mathematical Society
  **356** (6), 2459–2480, `doi:10.1090/s0002-9947-03-03374-9`.
- Carl C. Cowen, Eungil Ko, Dale Thompson, and Feng Tian (2016), *Spectra of some weighted
  composition operators on H²*, *Acta Sci. Math. (Szeged)* **82**, 221–234.
- Joel H. Shapiro (1993), *Composition Operators and Classical Function Theory*, Springer,
  `doi:10.1007/978-1-4612-0887-7`.
* Jessica Doctor, Timothy Hodges, Scott Kaschner, Alexander McFarland, Derek Thompson, *Spectra
  of Weighted Composition Operators with Quadratic Symbols*, arXiv:2111.07853 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.Complex

open _root_.Complex (IsBoundedHolomorphicOn)

/-- Precomposing a bounded holomorphic function on `Ω'` with a holomorphic map `φ : Ω → Ω'` yields
a bounded holomorphic function on `Ω`. -/
theorem IsBoundedHolomorphicOn.comp_mapsTo {Ω Ω' : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : IsBoundedHolomorphicOn Ω' ψ) (hφdiff : DifferentiableOn ℂ φ Ω)
    (hφmaps : MapsTo φ Ω Ω') : IsBoundedHolomorphicOn Ω (ψ ∘ φ) := by
  rcases hψ with ⟨hψd, M, hM0, hMb⟩
  exact ⟨hψd.comp hφdiff hφmaps, M, hM0, fun z hz ↦ hMb (φ z) (hφmaps hz)⟩

private lemma differentiableOn_iterate_aux {Ω : Set ℂ} {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ Ω) (hφmaps : MapsTo φ Ω Ω) :
    ∀ n : ℕ, DifferentiableOn ℂ (φ^[n]) Ω
  | 0 => differentiableOn_id
  | n + 1 => by
      rw [Function.iterate_succ']
      exact hφdiff.comp (differentiableOn_iterate_aux hφdiff hφmaps n) (hφmaps.iterate n)

/-- Precomposing a bounded holomorphic function on `Ω` with the `n`-th iterate of a holomorphic
self-map `φ : Ω → Ω` yields a bounded holomorphic function on `Ω`. -/
theorem IsBoundedHolomorphicOn.comp_iterate {Ω : Set ℂ} {ψ φ : ℂ → ℂ}
    (hψ : IsBoundedHolomorphicOn Ω ψ) (hφdiff : DifferentiableOn ℂ φ Ω)
    (hφmaps : MapsTo φ Ω Ω) (n : ℕ) : IsBoundedHolomorphicOn Ω (ψ ∘ φ^[n]) :=
  IsBoundedHolomorphicOn.comp_mapsTo hψ (differentiableOn_iterate_aux hφdiff hφmaps n)
    (hφmaps.iterate n)

end PaperLib.Complex

namespace PaperLib.HardySpace

open _root_.Complex _root_.TauCeti _root_.TauCeti.HardySpace

/-! ### 1. Analytic Toeplitz Operators on `H²` -/

section AnalyticToeplitz

private lemma ext_diskFunction {x y : HardySpace}
    (h : ∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = y.diskFunction z) : x = y := by
  rw [← sub_eq_zero, ← (x - y).eqOn_diskFunction_zero_iff]
  intro z hz
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  rw [sub_eq_add_neg, diskFunction_add _ _ hz_norm, ← neg_one_smul ℂ y, diskFunction_smul,
    neg_one_mul, ← sub_eq_add_neg, Pi.zero_apply, h z hz, sub_self]

private lemma sum_norm_sq_taylor_le_circleAverage {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ ^ 2 * r ^ (2 * n) ≤
      Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
  set b : ℕ → ℂ := fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR0 : 0 < R := hr0.trans_lt hrR
  have hf_cl : DiffContOnCl ℂ f (ball 0 R) :=
    (hf.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR1))).diffContOnCl
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hf.continuousOn.mono (sphere_subset_ball hR1))
  have hb_bound : ∀ n : ℕ, ‖b n‖ * r ^ n ≤ C * (r / R) ^ n := fun n ↦ by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR0 hf_cl hC
    have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hbn : ‖b n‖ ≤ C / R ^ n := by
      rw [show ‖b n‖ = ‖iteratedDeriv n f 0‖ / n.factorial by simp [b], div_le_iff₀ hfac]
      exact h1.trans_eq (by ring)
    calc ‖b n‖ * r ^ n ≤ (C / R ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right hbn (pow_nonneg hr0 n)
      _ = C * (r / R) ^ n := by rw [div_pow]; ring
  have hsum_abs : Summable fun n : ℕ ↦ ‖b n‖ * r ^ n :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) hb_bound
      ((summable_geometric_of_lt_one (div_nonneg hr0 hR0.le)
        ((div_lt_one hR0).mpr hrR)).mul_left C)
  let c : ℕ → ℂ := fun n ↦ b n * (r : ℂ) ^ n
  have hnorm_c : ∀ n : ℕ, ‖c n‖ = ‖b n‖ * r ^ n := fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  let u : HardySpace := ∑' n : ℕ, c n • hardyBasis n
  have hu_sum : Summable fun n : ℕ ↦ c n • hardyBasis n :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by
      rw [norm_smul, hardyBasis.orthonormal.1 n, mul_one, hnorm_c]
  have hu_repr : ∀ n : ℕ, hardyBasis.repr u n = c n := fun n ↦ by
    rw [HilbertBasis.repr_apply_apply, ← innerSL_apply_apply ℂ,
      ContinuousLinearMap.map_tsum _ hu_sum,
      tsum_eq_single n fun m hm ↦ by
        rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
          (orthonormal_iff_ite.mp hardyBasis.orthonormal n m).trans (ite_eq_right (Ne.symm hm)),
          mul_zero]]
    rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ) (E := HardySpace),
      inner_self_eq_one_of_norm_eq_one (hardyBasis.orthonormal.1 n), mul_one]
  let g : ℕ → C(UnitAddCircle, ℂ) := fun n ↦ c n • AddCircle.fourier (n : ℤ)
  have hg_sum : Summable g :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by rw [norm_smul, AddCircle.fourier_norm, mul_one,
        hnorm_c]
  have hu_coe : (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (∑' n : ℕ, g n) := by
    rw [← hardySubmodule.subtypeL_apply, ContinuousLinearMap.map_tsum _ hu_sum,
      ContinuousLinearMap.map_tsum _ hg_sum]
    congr 1; funext n; simp [g, coe_hardyBasis]
  have hu_ae : (u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =ᵐ[AddCircle.haarAddCircle]
      fun t : UnitAddCircle ↦ f ((r : ℂ) * AddCircle.toCircle t) := by
    rw [hu_coe]
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle
      (∑' n : ℕ, g n)] with t ht
    rw [ht]
    have hrt : (r : ℂ) * AddCircle.toCircle t ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        Circle.norm_coe, mul_one]
      exact hr1
    refine (tsum_apply hg_sum t).trans
      ((tsum_congr fun n ↦ ?_).trans (Complex.taylorSeries_eq_on_ball' hrt hf))
    simp only [g, c, b, sub_zero, smul_apply, smul_eq_mul, AddCircle.fourier_apply,
      natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, div_eq_inv_mul]
    ring
  have hu_norm : ‖u‖ ^ 2 = Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
    rw [← Submodule.norm_coe, ← Lp.integral_norm_sq_eq_norm_sq]
    calc (∫ t : UnitAddCircle, ‖(u : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) t‖ ^ 2
            ∂AddCircle.haarAddCircle)
        = ∫ t : UnitAddCircle, ‖f ((r : ℂ) * AddCircle.toCircle t)‖ ^ 2
            ∂AddCircle.haarAddCircle :=
          integral_congr_ae (hu_ae.mono fun t ht ↦ by dsimp only; rw [ht])
      _ = Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := by
          simpa only [add_zero] using AddCircle.integral_haarAddCircle_comp_toCircle
            (T := 1) (fun z ↦ ‖f z‖ ^ 2) 0 r
  have hparseval : ∑' n : ℕ, ‖c n‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (hardyBasis.repr u)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map, hu_repr] at h
    exact h.symm
  have hsum_c2 : Summable fun n : ℕ ↦ ‖c n‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hu_repr] using
      (lp.memℓp (hardyBasis.repr u)).summable (by norm_num)
  calc ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n)
      = ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 := Finset.sum_congr rfl fun n _ ↦ by
        rw [hnorm_c, mul_pow, ← pow_mul, mul_comm 2 n]
    _ ≤ ∑' n : ℕ, ‖c n‖ ^ 2 := hsum_c2.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)
    _ = Real.circleAverage (fun z ↦ ‖f z‖ ^ 2) 0 r := hparseval.trans hu_norm

private lemma summable_norm_sq_taylor_mul_and_tsum_le {ψ : ℂ → ℂ}
    (hψdiff : DifferentiableOn ℂ ψ (ball 0 1)) {M : ℝ}
    (hMb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) (x : HardySpace) :
    let b : ℕ → ℂ := fun n ↦ iteratedDeriv n (ψ * x.diskFunction) 0 / (n.factorial : ℂ)
    Summable (fun n : ℕ ↦ ‖b n‖ ^ 2) ∧ ∑' n : ℕ, ‖b n‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
  intro b
  have hmul_diff : DifferentiableOn ℂ (ψ * x.diskFunction) (ball 0 1) :=
    hψdiff.mul x.differentiableOn_diskFunction
  have hfin : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := fun N ↦ by
    have hcont : Tendsto (fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n))
        (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ‖b n‖ ^ 2)) := by
      have hc : Continuous fun r : ℝ ↦ ∑ n ∈ Finset.range N, ‖b n‖ ^ 2 * r ^ (2 * n) := by
        fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto
        (fun r : ℝ ↦ M ^ 2 * Real.circleAverage (fun z ↦ ‖x.diskFunction z‖ ^ 2) 0 r)
        (𝓝[<] 1) (𝓝 (M ^ 2 * ‖x‖ ^ 2)) :=
      x.tendsto_circleAverage_norm_sq_diskFunction.const_mul (M ^ 2)
    refine le_of_tendsto_of_tendsto hcont hlim ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r ⟨hr0, hr1⟩
    refine (sum_norm_sq_taylor_le_circleAverage hmul_diff hr0.le hr1 N).trans ?_
    have hsp_sub : sphere (0 : ℂ) |r| ⊆ ball 0 1 := by
      rw [abs_of_nonneg hr0.le]; exact sphere_subset_ball hr1
    have h1_int : CircleIntegrable (fun z ↦ ‖(ψ * x.diskFunction) z‖ ^ 2) 0 r :=
      ((hmul_diff.continuousOn.mono hsp_sub).norm.pow 2).circleIntegrable'
    have h2_int : CircleIntegrable (fun z ↦ M ^ 2 * ‖x.diskFunction z‖ ^ 2) 0 r :=
      (continuousOn_const.mul
        ((x.differentiableOn_diskFunction.continuousOn.mono hsp_sub).norm.pow 2)).circleIntegrable'
    have hsmul := circleAverage_fun_smul (a := M ^ 2)
      (f := fun z ↦ ‖x.diskFunction z‖ ^ 2) (c := 0) (R := r)
    simp only [smul_eq_mul] at hsmul
    rw [← hsmul]
    refine Real.circleAverage_mono h1_int h2_int fun z hz ↦ ?_
    simp only [Pi.mul_apply, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hMb z (hsp_sub hz)) 2)
      (sq_nonneg _)
  have hsum : Summable fun n : ℕ ↦ ‖b n‖ ^ 2 :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_range_le hfin⟩

private def analyticToeplitzFun (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (x : HardySpace) : HardySpace :=
  hardyBasis.repr.symm
    ⟨fun n ↦ iteratedDeriv n (ψ * x.diskFunction) 0 / (n.factorial : ℂ),
      memℓp_gen (by
        rcases hψ.2 with ⟨M, _, hMb⟩
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
          (summable_norm_sq_taylor_mul_and_tsum_le hψ.1 hMb x).1)⟩

private lemma diskFunction_analyticToeplitzFun (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (x : HardySpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (analyticToeplitzFun ψ hψ x).diskFunction z = ψ z * x.diskFunction z := by
  have hmul_diff : DifferentiableOn ℂ (ψ * x.diskFunction) (ball 0 1) :=
    hψ.1.mul x.differentiableOn_diskFunction
  rw [diskFunction_def]
  have hcoeff : ∀ n : ℕ,
      AddCircle.fourierCoeff ((analyticToeplitzFun ψ hψ x : HardySpace) :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) (n : ℤ) =
      iteratedDeriv n (ψ * x.diskFunction) 0 / (n.factorial : ℂ) := fun n ↦ by
    rw [← hardyBasis_repr, analyticToeplitzFun, LinearIsometryEquiv.apply_symm_apply]
    rfl
  simp_rw [hcoeff]
  simpa only [sub_zero, div_eq_inv_mul, Pi.mul_apply] using
    Complex.taylorSeries_eq_on_ball' hz hmul_diff

private lemma norm_analyticToeplitzFun_le (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) (x : HardySpace) :
    ‖analyticToeplitzFun ψ hψ x‖ ≤ M * ‖x‖ := by
  have hsq : ‖analyticToeplitzFun ψ hψ x‖ ^ 2 ≤ M ^ 2 * ‖x‖ ^ 2 := by
    rw [analyticToeplitzFun, LinearIsometryEquiv.norm_map]
    have hnorm := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (⟨fun n ↦ iteratedDeriv n (ψ * x.diskFunction) 0 / (n.factorial : ℂ),
        memℓp_gen (by
          rcases hψ.2 with ⟨M', _, hMb'⟩
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
            (summable_norm_sq_taylor_mul_and_tsum_le hψ.1 hMb' x).1)⟩ :
        lp (fun _ : ℕ ↦ ℂ) 2)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]
    exact (summable_norm_sq_taylor_mul_and_tsum_le hψ.1 hMb x).2
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0,
    Real.sqrt_sq (norm_nonneg x)] at hsqrt

/-- **Analytic Toeplitz operator on the Hardy space `H²`**. Given a bounded holomorphic function
`ψ : ℂ → ℂ` on `Metric.ball (0 : ℂ) 1`, `analyticToeplitz ψ hψ : HardySpace →L[ℂ] HardySpace` is
the unique bounded linear operator satisfying `(T_ψ x).diskFunction z = ψ z * x.diskFunction z` for
all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def analyticToeplitz (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) : HardySpace →L[ℂ] HardySpace :=
  LinearMap.mkContinuous
    { toFun := analyticToeplitzFun ψ hψ
      map_add' := fun x y ↦ ext_diskFunction fun z hz ↦ by
        have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        rw [diskFunction_analyticToeplitzFun _ _ _ hz, diskFunction_add _ _ hz_norm,
          diskFunction_add _ _ hz_norm, diskFunction_analyticToeplitzFun _ _ _ hz,
          diskFunction_analyticToeplitzFun _ _ _ hz, mul_add]
      map_smul' := fun c x ↦ ext_diskFunction fun z hz ↦ by
        rw [RingHom.id_apply, diskFunction_analyticToeplitzFun _ _ _ hz, diskFunction_smul,
          diskFunction_smul, diskFunction_analyticToeplitzFun _ _ _ hz, mul_left_comm] }
    (Classical.choose hψ.2)
    (fun x ↦ norm_analyticToeplitzFun_le ψ hψ (Classical.choose_spec hψ.2).1
      (Classical.choose_spec hψ.2).2 x)

/-- Evaluation of the holomorphic disk function of `analyticToeplitz ψ hψ x` inside the open unit
disk: `(T_ψ x).diskFunction z = ψ z * x.diskFunction z`. -/
@[simp, grind =]
theorem diskFunction_analyticToeplitz {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (x : HardySpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (analyticToeplitz ψ hψ x).diskFunction z = ψ z * x.diskFunction z :=
  diskFunction_analyticToeplitzFun ψ hψ x hz

/-- Uniqueness characterization of `analyticToeplitz` by its pointwise action on disk functions. -/
theorem eq_analyticToeplitz_iff {T : HardySpace →L[ℂ] HardySpace} {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) :
    T = analyticToeplitz ψ hψ ↔
      ∀ x : HardySpace, ∀ z ∈ ball (0 : ℂ) 1, (T x).diskFunction z = ψ z * x.diskFunction z := by
  refine ⟨fun h x z hz ↦ h ▸ diskFunction_analyticToeplitz hψ x hz, fun h ↦ ?_⟩
  ext1 x
  exact ext_diskFunction fun z hz ↦ (h x z hz).trans (diskFunction_analyticToeplitz hψ x hz).symm

/-- Congruence of `analyticToeplitz`: symbols agreeing on `Metric.ball 0 1` induce equal analytic
Toeplitz operators. -/
theorem analyticToeplitz_congr {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) (h : EqOn ψ₁ ψ₂ (ball 0 1)) :
    analyticToeplitz ψ₁ hψ₁ = analyticToeplitz ψ₂ hψ₂ :=
  (eq_analyticToeplitz_iff hψ₂).mpr fun x z hz ↦ by
    rw [diskFunction_analyticToeplitz hψ₁ x hz, h hz]

/-- Constant symbol `z ↦ c` induces scalar multiplication `c • id` on `HardySpace`. -/
@[simp]
theorem analyticToeplitz_const (c : ℂ)
    {hc : Complex.IsBoundedHolomorphicOn (ball 0 1) (fun _ ↦ c)} :
    analyticToeplitz (fun _ ↦ c) hc = c • ContinuousLinearMap.id ℂ HardySpace :=
  ((eq_analyticToeplitz_iff hc).mpr fun x _ _ ↦ by simp [diskFunction_smul]).symm

/-- The zero symbol induces the zero operator on `HardySpace`. -/
@[simp]
theorem analyticToeplitz_zero {h₀ : Complex.IsBoundedHolomorphicOn (ball 0 1) 0} :
    analyticToeplitz 0 h₀ = 0 :=
  ((eq_analyticToeplitz_iff h₀).mpr fun _ _ _ ↦ by simp).symm

/-- The constant symbol `1` induces the identity operator on `HardySpace`. -/
@[simp]
theorem analyticToeplitz_one {h₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) 1} :
    analyticToeplitz 1 h₁ = ContinuousLinearMap.id ℂ HardySpace :=
  ((eq_analyticToeplitz_iff h₁).mpr fun _ _ _ ↦ by simp).symm

/-- Additivity of `analyticToeplitz` in the symbol. -/
theorem analyticToeplitz_add {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) :
    analyticToeplitz (ψ₁ + ψ₂) (hψ₁.add hψ₂) =
      analyticToeplitz ψ₁ hψ₁ + analyticToeplitz ψ₂ hψ₂ :=
  ((eq_analyticToeplitz_iff (hψ₁.add hψ₂)).mpr fun x z hz ↦ by
    rw [add_apply, diskFunction_add _ _ (mem_ball_zero_iff.mp hz),
      diskFunction_analyticToeplitz hψ₁ x hz, diskFunction_analyticToeplitz hψ₂ x hz,
      Pi.add_apply, add_mul]).symm

/-- Negation of the symbol negates `analyticToeplitz`. -/
theorem analyticToeplitz_neg {ψ : ℂ → ℂ} (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) :
    analyticToeplitz (-ψ) hψ.neg = -analyticToeplitz ψ hψ :=
  ((eq_analyticToeplitz_iff hψ.neg).mpr fun x z hz ↦ by
    rw [neg_apply, ← neg_one_smul ℂ (analyticToeplitz ψ hψ x), diskFunction_smul,
      diskFunction_analyticToeplitz hψ x hz, Pi.neg_apply, neg_one_mul, neg_mul]).symm

/-- Subtraction of symbols corresponds to subtraction of `analyticToeplitz` operators. -/
theorem analyticToeplitz_sub {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) :
    analyticToeplitz (ψ₁ - ψ₂) (hψ₁.sub hψ₂) =
      analyticToeplitz ψ₁ hψ₁ - analyticToeplitz ψ₂ hψ₂ :=
  calc analyticToeplitz (ψ₁ - ψ₂) (hψ₁.sub hψ₂)
      = analyticToeplitz (ψ₁ + -ψ₂) (hψ₁.add hψ₂.neg) :=
        analyticToeplitz_congr _ _ fun _ _ ↦ sub_eq_add_neg _ _
    _ = analyticToeplitz ψ₁ hψ₁ + analyticToeplitz (-ψ₂) hψ₂.neg :=
        analyticToeplitz_add hψ₁ hψ₂.neg
    _ = analyticToeplitz ψ₁ hψ₁ - analyticToeplitz ψ₂ hψ₂ := by
        rw [analyticToeplitz_neg, sub_eq_add_neg]

/-- Complex scalar homogeneity of `analyticToeplitz`. -/
theorem analyticToeplitz_smul (c : ℂ) {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) :
    analyticToeplitz (c • ψ) (hψ.smul c) = c • analyticToeplitz ψ hψ :=
  ((eq_analyticToeplitz_iff (hψ.smul c)).mpr fun x z hz ↦ by
    rw [smul_apply, diskFunction_smul, diskFunction_analyticToeplitz hψ x hz,
      Pi.smul_apply, smul_eq_mul, mul_assoc]).symm

/-- Multiplicativity of `analyticToeplitz`: `T_{ψ₁ * ψ₂} = T_{ψ₁} ∘L T_{ψ₂}`. -/
theorem analyticToeplitz_mul {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) :
    analyticToeplitz (ψ₁ * ψ₂) (hψ₁.mul hψ₂) =
      (analyticToeplitz ψ₁ hψ₁).comp (analyticToeplitz ψ₂ hψ₂) :=
  ((eq_analyticToeplitz_iff (hψ₁.mul hψ₂)).mpr fun x z hz ↦ by
    rw [ContinuousLinearMap.comp_apply, diskFunction_analyticToeplitz hψ₁ _ hz,
      diskFunction_analyticToeplitz hψ₂ x hz, Pi.mul_apply, mul_assoc]).symm

/-- Any two analytic Toeplitz operators on `HardySpace` commute. -/
theorem commute_analyticToeplitz {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) :
    Commute (analyticToeplitz ψ₁ hψ₁) (analyticToeplitz ψ₂ hψ₂) := by
  rw [Commute, SemiconjBy, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ← analyticToeplitz_mul, ← analyticToeplitz_mul]
  exact analyticToeplitz_congr _ _ fun z _ ↦ mul_comm (ψ₁ z) (ψ₂ z)

/-- Adjoint action of `analyticToeplitz` on Szegő reproducing kernels:
`T_ψ^* k_w = conj(ψ w) • k_w`. -/
@[simp]
theorem adjoint_analyticToeplitz_reproducingKernel {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (w : ball (0 : ℂ) 1) :
    (analyticToeplitz ψ hψ).adjoint (reproducingKernel w) =
      starRingEnd ℂ (ψ w) • reproducingKernel w := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
    diskFunction_analyticToeplitz hψ x w.property,
    inner_smul_left (𝕜 := ℂ) (E := HardySpace), RingHomCompTriple.comp_apply, RingHom.id_apply,
    inner_reproducingKernel]

/-- Operator-norm bound for `analyticToeplitz` from a uniform modulus bound on `ball 0 1`. -/
theorem norm_analyticToeplitz_le_of_forall_norm_le {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {M : ℝ} (hM0 : 0 ≤ M)
    (hMb : ∀ z ∈ ball (0 : ℂ) 1, ‖ψ z‖ ≤ M) :
    ‖analyticToeplitz ψ hψ‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM0 (norm_analyticToeplitzFun_le ψ hψ hM0 hMb)

/-- **Exact operator norm of an analytic Toeplitz operator**:
`‖T_ψ‖ = sup_{z ∈ ball 0 1} ‖ψ z‖`. -/
theorem norm_analyticToeplitz_eq {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) :
    ‖analyticToeplitz ψ hψ‖ = sSup ((fun z ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) := by
  set S : Set ℝ := (fun z ↦ ‖ψ z‖) '' ball (0 : ℂ) 1
  have hne : S.Nonempty := ⟨‖ψ 0‖, 0, mem_ball_self one_pos, rfl⟩
  have hbdd : BddAbove S := by
    rcases hψ.2 with ⟨M, _, hMb⟩
    exact ⟨M, by rintro _ ⟨z, hz, rfl⟩; exact hMb z hz⟩
  refine le_antisymm ?_ ?_
  · have h0 : 0 ≤ sSup S :=
      (norm_nonneg (ψ 0)).trans (le_csSup hbdd ⟨0, mem_ball_self one_pos, rfl⟩)
    exact norm_analyticToeplitz_le_of_forall_norm_le hψ h0 fun z hz ↦ le_csSup hbdd ⟨z, hz, rfl⟩
  · refine csSup_le hne ?_
    rintro _ ⟨w, hw, rfl⟩
    have hkw_pos : 0 < ‖reproducingKernel ⟨w, hw⟩‖ :=
      norm_pos_iff.mpr (reproducingKernel_ne_zero ⟨w, hw⟩)
    have hle : ‖starRingEnd ℂ (ψ w) • reproducingKernel ⟨w, hw⟩‖ ≤
        ‖(analyticToeplitz ψ hψ).adjoint‖ * ‖reproducingKernel ⟨w, hw⟩‖ := by
      rw [← adjoint_analyticToeplitz_reproducingKernel hψ ⟨w, hw⟩]
      exact (analyticToeplitz ψ hψ).adjoint.le_opNorm (reproducingKernel ⟨w, hw⟩)
    rw [norm_smul, Complex.norm_conj, ContinuousLinearMap.adjoint.norm_map] at hle
    exact le_of_mul_le_mul_right hle hkw_pos

/-! ### Correspondence with Boundary Toeplitz Multipliers and Intertwining -/

/-- The analytic Toeplitz operator with symbol `id` coincides with the unilateral shift
`TauCeti.toeplitz (fourierLp ∞ 1)` on `HardySpace`. -/
theorem analyticToeplitz_id_eq_toeplitz_fourierLp_one :
    analyticToeplitz (fun z : ℂ ↦ z) Complex.isBoundedHolomorphicOn_id_ball =
      TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) := by
  refine ContinuousLinearMap.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.2 hardyBasis.dense_span) ?_
  rintro _ ⟨n, rfl⟩
  rw [toeplitz_fourierLp_one_hardyBasis]
  refine ext_diskFunction fun z hz ↦ ?_
  rw [diskFunction_analyticToeplitz _ _ hz, diskFunction_hardyBasis, diskFunction_hardyBasis,
    pow_succ']

private lemma diskFunction_toeplitz_apply
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) (x : HardySpace)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (TauCeti.toeplitz a x).diskFunction z =
      (TauCeti.toeplitz a (hardyBasis 0)).diskFunction z * x.diskFunction z := by
  let S : HardySpace →L[ℂ] HardySpace := TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1)
  have hS1 : ∀ y : HardySpace, (S y).diskFunction z = z * y.diskFunction z := fun y ↦ by
    change (TauCeti.toeplitz (AddCircle.fourierLp (T := 1) ∞ 1) y).diskFunction z = _
    rw [← analyticToeplitz_id_eq_toeplitz_fourierLp_one, diskFunction_analyticToeplitz _ y hz]
  have hS_pow : ∀ (n : ℕ) (y : HardySpace),
      ((S ^ n) y).diskFunction z = z ^ n * y.diskFunction z := fun n ↦ by
    induction n with
    | zero => intro y; simp
    | succ n ih =>
      intro y
      rw [pow_succ', mul_apply_eq_comp, hS1, ih, ← mul_assoc, ← pow_succ']
  have hcomm : Commute (TauCeti.toeplitz a) S :=
    (TauCeti.commute_toeplitz_fourierLp_one_iff a).mpr ha
  let L₁ : HardySpace →L[ℂ] ℂ := (diskEvaluation ⟨z, hz⟩).comp (TauCeti.toeplitz a)
  let L₂ : HardySpace →L[ℂ] ℂ :=
    (TauCeti.toeplitz a (hardyBasis 0)).diskFunction z • diskEvaluation ⟨z, hz⟩
  have hL : L₁ = L₂ := by
    refine ContinuousLinearMap.ext_on
      (Submodule.dense_iff_topologicalClosure_eq_top.2 hardyBasis.dense_span) ?_
    rintro _ ⟨n, rfl⟩
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, diskEvaluation_apply,
      smul_eq_mul, diskFunction_hardyBasis]
    have hhn : hardyBasis n = (S ^ n) (hardyBasis 0) := by
      rw [← toeplitz_fourierLp_natCast, toeplitz_fourierLp_natCast_hardyBasis, add_zero]
    have hcomm_n : TauCeti.toeplitz a ((S ^ n) (hardyBasis 0)) =
        (S ^ n) (TauCeti.toeplitz a (hardyBasis 0)) :=
      DFunLike.congr_fun (hcomm.pow_right n).eq (hardyBasis 0)
    rw [hhn, hcomm_n, hS_pow n _, mul_comm]
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, smul_apply, diskEvaluation_apply,
    smul_eq_mul] using DFunLike.congr_fun hL x

/-- For every boundary analytic multiplier `a ∈ TauCeti.hardyMultiplierAlgebra`, the holomorphic
disk function of `toeplitz a (hardyBasis 0)` is bounded by `‖a‖` on `ball 0 1` (hence belongs to
`H^∞(ball 0 1)`). -/
theorem isBoundedHolomorphicOn_diskFunction_toeplitz
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    Complex.IsBoundedHolomorphicOn (ball 0 1)
      (TauCeti.toeplitz a (hardyBasis 0)).diskFunction := by
  refine ⟨(TauCeti.toeplitz a (hardyBasis 0)).differentiableOn_diskFunction,
    ‖a‖, norm_nonneg a, fun w hw ↦ ?_⟩
  have hadj : (TauCeti.toeplitz a).adjoint (reproducingKernel ⟨w, hw⟩) =
      starRingEnd ℂ ((TauCeti.toeplitz a (hardyBasis 0)).diskFunction w) •
        reproducingKernel ⟨w, hw⟩ := by
    refine ext_inner_right ℂ fun x ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, inner_reproducingKernel,
      diskFunction_toeplitz_apply ha x hw,
      inner_smul_left (𝕜 := ℂ) (E := HardySpace), RingHomCompTriple.comp_apply, RingHom.id_apply,
      inner_reproducingKernel]
  have hkw_pos : 0 < ‖reproducingKernel ⟨w, hw⟩‖ :=
    norm_pos_iff.mpr (reproducingKernel_ne_zero ⟨w, hw⟩)
  have hle : ‖starRingEnd ℂ ((TauCeti.toeplitz a (hardyBasis 0)).diskFunction w) •
      reproducingKernel ⟨w, hw⟩‖ ≤
      ‖(TauCeti.toeplitz a).adjoint‖ * ‖reproducingKernel ⟨w, hw⟩‖ := by
    rw [← hadj]
    exact (TauCeti.toeplitz a).adjoint.le_opNorm (reproducingKernel ⟨w, hw⟩)
  rw [norm_smul, Complex.norm_conj, ContinuousLinearMap.adjoint.norm_map] at hle
  exact (le_of_mul_le_mul_right hle hkw_pos).trans (TauCeti.norm_toeplitz_le a)

/-- Every boundary analytic Toeplitz operator `TauCeti.toeplitz a` (`a ∈ hardyMultiplierAlgebra`)
agrees with `analyticToeplitz` of its evaluation on `hardyBasis 0`. -/
theorem analyticToeplitz_diskFunction_toeplitz
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) :
    analyticToeplitz (TauCeti.toeplitz a (hardyBasis 0)).diskFunction
      (isBoundedHolomorphicOn_diskFunction_toeplitz ha) = TauCeti.toeplitz a :=
  ((eq_analyticToeplitz_iff _).mpr fun x _ hz ↦ diskFunction_toeplitz_apply ha x hz).symm

/-- If `ψ ∈ H^∞(ball 0 1)` agrees on `ball 0 1` with the disk function of
`TauCeti.toeplitz a (hardyBasis 0)` for `a ∈ TauCeti.hardyMultiplierAlgebra`, then
`analyticToeplitz ψ hψ = TauCeti.toeplitz a`. -/
theorem analyticToeplitz_eq_toeplitz_of_eqOn
    {a : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))}
    (ha : a ∈ TauCeti.hardyMultiplierAlgebra) {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ)
    (heq : EqOn ψ (TauCeti.toeplitz a (hardyBasis 0)).diskFunction (ball 0 1)) :
    analyticToeplitz ψ hψ = TauCeti.toeplitz a :=
  (analyticToeplitz_congr hψ (isBoundedHolomorphicOn_diskFunction_toeplitz ha) heq).trans
    (analyticToeplitz_diskFunction_toeplitz ha)

/-- Conversely, every `analyticToeplitz ψ hψ` is represented by a unique boundary multiplier
`a : TauCeti.hardyMultiplierAlgebra` via `TauCeti.toeplitz a = analyticToeplitz ψ hψ`. -/
theorem existsUnique_hardyMultiplierAlgebra_toeplitz_eq_analyticToeplitz {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) :
    ∃! a : TauCeti.hardyMultiplierAlgebra, TauCeti.toeplitz a = analyticToeplitz ψ hψ := by
  rw [TauCeti.existsUnique_toeplitz_eq_iff_commute, ← analyticToeplitz_id_eq_toeplitz_fourierLp_one]
  exact commute_analyticToeplitz hψ Complex.isBoundedHolomorphicOn_id_ball

/-- **Composition–Toeplitz intertwining**: `C_φ ∘L T_ψ = T_{ψ ∘ φ} ∘L C_φ`. -/
theorem compositionOp_comp_analyticToeplitz {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    (compositionOp φ hφdiff hφmaps).comp (analyticToeplitz ψ hψ) =
      (analyticToeplitz (ψ ∘ φ)
          (PaperLib.Complex.IsBoundedHolomorphicOn.comp_mapsTo hψ hφdiff hφmaps)).comp
        (compositionOp φ hφdiff hφmaps) := by
  ext1 x
  refine ext_diskFunction fun z hz ↦ ?_
  simp [hz, hφmaps hz]

end AnalyticToeplitz

/-! ### 2. Weighted Composition Operators and Rotational Unitary Conjugation -/

section WeightedComposition

/-- **Weighted composition operator on the Hardy space `H²`**: for a bounded holomorphic weight
`ψ ∈ H^∞(ball 0 1)` and a holomorphic self-map `φ` of `ball 0 1`,
`W_{ψ, φ} = T_ψ ∘L C_φ : HardySpace →L[ℂ] HardySpace`. -/
def weightedCompositionOp (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (φ : ℂ → ℂ)
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) : HardySpace →L[ℂ] HardySpace :=
  (analyticToeplitz ψ hψ).comp (compositionOp φ hφdiff hφmaps)

/-- Definitional factorization `W_{ψ, φ} = T_ψ ∘L C_φ`. -/
theorem weightedCompositionOp_def (ψ : ℂ → ℂ)
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (φ : ℂ → ℂ)
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1))
    (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp ψ hψ φ hφdiff hφmaps =
      (analyticToeplitz ψ hψ).comp (compositionOp φ hφdiff hφmaps) := (rfl)

/-- Evaluation of the holomorphic disk function of `W_{ψ, φ} x` inside the open unit disk:
`(W_{ψ, φ} x).diskFunction z = ψ z * x.diskFunction (φ z)`. -/
@[simp, grind =]
theorem diskFunction_weightedCompositionOp {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (x : HardySpace) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (weightedCompositionOp ψ hψ φ hφdiff hφmaps x).diskFunction z =
      ψ z * x.diskFunction (φ z) := by
  rw [weightedCompositionOp_def, ContinuousLinearMap.comp_apply,
    diskFunction_analyticToeplitz hψ _ hz, diskFunction_compositionOp hφdiff hφmaps x hz]

/-- Congruence of `weightedCompositionOp` under equality of weight and composition symbols on
`ball 0 1`. -/
theorem weightedCompositionOp_congr {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₁)
    (hψ₂ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ₂) {φ₁ φ₂ : ℂ → ℂ}
    (hφ₁diff : DifferentiableOn ℂ φ₁ (ball 0 1)) (hφ₁maps : MapsTo φ₁ (ball 0 1) (ball 0 1))
    (hφ₂diff : DifferentiableOn ℂ φ₂ (ball 0 1)) (hφ₂maps : MapsTo φ₂ (ball 0 1) (ball 0 1))
    (hψ : EqOn ψ₁ ψ₂ (ball 0 1)) (hφ : EqOn φ₁ φ₂ (ball 0 1)) :
    weightedCompositionOp ψ₁ hψ₁ φ₁ hφ₁diff hφ₁maps =
      weightedCompositionOp ψ₂ hψ₂ φ₂ hφ₂diff hφ₂maps := by
  rw [weightedCompositionOp_def, weightedCompositionOp_def, analyticToeplitz_congr hψ₁ hψ₂ hψ,
    compositionOp_congr hφ₁diff hφ₁maps hφ₂diff hφ₂maps hφ]

/-- A constant weight `z ↦ c` scales the composition operator by `c`. -/
@[simp]
theorem weightedCompositionOp_const (c : ℂ)
    {hc : Complex.IsBoundedHolomorphicOn (ball 0 1) (fun _ ↦ c)} {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp (fun _ ↦ c) hc φ hφdiff hφmaps =
      c • compositionOp φ hφdiff hφmaps := by
  rw [weightedCompositionOp_def, analyticToeplitz_const, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.id_comp]

/-- Weight `1` recovers the unweighted composition operator `C_φ`. -/
@[simp]
theorem weightedCompositionOp_one {h₁ : Complex.IsBoundedHolomorphicOn (ball 0 1) 1} {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp 1 h₁ φ hφdiff hφmaps = compositionOp φ hφdiff hφmaps := by
  rw [weightedCompositionOp_def, analyticToeplitz_one, ContinuousLinearMap.id_comp]

/-- Weight `0` yields the zero operator. -/
@[simp]
theorem weightedCompositionOp_zero {h₀ : Complex.IsBoundedHolomorphicOn (ball 0 1) 0} {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    weightedCompositionOp 0 h₀ φ hφdiff hφmaps = 0 := by
  rw [weightedCompositionOp_def, analyticToeplitz_zero, ContinuousLinearMap.zero_comp]

/-- Adjoint action of `weightedCompositionOp` on Szegő reproducing kernels:
`W_{ψ, φ}^* k_w = conj(ψ w) • k_{φ w}`. -/
@[simp]
theorem adjoint_weightedCompositionOp_reproducingKernel {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (w : ball (0 : ℂ) 1) :
    (weightedCompositionOp ψ hψ φ hφdiff hφmaps).adjoint (reproducingKernel w) =
      starRingEnd ℂ (ψ w) • reproducingKernel ⟨φ w, hφmaps w.property⟩ := by
  rw [weightedCompositionOp_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.comp_apply, adjoint_analyticToeplitz_reproducingKernel, map_smul,
    adjoint_compositionOp_reproducingKernel]

/-- Operator-norm bound for `weightedCompositionOp` via the supremum norm of `ψ` and Littlewood's
subordination bound for `C_φ`. -/
theorem norm_weightedCompositionOp_le {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    ‖weightedCompositionOp ψ hψ φ hφdiff hφmaps‖ ≤
      sSup ((fun z ↦ ‖ψ z‖) '' ball (0 : ℂ) 1) * √((1 + ‖φ 0‖) / (1 - ‖φ 0‖)) := by
  rw [weightedCompositionOp_def, ← norm_analyticToeplitz_eq hψ]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_compositionOp_le hφdiff hφmaps) (norm_nonneg _))

/-- Conjugating a weighted composition operator `W_{ψ, φ}` by the unitary rotation `C_ζ` (`‖ζ‖ = 1`)
yields `W_{ψ_ζ, φ_ζ}` with `ψ_ζ(z) = ψ(ζ * z)` and `φ_ζ(z) = conj(ζ) * φ(ζ * z)`. -/
theorem compositionOpRotation_conj_weightedCompositionOp {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hψζ : Complex.IsBoundedHolomorphicOn (ball 0 1) (fun z ↦ ψ (ζ * z)))
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).comp
      ((weightedCompositionOp ψ hψ φ hφdiff hφmaps).comp
        (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint) =
      weightedCompositionOp (fun z ↦ ψ (ζ * z)) hψζ
        (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps := by
  have hζ' : ‖starRingEnd ℂ ζ‖ = 1 := by simpa [Complex.norm_conj] using hζ
  rw [adjoint_compositionOpRotation ζ hζ]
  ext1 x
  refine ext_diskFunction fun z hz ↦ ?_
  have hrot1 : DifferentiableOn ℂ (fun w : ℂ ↦ ζ * w) (ball 0 1) :=
    (differentiable_const ζ |>.mul differentiable_id).differentiableOn
  have hmaps1 : MapsTo (fun w : ℂ ↦ ζ * w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hζ, one_mul]; exact mem_ball_zero_iff.mp hw
  have hrot2 : DifferentiableOn ℂ (fun w : ℂ ↦ starRingEnd ℂ ζ * w) (ball 0 1) :=
    (differentiable_const _ |>.mul differentiable_id).differentiableOn
  have hmaps2 : MapsTo (fun w : ℂ ↦ starRingEnd ℂ ζ * w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hζ', one_mul]; exact mem_ball_zero_iff.mp hw
  rw [toContinuousLinearMap_compositionOpRotation ζ hζ hrot1 hmaps1,
    toContinuousLinearMap_compositionOpRotation (starRingEnd ℂ ζ) hζ' hrot2 hmaps2]
  simp [hz, hmaps1 hz, hφmaps (hmaps1 hz)]

/-- Conjugating a composition operator `C_φ` by the unitary rotation `C_ζ` (`‖ζ‖ = 1`) yields the
composition operator with rotated symbol `z ↦ conj(ζ) * φ(ζ * z)`. -/
theorem compositionOpRotation_conj_compositionOp {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).comp
      ((compositionOp φ hφdiff hφmaps).comp
        (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint) =
      compositionOp (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps := by
  have h := compositionOpRotation_conj_weightedCompositionOp
    (Complex.isBoundedHolomorphicOn_one (ball 0 1)) hφdiff hφmaps hζ
    (Complex.isBoundedHolomorphicOn_one (ball 0 1)) hφζdiff hφζmaps
  simpa using h

private lemma spectrum_rotation_conj_eq (T : HardySpace →L[ℂ] HardySpace) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    spectrum ℂ ((compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).comp
      (T.comp (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint)) =
      spectrum ℂ T := by
  let e : HardySpace ≃L[ℂ] HardySpace := (compositionOpRotation ζ hζ).toContinuousLinearEquiv
  let u : (HardySpace →L[ℂ] HardySpace)ˣ :=
    ⟨(e : HardySpace →L[ℂ] HardySpace), (e.symm : HardySpace →L[ℂ] HardySpace),
      ContinuousLinearMap.ext e.right_inv, ContinuousLinearMap.ext e.left_inv⟩
  have hadj : (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint =
      (u⁻¹ : (HardySpace →L[ℂ] HardySpace)ˣ) := by
    rw [adjoint_compositionOpRotation ζ hζ, ← symm_compositionOpRotation ζ hζ]; rfl
  have hconj : (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).comp
      (T.comp (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint) =
      (u : HardySpace →L[ℂ] HardySpace) * T * (u⁻¹ : (HardySpace →L[ℂ] HardySpace)ˣ) := by
    rw [hadj, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_assoc]
  rw [hconj]
  exact spectrum.units_conjugate

private lemma essentialSpectrum_rotation_conj_eq (T : HardySpace →L[ℂ] HardySpace)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ContinuousLinearMap.essentialSpectrum ℂ
      ((compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).comp
        (T.comp (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint)) =
      ContinuousLinearMap.essentialSpectrum ℂ T := by
  let e : HardySpace ≃L[ℂ] HardySpace := (compositionOpRotation ζ hζ).toContinuousLinearEquiv
  let eL : HardySpace →L[ℂ] HardySpace := e
  let eR : HardySpace →L[ℂ] HardySpace := e.symm
  have hadj : (compositionOpRotation ζ hζ : HardySpace →L[ℂ] HardySpace).adjoint = eR := by
    rw [adjoint_compositionOpRotation ζ hζ, ← symm_compositionOpRotation ζ hζ]; rfl
  ext μ
  rw [ContinuousLinearMap.mem_essentialSpectrum_iff, ContinuousLinearMap.mem_essentialSpectrum_iff,
    not_iff_not, hadj]
  have hshift : eL.comp (T.comp eR) - μ • (1 : HardySpace →L[ℂ] HardySpace) =
      eL.comp ((T - μ • (1 : HardySpace →L[ℂ] HardySpace)).comp eR) := by
    ext1 x; simp [eL, eR, e.apply_symm_apply]
  rw [hshift]
  refine ⟨fun h ↦ ?_, fun h ↦ (h.comp_equiv e.symm).equiv_comp e⟩
  convert (h.comp_equiv e).equiv_comp e.symm using 1
  ext1 x; simp [eL, eR, e.symm_apply_apply]

/-- Rotational unitary invariance of the spectrum of a composition operator. -/
theorem spectrum_compositionOp_rotation_conj {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    spectrum ℂ (compositionOp (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps) =
      spectrum ℂ (compositionOp φ hφdiff hφmaps) := by
  rw [← compositionOpRotation_conj_compositionOp hφdiff hφmaps hζ hφζdiff hφζmaps]
  exact spectrum_rotation_conj_eq _ hζ

/-- Rotational unitary invariance of the Fredholm essential spectrum of a composition operator. -/
theorem essentialSpectrum_compositionOp_rotation_conj {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    ContinuousLinearMap.essentialSpectrum ℂ
      (compositionOp (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps) =
      ContinuousLinearMap.essentialSpectrum ℂ (compositionOp φ hφdiff hφmaps) := by
  rw [← compositionOpRotation_conj_compositionOp hφdiff hφmaps hζ hφζdiff hφζmaps]
  exact essentialSpectrum_rotation_conj_eq _ hζ

/-- Rotational unitary invariance of the spectrum of a weighted composition operator. -/
theorem spectrum_weightedCompositionOp_rotation_conj {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hψζ : Complex.IsBoundedHolomorphicOn (ball 0 1) (fun z ↦ ψ (ζ * z)))
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    spectrum ℂ (weightedCompositionOp (fun z ↦ ψ (ζ * z)) hψζ
      (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps) =
      spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) := by
  rw [← compositionOpRotation_conj_weightedCompositionOp hψ hφdiff hφmaps hζ hψζ hφζdiff hφζmaps]
  exact spectrum_rotation_conj_eq _ hζ

/-- Rotational unitary invariance of the Fredholm essential spectrum of a weighted composition
operator. -/
theorem essentialSpectrum_weightedCompositionOp_rotation_conj {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {ζ : ℂ} (hζ : ‖ζ‖ = 1)
    (hψζ : Complex.IsBoundedHolomorphicOn (ball 0 1) (fun z ↦ ψ (ζ * z)))
    (hφζdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1))
    (hφζmaps : MapsTo (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) (ball 0 1) (ball 0 1)) :
    ContinuousLinearMap.essentialSpectrum ℂ
      (weightedCompositionOp (fun z ↦ ψ (ζ * z)) hψζ
        (fun z ↦ starRingEnd ℂ ζ * φ (ζ * z)) hφζdiff hφζmaps) =
      ContinuousLinearMap.essentialSpectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) := by
  rw [← compositionOpRotation_conj_weightedCompositionOp hψ hφdiff hφmaps hζ hψζ hφζdiff hφζmaps]
  exact essentialSpectrum_rotation_conj_eq _ hζ

end WeightedComposition

/-! ### 3. Invertibility Rigidity and Spectral Containment under Uniformly Convergent Iteration -/

section UCISpectra

/-- Every analytic Toeplitz operator whose symbol does not vanish identically on `ball 0 1` is
injective on `HardySpace`. -/
theorem analyticToeplitz_injective_of_not_eqOn_zero {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) (hne : ¬ EqOn ψ 0 (ball 0 1)) :
    Function.Injective (analyticToeplitz ψ hψ) := by
  intro x y hxy
  rw [← sub_eq_zero] at hxy ⊢
  rw [← map_sub] at hxy
  set u := x - y
  by_contra hu_ne
  have hnot0 : ¬ EqOn u.diskFunction 0 (ball 0 1) := mt u.eqOn_diskFunction_zero_iff.mp hu_ne
  simp only [EqOn, Pi.zero_apply, not_forall] at hnot0
  obtain ⟨w₀, hw₀, hu_w₀⟩ := hnot0
  have hcont_u : ContinuousAt u.diskFunction w₀ :=
    (u.analyticOnNhd_diskFunction w₀ hw₀).continuousAt
  have hev : ψ =ᶠ[𝓝 w₀] 0 := by
    filter_upwards [isOpen_ball.mem_nhds hw₀, hcont_u.eventually_ne hu_w₀] with z hz huz
    have hmul : ψ z * u.diskFunction z = 0 := by
      rw [← diskFunction_analyticToeplitz hψ u hz, hxy, diskFunction_zero]
    exact (mul_eq_zero.mp hmul).resolve_right huz
  exact hne ((hψ.1.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball 0 1).isPreconnected hw₀ hev)

/-- **Invertibility characterization of `compositionOp`**: `C_φ` is invertible in
`HardySpace →L[ℂ] HardySpace` if and only if `φ` admits a holomorphic two-sided inverse
`χ : ball 0 1 → ball 0 1`. -/
theorem isUnit_compositionOp_iff {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsUnit (compositionOp φ hφdiff hφmaps) ↔
      ∃ χ : ℂ → ℂ, DifferentiableOn ℂ χ (ball 0 1) ∧ MapsTo χ (ball 0 1) (ball 0 1) ∧
        (∀ z ∈ ball (0 : ℂ) 1, χ (φ z) = z) ∧ ∀ w ∈ ball (0 : ℂ) 1, φ (χ w) = w := by
  refine ⟨fun hu ↦ ?_, ?_⟩
  · obtain ⟨u, hu_eq⟩ := hu
    let S : HardySpace →L[ℂ] HardySpace := (u⁻¹ : (HardySpace →L[ℂ] HardySpace)ˣ)
    have hCS : (compositionOp φ hφdiff hφmaps).comp S = ContinuousLinearMap.id ℂ HardySpace := by
      rw [← hu_eq]; exact u.mul_inv
    set χ : ℂ → ℂ := (S (hardyBasis 1)).diskFunction
    have hχdiff : DifferentiableOn ℂ χ (ball 0 1) :=
      (S (hardyBasis 1)).differentiableOn_diskFunction
    have hχ_ana : AnalyticOnNhd ℂ χ (ball 0 1) := (S (hardyBasis 1)).analyticOnNhd_diskFunction
    have hφ_ana : AnalyticOnNhd ℂ φ (ball 0 1) := hφdiff.analyticOnNhd isOpen_ball
    have hbasis_comp : ∀ (m : ℕ), ∀ z ∈ ball (0 : ℂ) 1,
        (S (hardyBasis m)).diskFunction (φ z) = z ^ m := fun m z hz ↦ by
      have hm := DFunLike.congr_fun hCS (hardyBasis m)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hm
      rw [← diskFunction_compositionOp hφdiff hφmaps (S (hardyBasis m)) hz, hm,
        diskFunction_hardyBasis]
    have hχφ : ∀ z ∈ ball (0 : ℂ) 1, χ (φ z) = z := fun z hz ↦ by
      simpa [χ] using hbasis_comp 1 z hz
    have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hφ_nonconst : ¬ ∃ w : ℂ, ∀ z ∈ ball (0 : ℂ) 1, φ z = w := by
      rintro ⟨w, hw⟩
      have h1 := hχφ 0 h0_mem
      have h2 := hχφ (1 / 2) hhalf_mem
      rw [hw 0 h0_mem] at h1; rw [hw (1 / 2) hhalf_mem, h1] at h2; norm_num at h2
    have hV_open : IsOpen (φ '' ball (0 : ℂ) 1) :=
      (hφ_ana.is_constant_or_isOpen (convex_ball 0 1).isPreconnected).resolve_left hφ_nonconst
        (ball 0 1) Subset.rfl isOpen_ball
    have hφ0_mem_V : φ 0 ∈ φ '' ball (0 : ℂ) 1 := ⟨0, h0_mem, rfl⟩
    have hφ0_ball : φ 0 ∈ ball (0 : ℂ) 1 := hφmaps h0_mem
    have hS_pow : ∀ (m : ℕ), ∀ w ∈ ball (0 : ℂ) 1,
        (S (hardyBasis m)).diskFunction w = χ w ^ m := fun m ↦ by
      refine ((S (hardyBasis m)).analyticOnNhd_diskFunction).eqOn_of_preconnected_of_eventuallyEq
        (hχ_ana.pow m) (convex_ball 0 1).isPreconnected hφ0_ball ?_
      filter_upwards [hV_open.mem_nhds hφ0_mem_V] with w hw
      obtain ⟨z, hz, rfl⟩ := hw
      rw [hbasis_comp m z hz, hχφ z hz]
    have hχ_le_one : ∀ w ∈ ball (0 : ℂ) 1, ‖χ w‖ ≤ 1 := fun w hw ↦ by
      by_contra! hgt
      have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      have hbound : ∀ m : ℕ, ‖χ w‖ ^ m ≤ ‖S‖ / √(1 - ‖w‖ ^ 2) := fun m ↦ by
        calc ‖χ w‖ ^ m = ‖χ w ^ m‖ := (norm_pow _ _).symm
          _ = ‖(S (hardyBasis m)).diskFunction w‖ := by rw [hS_pow m w hw]
          _ ≤ ‖S (hardyBasis m)‖ / √(1 - ‖w‖ ^ 2) := (S (hardyBasis m)).norm_diskFunction_le hw_norm
          _ ≤ ‖S‖ / √(1 - ‖w‖ ^ 2) := by
              gcongr
              simpa [hardyBasis.orthonormal.1 m] using S.le_opNorm (hardyBasis m)
      obtain ⟨m, hm⟩ :=
        ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop (‖S‖ / √(1 - ‖w‖ ^ 2))).exists
      exact (hbound m).not_gt hm
    have hχmaps : MapsTo χ (ball 0 1) (ball 0 1) := fun w₀ hw₀ ↦ by
      rw [mem_ball_zero_iff]
      rcases (hχ_le_one w₀ hw₀).lt_or_eq with hlt | heq
      · exact hlt
      · exfalso
        have hmax : IsMaxOn (norm ∘ χ) (ball 0 1) w₀ := fun w hw ↦ by
          simp only [Function.comp_apply, heq]; exact hχ_le_one w hw
        have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
          (convex_ball 0 1).isPreconnected isOpen_ball hχdiff hw₀ hmax hφ0_ball
        have h0 : ‖χ (φ 0)‖ = 0 := by rw [hχφ 0 h0_mem, norm_zero]
        simp only [Function.const_apply] at hconst
        rw [hconst, heq] at h0
        norm_num at h0
    have hφχ : ∀ w ∈ ball (0 : ℂ) 1, φ (χ w) = w := by
      have hcomp_ana : AnalyticOnNhd ℂ (φ ∘ χ) (ball 0 1) := fun w hw ↦
        (hφ_ana (χ w) (hχmaps hw)).comp (hχ_ana w hw)
      refine hcomp_ana.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_id
        (convex_ball 0 1).isPreconnected hφ0_ball ?_
      filter_upwards [hV_open.mem_nhds hφ0_mem_V] with w hw
      obtain ⟨z, hz, rfl⟩ := hw
      simp [Function.comp_apply, hχφ z hz]
    exact ⟨χ, hχdiff, hχmaps, hχφ, hφχ⟩
  · rintro ⟨χ, hχdiff, hχmaps, hχφ, hφχ⟩
    have h1 : (compositionOp φ hφdiff hφmaps).comp (compositionOp χ hχdiff hχmaps) =
        ContinuousLinearMap.id ℂ HardySpace := by
      rw [← compositionOp_comp]
      exact (compositionOp_congr _ _ differentiableOn_id (mapsTo_id _) hχφ).trans compositionOp_id
    have h2 : (compositionOp χ hχdiff hχmaps).comp (compositionOp φ hφdiff hφmaps) =
        ContinuousLinearMap.id ℂ HardySpace := by
      rw [← compositionOp_comp]
      exact (compositionOp_congr _ _ differentiableOn_id (mapsTo_id _) hφχ).trans compositionOp_id
    exact ⟨⟨compositionOp φ hφdiff hφmaps, compositionOp χ hχdiff hχmaps, h1, h2⟩, rfl⟩

/-- **Invertibility rigidity of `weightedCompositionOp`**: `W_{ψ, φ} = T_ψ ∘L C_φ` is invertible in
`HardySpace →L[ℂ] HardySpace` if and only if both `T_ψ` and `C_φ` are invertible. -/
theorem isUnit_weightedCompositionOp_iff {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1)) :
    IsUnit (weightedCompositionOp ψ hψ φ hφdiff hφmaps) ↔
      IsUnit (analyticToeplitz ψ hψ) ∧ IsUnit (compositionOp φ hφdiff hφmaps) := by
  refine ⟨fun hu ↦ ?_, fun ⟨hT, hC⟩ ↦ hT.mul hC⟩
  obtain ⟨u, hu_eq⟩ := hu
  let R : HardySpace →L[ℂ] HardySpace := (u⁻¹ : (HardySpace →L[ℂ] HardySpace)ˣ)
  have hright : (analyticToeplitz ψ hψ).comp ((compositionOp φ hφdiff hφmaps).comp R) =
      ContinuousLinearMap.id ℂ HardySpace := by
    rw [← ContinuousLinearMap.comp_assoc, ← weightedCompositionOp_def, ← hu_eq]; exact u.mul_inv
  have hsurj : Function.Surjective (analyticToeplitz ψ hψ) := fun y ↦
    ⟨(compositionOp φ hφdiff hφmaps) (R y), by simpa using DFunLike.congr_fun hright y⟩
  obtain ⟨y₀, hy₀⟩ := hsurj (hardyBasis 0)
  have hψ0 : ψ 0 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun v : HardySpace ↦ v.diskFunction 0) hy₀
    rw [diskFunction_analyticToeplitz hψ y₀ (mem_ball_self one_pos), h0, zero_mul,
      diskFunction_hardyBasis, pow_zero] at hev
    exact zero_ne_one hev
  have hinj : Function.Injective (analyticToeplitz ψ hψ) :=
    analyticToeplitz_injective_of_not_eqOn_zero hψ fun h ↦ hψ0 (h (mem_ball_self one_pos))
  let e : HardySpace ≃L[ℂ] HardySpace :=
    ContinuousLinearEquiv.ofBijective (analyticToeplitz ψ hψ)
      (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have he_coe : (e : HardySpace →L[ℂ] HardySpace) = analyticToeplitz ψ hψ := by ext1 x; rfl
  let uT : (HardySpace →L[ℂ] HardySpace)ˣ :=
    ⟨analyticToeplitz ψ hψ, (e.symm : HardySpace →L[ℂ] HardySpace),
      by rw [← he_coe]; exact ContinuousLinearMap.ext e.right_inv,
      by rw [← he_coe]; exact ContinuousLinearMap.ext e.left_inv⟩
  have hC_eq : compositionOp φ hφdiff hφmaps =
      ((uT⁻¹ * u : (HardySpace →L[ℂ] HardySpace)ˣ) : HardySpace →L[ℂ] HardySpace) := by
    push_cast
    rw [hu_eq, weightedCompositionOp_def, ← ContinuousLinearMap.mul_def, ← mul_assoc,
      Units.inv_mul, one_mul]
  exact ⟨⟨uT, rfl⟩, hC_eq ▸ (uT⁻¹ * u).isUnit⟩

/-- Whenever `0 ∈ spectrum ℂ (compositionOp φ ...)`, `0` also belongs to the spectrum of every
associated weighted composition operator `W_{ψ, φ}`. -/
theorem zero_mem_spectrum_weightedCompositionOp_of_zero_mem_spectrum {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (h0 : (0 : ℂ) ∈ spectrum ℂ (compositionOp φ hφdiff hφmaps)) :
    (0 : ℂ) ∈ spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) := by
  rw [spectrum.zero_mem_iff] at h0 ⊢
  exact fun hu ↦ h0 ((isUnit_weightedCompositionOp_iff hψ hφdiff hφmaps).mp hu).2

/-- **Non-invertibility of `compositionOp` under uniformly convergent iteration**: if `φ^[n]`
converges uniformly to `a` on `ball 0 1`, then `0 ∈ spectrum ℂ (compositionOp φ ...)`. -/
theorem zero_mem_spectrum_compositionOp_of_tendstoUniformlyOn {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1)) :
    (0 : ℂ) ∈ spectrum ℂ (compositionOp φ hφdiff hφmaps) := by
  rw [spectrum.zero_mem_iff]
  intro hu
  obtain ⟨χ, _, hχmaps, _, hφχ⟩ := (isUnit_compositionOp_iff hφdiff hφmaps).mp hu
  have hiter : ∀ (n : ℕ), ∀ w ∈ ball (0 : ℂ) 1, φ^[n] (χ^[n] w) = w := fun n ↦ by
    induction n with
    | zero => intro w _; rfl
    | succ n ih =>
      intro w hw
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        hφχ (χ^[n] w) (hχmaps.iterate n hw), ih w hw]
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp huci (1 / 4) (by norm_num)).exists
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hhalf_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hd0 : dist a 0 < 1 / 4 := by
    simpa only [hiter N 0 h0_mem] using hN (χ^[N] 0) (hχmaps.iterate N h0_mem)
  have hd1 : dist a (1 / 2) < 1 / 4 := by
    simpa only [hiter N (1 / 2) hhalf_mem] using hN (χ^[N] (1 / 2)) (hχmaps.iterate N hhalf_mem)
  have hd01 : dist (0 : ℂ) (1 / 2) = 1 / 2 := by simp [dist_zero_left]
  linarith [dist_triangle (0 : ℂ) a (1 / 2), dist_comm (0 : ℂ) a]

/-- **Non-invertibility of `weightedCompositionOp` under uniformly convergent iteration**: if
`φ^[n]` converges uniformly to `a` on `ball 0 1`, then `0 ∈ spectrum ℂ W_{ψ, φ}`. -/
theorem zero_mem_spectrum_weightedCompositionOp_of_tendstoUniformlyOn {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1)) :
    (0 : ℂ) ∈ spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) :=
  zero_mem_spectrum_weightedCompositionOp_of_zero_mem_spectrum hψ hφdiff hφmaps
    (zero_mem_spectrum_compositionOp_of_tendstoUniformlyOn hφdiff hφmaps huci)

/-- **Iterated symbol invariance of `spectrum ℂ W_{ψ, φ} ∪ {0}`**: for every `n : ℕ`,
`spectrum ℂ W_{ψ, φ} ∪ {0} = spectrum ℂ W_{ψ ∘ φ^[n], φ} ∪ {0}`. -/
theorem spectrum_weightedCompositionOp_union_zero_eq_iterate {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    (n : ℕ) :
    spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) ∪ {0} =
      spectrum ℂ (weightedCompositionOp (ψ ∘ φ^[n])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n)
        φ hφdiff hφmaps) ∪ {0} := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih]
    set g := ψ ∘ φ^[n]
    have hg : Complex.IsBoundedHolomorphicOn (ball 0 1) g :=
      PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n
    rw [← quasispectrum_eq_spectrum_union_zero, ← quasispectrum_eq_spectrum_union_zero,
      weightedCompositionOp_def, ← ContinuousLinearMap.mul_def, quasispectrum.mul_comm,
      ContinuousLinearMap.mul_def, compositionOp_comp_analyticToeplitz hg hφdiff hφmaps]
    rfl

/-- Under uniformly convergent iteration `φ^[n] → a` on `ball 0 1` and continuity of `ψ` at `a`
within `insert a (ball 0 1)`, the analytic Toeplitz operators `T_{ψ ∘ φ^[n]}` converge in operator
norm to `ψ a • id`. -/
theorem tendsto_analyticToeplitz_comp_iterate {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a) :
    Tendsto (fun n ↦ analyticToeplitz (ψ ∘ φ^[n])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n))
      atTop (𝓝 (ψ a • ContinuousLinearMap.id ℂ HardySpace)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hψδ⟩ := Metric.continuousWithinAt_iff.mp hcont (ε / 2) (half_pos hε)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp huci δ hδ] with n hn
  rw [dist_eq_norm]
  have hdiff_eq : analyticToeplitz (ψ ∘ φ^[n])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n) -
      ψ a • ContinuousLinearMap.id ℂ HardySpace =
      analyticToeplitz ((ψ ∘ φ^[n]) - fun _ ↦ ψ a)
        ((PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n).sub
          (Complex.isBoundedHolomorphicOn_const (ball 0 1) (ψ a))) := by
    rw [analyticToeplitz_sub
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n)
        (Complex.isBoundedHolomorphicOn_const (ball 0 1) (ψ a)),
      analyticToeplitz_const]
  rw [hdiff_eq]
  refine (norm_analyticToeplitz_le_of_forall_norm_le _ (half_pos hε).le fun z hz ↦ ?_).trans_lt
    (half_lt_self hε)
  have hφnz_mem : φ^[n] z ∈ insert a (ball 0 1) := subset_insert a _ (hφmaps.iterate n hz)
  have hdist : dist (φ^[n] z) a < δ := by rw [dist_comm]; exact hn z hz
  exact (dist_eq_norm (ψ (φ^[n] z)) (ψ a) ▸ hψδ hφnz_mem hdist).le

private instance nontrivial_hardySpace : Nontrivial HardySpace :=
  ⟨⟨hardyBasis 0, 0, fun h ↦ by
    have hn := hardyBasis.orthonormal.1 0
    rw [h, norm_zero] at hn; exact zero_ne_one hn⟩⟩

/-- **Unconditional spectral containment under uniformly convergent iteration**: if `φ^[n] → a`
uniformly on `ball 0 1` and `ψ` is continuous at `a` within `insert a (ball 0 1)`, then
`spectrum ℂ W_{ψ, φ} ⊆ spectrum ℂ (ψ a • C_φ)` without any nonvanishing assumption on `ψ a`. -/
theorem spectrum_weightedCompositionOp_subset {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a) :
    spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) ⊆
      spectrum ℂ (ψ a • compositionOp φ hφdiff hφmaps) := by
  have hW_lim : Tendsto
      (fun n ↦ weightedCompositionOp (ψ ∘ φ^[n])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n)
        φ hφdiff hφmaps)
      atTop (𝓝 (ψ a • compositionOp φ hφdiff hφmaps)) := by
    have h1 := (tendsto_analyticToeplitz_comp_iterate hψ hφdiff hφmaps huci hcont).mul_const
      (compositionOp φ hφdiff hφmaps)
    simpa only [ContinuousLinearMap.mul_def, weightedCompositionOp_def,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.id_comp] using h1
  intro μ hμ
  rcases eq_or_ne μ 0 with rfl | hμ0
  · by_cases hψa : ψ a = 0
    · rw [hψa, zero_smul, spectrum.zero_eq]
      exact mem_singleton 0
    · rw [spectrum.zero_mem_iff]
      intro hu
      have hC0 := zero_mem_spectrum_compositionOp_of_tendstoUniformlyOn hφdiff hφmaps huci
      rw [spectrum.zero_mem_iff] at hC0
      have hC : compositionOp φ hφdiff hφmaps =
          (ψ a)⁻¹ • (ψ a • compositionOp φ hφdiff hφmaps) := by rw [inv_smul_smul₀ hψa]
      have hCu : IsUnit (compositionOp φ hφdiff hφmaps) := by
        rw [hC, Algebra.smul_def]
        exact ((Units.mk0 (ψ a)⁻¹ (inv_ne_zero hψa)).isUnit.map (algebraMap ℂ _)).mul hu
      exact hC0 hCu
  · by_contra hnot
    have hu_lim : IsUnit (algebraMap ℂ (HardySpace →L[ℂ] HardySpace) μ -
        ψ a • compositionOp φ hφdiff hφmaps) := spectrum.notMem_iff.mp hnot
    have hsub_lim : Tendsto
        (fun n ↦ algebraMap ℂ (HardySpace →L[ℂ] HardySpace) μ -
          weightedCompositionOp (ψ ∘ φ^[n])
            (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps n)
            φ hφdiff hφmaps)
        atTop
        (𝓝 (algebraMap ℂ (HardySpace →L[ℂ] HardySpace) μ -
          ψ a • compositionOp φ hφdiff hφmaps)) :=
      tendsto_const_nhds.sub hW_lim
    obtain ⟨N, hN⟩ := (hsub_lim.eventually (Units.nhds hu_lim.unit)).exists
    have hnotN : μ ∉ spectrum ℂ (weightedCompositionOp (ψ ∘ φ^[N])
        (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps N)
        φ hφdiff hφmaps) :=
      spectrum.notMem_iff.mpr hN
    have hmemU : μ ∈ spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) ∪ {0} := Or.inl hμ
    rw [spectrum_weightedCompositionOp_union_zero_eq_iterate hψ hφdiff hφmaps N] at hmemU
    exact hmemU.elim hnotN hμ0

/-- When `φ^[n] → a` uniformly on `ball 0 1` and `ψ` is continuous at `a` with `ψ a = 0`, the
weighted composition operator `W_{ψ, φ}` is quasinilpotent (`spectrum ℂ W_{ψ, φ} = {0}`). -/
theorem spectrum_weightedCompositionOp_eq_zero_of_eq_zero {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a) (hψa : ψ a = 0) :
    spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) = {0} := by
  have hsub := spectrum_weightedCompositionOp_subset hψ hφdiff hφmaps huci hcont
  rw [hψa, zero_smul, spectrum.zero_eq] at hsub
  exact Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨spectrum.nonempty _, fun x hx ↦ mem_singleton_iff.mp (hsub hx)⟩

/-- **Cowen–Ko–Thompson–Tian point-to-approximate-point spectral inclusion**: under uniformly
convergent iteration `φ^[n] → a` on `ball 0 1` and continuity of `ψ` at `a` with `ψ a ≠ 0`, every
eigenvalue of `ψ a • C_φ` belongs to the approximate point spectrum of `W_{ψ, φ}`. -/
theorem pointSpectrum_smul_compositionOp_subset_approximatePointSpectrum {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a) (hψa : ψ a ≠ 0) :
    {μ : ℂ | Module.End.HasEigenvalue (ψ a • compositionOp φ hφdiff hφmaps).toLinearMap μ} ⊆
      (weightedCompositionOp ψ hψ φ hφdiff hφmaps).approximatePointSpectrum := by
  intro μ hμ
  obtain ⟨f, hf_eig, hf_ne⟩ := hμ.exists_hasEigenvector
  have hf_eq : compositionOp φ hφdiff hφmaps f = (μ / ψ a) • f := by
    have h1 : (ψ a • compositionOp φ hφdiff hφmaps) f = μ • f :=
      Module.End.mem_eigenspace_iff.mp hf_eig
    simpa only [smul_apply, inv_smul_smul₀ hψa, smul_smul, inv_mul_eq_div] using
      congrArg ((ψ a)⁻¹ • ·) h1
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hφn0 : Tendsto (fun n ↦ φ^[n] 0) atTop (𝓝[insert a (ball 0 1)] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨huci.tendsto_at h0_mem,
      Eventually.of_forall fun n ↦ subset_insert a _ (hφmaps.iterate n h0_mem)⟩
  obtain ⟨N₀, hN₀⟩ := ((hcont.tendsto.comp hφn0).eventually_ne hψa).exists
  set w₀ : ℂ := φ^[N₀] 0
  have hw₀_mem : w₀ ∈ ball (0 : ℂ) 1 := hφmaps.iterate N₀ h0_mem
  have hψw₀ : ψ w₀ ≠ 0 := hN₀
  have hnot_zero_iter : ∀ j : ℕ, ¬ EqOn (ψ ∘ φ^[j]) 0 (ball 0 1) := by
    by_cases hconst : ∃ c : ℂ, ∀ z ∈ ball (0 : ℂ) 1, φ z = c
    · obtain ⟨c, hc⟩ := hconst
      have hiter_c : ∀ n : ℕ, φ^[n + 1] 0 = c := fun n ↦ by
        induction n with
        | zero => exact hc 0 h0_mem
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          exact hc c (hc 0 h0_mem ▸ hφmaps h0_mem)
      have hca : c = a := tendsto_nhds_unique
        (tendsto_const_nhds.congr fun n ↦ (hiter_c n).symm)
        ((huci.tendsto_at h0_mem).comp (tendsto_add_atTop_nat 1))
      subst hca
      intro j hj0
      rcases j with _ | j
      · exact hψw₀ (hj0 hw₀_mem)
      · have hja := hj0 h0_mem
        simp only [Function.comp_apply, hiter_c j, Pi.zero_apply] at hja
        exact hψa hja
    · have hφ_ana : AnalyticOnNhd ℂ φ (ball 0 1) := hφdiff.analyticOnNhd isOpen_ball
      have hopen_map :=
        (hφ_ana.is_constant_or_isOpen (convex_ball 0 1).isPreconnected).resolve_left hconst
      have hopen_iter : ∀ j : ℕ, IsOpen (φ^[j] '' ball (0 : ℂ) 1) := fun j ↦ by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Function.iterate_succ', Set.image_comp]
          exact hopen_map _ (by rintro _ ⟨z, hz, rfl⟩; exact hφmaps.iterate j hz) ih
      have hψ_ana : AnalyticOnNhd ℂ ψ (ball 0 1) := hψ.1.analyticOnNhd isOpen_ball
      intro j hj0
      have hev : ψ =ᶠ[𝓝 (φ^[j] 0)] 0 := by
        filter_upwards [(hopen_iter j).mem_nhds ⟨0, h0_mem, rfl⟩] with w hw
        obtain ⟨z, hz, rfl⟩ := hw
        exact hj0 hz
      exact hψw₀ (hψ_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 1).isPreconnected (hφmaps.iterate j h0_mem) hev hw₀_mem)
  let G : ℕ → ℂ → ℂ := fun k ↦ ∏ j ∈ Finset.range k, (ψ ∘ φ^[j])
  have hG_bh : ∀ k : ℕ, Complex.IsBoundedHolomorphicOn (ball 0 1) (G k) := fun k ↦
    (Complex.BoundedHolomorphicAlg (ball 0 1)).prod_mem fun j _ ↦
      PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps j
  have hTG_inj : ∀ k : ℕ, Function.Injective (analyticToeplitz (G k) (hG_bh k)) := fun k ↦ by
    induction k with
    | zero =>
      have heq : analyticToeplitz (G 0) (hG_bh 0) = ContinuousLinearMap.id ℂ HardySpace :=
        (analyticToeplitz_congr _ (Complex.isBoundedHolomorphicOn_one _) fun _ _ ↦ by
          simp [G]).trans analyticToeplitz_one
      rw [heq]; exact Function.injective_id
    | succ k ih =>
      have hGk1 : analyticToeplitz (G (k + 1)) (hG_bh (k + 1)) =
          (analyticToeplitz (G k) (hG_bh k)).comp
            (analyticToeplitz (ψ ∘ φ^[k])
              (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps k)) := by
        rw [← analyticToeplitz_mul]
        exact analyticToeplitz_congr _ _ fun z _ ↦ by simp [G, Finset.prod_range_succ]
      rw [hGk1, ContinuousLinearMap.coe_comp]
      exact ih.comp (analyticToeplitz_injective_of_not_eqOn_zero _ (hnot_zero_iter k))
  let wseq : ℕ → HardySpace := fun k ↦ analyticToeplitz (G k) (hG_bh k) f
  have hwseq_ne : ∀ k : ℕ, wseq k ≠ 0 := fun k hk ↦
    hf_ne (hTG_inj k (hk.trans (map_zero _).symm))
  have hwseq_act : ∀ k : ℕ,
      weightedCompositionOp ψ hψ φ hφdiff hφmaps (wseq k) =
        (μ / ψ a) • analyticToeplitz (ψ ∘ φ^[k])
          (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps k) (wseq k) := by
    intro k
    refine ext_diskFunction fun z hz ↦ ?_
    have htele : ψ z * G k (φ z) = G k z * ψ (φ^[k] z) := by
      simp only [G, Finset.prod_apply, Function.comp_apply]
      have h1 : (∏ j ∈ Finset.range k, ψ (φ^[j] (φ z))) * ψ z =
          ∏ j ∈ Finset.range (k + 1), ψ (φ^[j] z) := by
        simpa only [Function.iterate_succ_apply, Function.iterate_zero_apply] using
          (Finset.prod_range_succ' (fun j ↦ ψ (φ^[j] z)) k).symm
      rw [mul_comm (ψ z), h1, Finset.prod_range_succ]
    have hfφ : f.diskFunction (φ z) = (μ / ψ a) * f.diskFunction z := by
      rw [← diskFunction_compositionOp hφdiff hφmaps f hz, hf_eq, diskFunction_smul]
    rw [diskFunction_weightedCompositionOp hψ hφdiff hφmaps _ hz,
      diskFunction_analyticToeplitz (hG_bh k) f (hφmaps hz),
      diskFunction_smul, diskFunction_analyticToeplitz _ _ hz,
      diskFunction_analyticToeplitz (hG_bh k) f hz, hfφ]
    calc ψ z * (G k (φ z) * ((μ / ψ a) * f.diskFunction z))
        = (ψ z * G k (φ z)) * ((μ / ψ a) * f.diskFunction z) := by ring
      _ = (G k z * ψ (φ^[k] z)) * ((μ / ψ a) * f.diskFunction z) := by rw [htele]
      _ = μ / ψ a * (ψ (φ^[k] z) * (G k z * f.diskFunction z)) := by ring
  let useq : ℕ → HardySpace := fun k ↦ ((‖wseq k‖⁻¹ : ℝ) : ℂ) • wseq k
  have huseq_norm : ∀ k : ℕ, ‖useq k‖ = 1 := fun k ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hwseq_ne k))]
  rw [ContinuousLinearMap.mem_approximatePointSpectrum_iff]
  refine ⟨useq, huseq_norm, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hres_le : ∀ k : ℕ,
      ‖weightedCompositionOp ψ hψ φ hφdiff hφmaps (useq k) - μ • useq k‖ ≤
        ‖μ / ψ a‖ * ‖analyticToeplitz (ψ ∘ φ^[k])
            (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps k) -
          ψ a • ContinuousLinearMap.id ℂ HardySpace‖ := fun k ↦ by
    have hact_u : weightedCompositionOp ψ hψ φ hφdiff hφmaps (useq k) =
        (μ / ψ a) • analyticToeplitz (ψ ∘ φ^[k])
          (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps k) (useq k) := by
      simp only [useq]
      rw [map_smul, hwseq_act k, map_smul, smul_comm]
    have hμ_u : μ • useq k =
        (μ / ψ a) • ((ψ a • ContinuousLinearMap.id ℂ HardySpace) (useq k)) := by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul, div_mul_cancel₀ μ hψa]
    rw [hact_u, hμ_u, ← smul_sub, ← sub_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((ContinuousLinearMap.le_opNorm _ (useq k)).trans_eq (by rw [huseq_norm k, mul_one]))
      (norm_nonneg _)
  have hT_zero : Tendsto
      (fun k ↦ ‖μ / ψ a‖ * ‖analyticToeplitz (ψ ∘ φ^[k])
          (PaperLib.Complex.IsBoundedHolomorphicOn.comp_iterate hψ hφdiff hφmaps k) -
        ψ a • ContinuousLinearMap.id ℂ HardySpace‖) atTop (𝓝 0) := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_analyticToeplitz_comp_iterate hψ hφdiff hφmaps huci hcont)
    simpa only [mul_zero] using h1.const_mul ‖μ / ψ a‖
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hres_le hT_zero

/-- **Cowen–Ko–Thompson–Tian spectral containment chain** (Cowen, Ko, Thompson, and Tian,
*Acta Sci. Math. (Szeged)* **82** (2016), 221–234, Corollary 10): if `φ^[n] → a` uniformly on
`ball 0 1` and `ψ ∈ H^∞(ball 0 1)` is continuous at `a` within `insert a (ball 0 1)` with
`ψ a ≠ 0`, then
`closure σ_p(ψ a • C_φ) ⊆ closure σ_{ap}(W_{ψ, φ}) ⊆ σ(W_{ψ, φ}) ⊆ σ(ψ a • C_φ)`. -/
theorem cowenKoThompsonTian_uci_spectra {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a) (hψa : ψ a ≠ 0) :
    closure {μ : ℂ | Module.End.HasEigenvalue (ψ a • compositionOp φ hφdiff hφmaps).toLinearMap μ}
        ⊆ closure (weightedCompositionOp ψ hψ φ hφdiff hφmaps).approximatePointSpectrum ∧
      closure (weightedCompositionOp ψ hψ φ hφdiff hφmaps).approximatePointSpectrum
        ⊆ spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) ∧
      spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps)
        ⊆ spectrum ℂ (ψ a • compositionOp φ hφdiff hφmaps) :=
  ⟨closure_mono (pointSpectrum_smul_compositionOp_subset_approximatePointSpectrum hψ hφdiff
      hφmaps huci hcont hψa),
    closure_minimal (ContinuousLinearMap.approximatePointSpectrum_subset_spectrum _)
      (spectrum.isClosed ℂ _),
    spectrum_weightedCompositionOp_subset hψ hφdiff hφmaps huci hcont⟩

/-- **Spectral equality under dense point spectrum**: if `φ^[n] → a` uniformly on `ball 0 1`,
`ψ ∈ H^∞(ball 0 1)` is continuous at `a` within `insert a (ball 0 1)`, and
`closure σ_p(C_φ) = σ(C_φ)`, then `σ(W_{ψ, φ}) = σ(ψ a • C_φ)`. -/
theorem spectrum_weightedCompositionOp_eq_of_closure_pointSpectrum_eq {ψ : ℂ → ℂ}
    (hψ : Complex.IsBoundedHolomorphicOn (ball 0 1) ψ) {φ : ℂ → ℂ}
    (hφdiff : DifferentiableOn ℂ φ (ball 0 1)) (hφmaps : MapsTo φ (ball 0 1) (ball 0 1))
    {a : ℂ} (huci : TendstoUniformlyOn (fun n z ↦ φ^[n] z) (fun _ ↦ a) atTop (ball 0 1))
    (hcont : ContinuousWithinAt ψ (insert a (ball 0 1)) a)
    (hdense :
      closure {μ : ℂ | Module.End.HasEigenvalue (compositionOp φ hφdiff hφmaps).toLinearMap μ} =
        spectrum ℂ (compositionOp φ hφdiff hφmaps)) :
    spectrum ℂ (weightedCompositionOp ψ hψ φ hφdiff hφmaps) =
      spectrum ℂ (ψ a • compositionOp φ hφdiff hφmaps) := by
  by_cases hψa : ψ a = 0
  · rw [spectrum_weightedCompositionOp_eq_zero_of_eq_zero hψ hφdiff hφmaps huci hcont hψa,
      hψa, zero_smul, spectrum.zero_eq]
  · obtain ⟨h1, h2, h3⟩ := cowenKoThompsonTian_uci_spectra hψ hφdiff hφmaps huci hcont hψa
    refine Subset.antisymm h3 ?_
    let u : ℂˣ := Units.mk0 (ψ a) hψa
    let e_mul : ℂ ≃ₜ ℂ := Homeomorph.smul u
    have heig_scale :
        {μ : ℂ | Module.End.HasEigenvalue (ψ a • compositionOp φ hφdiff hφmaps).toLinearMap μ} =
          e_mul ''
            {ν : ℂ | Module.End.HasEigenvalue (compositionOp φ hφdiff hφmaps).toLinearMap ν} := by
      ext μ
      simp only [Set.mem_ofPred_eq, e_mul, Homeomorph.smul_apply, Units.smul_def, u,
        Units.val_mk0, smul_eq_mul, mem_image]
      constructor
      · intro hμ
        obtain ⟨x, hx, hx0⟩ := hμ.exists_hasEigenvector
        refine ⟨(ψ a)⁻¹ * μ, Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hx0⟩,
          mul_inv_cancel_left₀ hψa μ⟩
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        simpa only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply,
          inv_smul_smul₀ hψa, smul_smul] using congrArg ((ψ a)⁻¹ • ·) hx
      · rintro ⟨ν, hν, rfl⟩
        obtain ⟨x, hx, hx0⟩ := hν.exists_hasEigenvector
        refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, hx0⟩
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        simp only [ContinuousLinearMap.toLinearMap_smul, LinearMap.smul_apply, hx, smul_smul]
    have hcl_eq :
        closure {μ : ℂ | Module.End.HasEigenvalue
          (ψ a • compositionOp φ hφdiff hφmaps).toLinearMap μ} =
        spectrum ℂ (ψ a • compositionOp φ hφdiff hφmaps) := by
      rw [heig_scale, ← e_mul.image_closure, hdense]
      change e_mul '' spectrum ℂ (compositionOp φ hφdiff hφmaps) =
        spectrum ℂ ((u : ℂˣ) • compositionOp φ hφdiff hφmaps)
      rw [spectrum.unit_smul_eq_smul]
      ext μ
      simp [e_mul, Set.mem_smul_set]
    exact hcl_eq ▸ h1.trans h2

end UCISpectra

end PaperLib.HardySpace
