/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.Bergman
public import PaperLib.Analysis.Complex.WeightedHardy.Basic

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Fourier.Hardy.DiskFunction

/-!
# Parseval Bridges Between $H^2(\mathbb{D})$, $A^2(\mathbb{D})$, and $H^2(\beta)$

Establishes the canonical `IsDiscWeight` instance for the Bergman weight $w^{\mathrm{B}}_n =
(n + 1)^{-1}$, proves Parseval's coefficient identities directly for `Complex.DiskHardySpace 2`
($H^2(\mathbb{D})$) and `Complex.DiskBergmanSpace 2` ($A^2(\mathbb{D})$), and constructs the
canonical function-value- and inner-product-preserving linear isometric equivalences onto
`Complex.WeightedHardySpace`.

## Main declarations

* `Complex.WeightedHardySpace.instIsDiscWeightBergman`:
  canonical `IsDiscWeight` instance for the Bergman weight `n ↦ ((n : ℝ) + 1)⁻¹`.
* `Complex.WeightedHardySpace.parseval_diskHardySpace_two`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv_def`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv_apply`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv_apply_fun`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv_symm_apply_fun`,
  `Complex.WeightedHardySpace.coeff_diskHardyTwoEquiv`,
  `Complex.WeightedHardySpace.diskHardyTwoEquiv_monomial`:
  $H^2(\mathbb{D})$ Parseval identity and linear isometric equivalence
  $H^2(\mathbb{D}) \simeq_{\ell^2} H^2(1)$.
* `Complex.WeightedHardySpace.parseval_diskBergmanSpace_two`,
  `Complex.WeightedHardySpace.diskBergmanTwoEquiv`,
  `Complex.WeightedHardySpace.diskBergmanTwoEquiv_def`,
  `Complex.WeightedHardySpace.diskBergmanTwoEquiv_apply_fun`,
  `Complex.WeightedHardySpace.diskBergmanTwoEquiv_symm_apply_fun`,
  `Complex.WeightedHardySpace.coeff_diskBergmanTwoEquiv`,
  `Complex.WeightedHardySpace.diskBergmanTwoEquiv_monomial`,
  `Complex.WeightedHardySpace.integral_star_mul_eq_inner_diskBergmanTwoEquiv`:
  $A^2(\mathbb{D})$ Parseval identity, linear isometric equivalence
  $A^2(\mathbb{D}) \simeq_{\ell^2} H^2((n + 1)^{-1})$, and area-integral inner-product bridge.

## References

* Molla Basir Ahamed, Taimur Rahman, *Complex symmetric weighted composition operators on the
  space $\mathcal{H}^2_2(\mathbb{D})$*, arXiv:2311.15192 (2023) (source licensed under CC BY
  4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate InnerProductSpace

namespace Complex

namespace WeightedHardySpace

/-! ### Canonical `IsDiscWeight` Instance for the Bergman Weight -/

section WeightInstances

/-- Canonical `IsDiscWeight` instance for the Bergman weight `n ↦ ((n : ℝ) + 1)⁻¹`. -/
instance instIsDiscWeightBergman : IsDiscWeight (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) := by
  simpa only [one_div] using isDiscWeight_bergman

end WeightInstances

/-! ### Hardy $H^2(\mathbb{D})$ Parseval Bridge -/

section HardyBridge

private lemma circleChar_eq_toCircle (t : AddCircle (1 : ℝ)) :
    PolydiscHardyCore.circleChar t = (AddCircle.toCircle t : ℂ) := by
  let h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [PolydiscHardyCore.circleChar_def, AddCircle.fourier_apply, one_zsmul]

private lemma mul_circleChar_mem_ball {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * PolydiscHardyCore.circleChar θ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    PolydiscHardyCore.norm_circleChar, mul_one]
  exact hr1

private lemma continuous_radialSlice {g : ℂ → ℂ} (hg : ContinuousOn g (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun θ : AddCircle (1 : ℝ) ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar θ)) :=
  hg.comp_continuous (continuous_const.mul PolydiscHardyCore.continuous_circleChar)
    (mul_circleChar_mem_ball hr0 hr1)

private lemma exists_tauCetiHardySpace_eq (f : DiskHardySpace 2) :
    ∃ x : TauCeti.HardySpace, (∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = f z) ∧
      (∀ n : ℕ, AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n =
        DiskHardySpace.taylorCoeffCLM 2 n f) ∧ ‖x‖ = ‖f‖ := by
  let h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let c : ℕ → ℂ := fun n ↦ DiskHardySpace.taylorCoeffCLM 2 n f
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 ≤ ‖f‖ ^ 2 := fun N ↦ by
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)).tendsto 1).mono_left
          nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    let g_r : C(AddCircle (1 : ℝ), ℂ) :=
      ⟨fun t ↦ f ((r : ℂ) * PolydiscHardyCore.circleChar t),
        continuous_radialSlice f.continuousOn hr0.le hr1⟩
    let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_r
    have hsum_abs := DiskHardySpace.summable_norm_taylorCoeff_mul_pow f hr0.le hr1
    have hsumm : Summable (fun n : ℕ ↦ (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ)) :=
      Summable.of_norm_bounded hsum_abs fun n ↦ by
        rw [norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow, Complex.norm_of_nonneg
            hr0.le]
    have hg_series : g_r = ∑' n : ℕ, (c n * (r : ℂ) ^ n) • AddCircle.fourier (T := 1) (n : ℤ) := by
      ext t
      rw [tsum_apply hsumm t]
      refine ((DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f
        (mul_circleChar_mem_ball hr0.le hr1 t)).tsum_eq.symm).trans ?_
      congr 1; funext n
      simp only [_root_.smul_apply, smul_eq_mul, mul_pow,
        PolydiscHardyCore.circleChar_pow]
      ring
    have htoLp : gL2 = ∑' k : ℕ, (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ) := by
      dsimp [gL2]
      rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm]
      congr 1; funext k; simp [AddCircle.coe_fourierBasis]
    have hsumm_L2 :
        Summable (fun k : ℕ ↦ (c k * (r : ℂ) ^ k) • AddCircle.fourierBasis (T := 1) (k : ℤ)) :=
      Summable.of_norm_bounded hsum_abs fun k ↦ by
        rw [norm_smul, (AddCircle.fourierBasis (T :=
            1)).orthonormal.1 (k : ℤ), mul_one, norm_mul, norm_pow,
          Complex.norm_of_nonneg hr0.le]
    have hcoeff : ∀ n : ℕ, AddCircle.fourierCoeff gL2 (n : ℤ) = c n * (r : ℂ) ^ n := fun n ↦ by
      rw [← AddCircle.fourierBasis_repr, HilbertBasis.repr_apply_apply, htoLp, ←
          innerSL_apply_apply ℂ,
        ContinuousLinearMap.map_tsum _ hsumm_L2, tsum_eq_single n fun m hm ↦ by
          rw [innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
            (orthonormal_iff_ite.mp
              (AddCircle.fourierBasis (T := 1)).orthonormal (n : ℤ) (m : ℤ)).trans
              (ite_eq_right (by omega)), mul_zero],
        innerSL_apply_apply, inner_smul_right (𝕜 := ℂ),
        inner_self_eq_one_of_norm_eq_one
          ((AddCircle.fourierBasis (T := 1)).orthonormal.1 (n : ℤ)), mul_one]
    have hnorm_gL2 : ‖gL2‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc
        ∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle
            = ∫ t : AddCircle (1 : ℝ), ‖g_r t‖ ^ 2 ∂AddCircle.haarAddCircle :=
              integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
                AddCircle.haarAddCircle g_r).mono fun t ht ↦ by dsimp only [gL2]; rw [ht])
        _ ≤ ‖f‖ ^ 2 := by
            simpa only [DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def,
              g_r, ContinuousMap.coe_mk, Real.rpow_two] using
              DiskHardySpace.radialMean_le_norm_rpow f ⟨hr0.le, hr1⟩
    have hsumZ : Summable (fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2) := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, AddCircle.fourierBasis_repr] using
        (lp.memℓp ((AddCircle.fourierBasis (T := 1)).repr gL2)).summable (by norm_num)
    calc
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n)
          = ∑ k ∈ (Finset.range N).image Int.ofNat, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 := by
            rw [Finset.sum_image (f := fun k : ℤ ↦ ‖AddCircle.fourierCoeff gL2 k‖ ^ 2)
              fun _ _ _ _ h ↦ Int.ofNat.inj h]
            exact Finset.sum_congr rfl fun n _ ↦ by
              rw [Int.ofNat_eq_natCast, hcoeff n, norm_mul, norm_pow,
                Complex.norm_of_nonneg hr0.le, mul_pow, ← pow_mul, mul_comm n 2]
      _ ≤ ∑' k : ℤ, ‖AddCircle.fourierCoeff gL2 k‖ ^ 2 :=
          hsumZ.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
      _ = ‖gL2‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) ((AddCircle.fourierBasis (T :=
              1)).repr gL2)
          simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
            AddCircle.fourierBasis_repr] at h
          exact h.symm
      _ ≤ ‖f‖ ^ 2 := hnorm_gL2
  have hc_lp : Memℓp c 2 := memℓp_gen (by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hfin_le)
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm ⟨c, hc_lp⟩
  have hx_coeff : ∀ n : ℕ,
      AddCircle.fourierCoeff (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) n = c n := fun n ↦ by
    rw [← TauCeti.hardyBasis_repr]
    exact congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y n)
      (TauCeti.hardyBasis.repr.apply_symm_apply ⟨c, hc_lp⟩)
  have hx_disk : ∀ z ∈ ball (0 : ℂ) 1, x.diskFunction z = f z := fun z hz ↦ by
    rw [TauCeti.HardySpace.diskFunction_def]
    simp_rw [hx_coeff]
    exact (DiskHardySpace.hasSum_taylorCoeffCLM_mul_pow f hz).tsum_eq
  refine ⟨x, hx_disk, hx_coeff, ?_⟩
  have hcongr : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
      Real.circleAverage (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r =
        DiskHardySpace.radialMean 2 f r := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have h1' := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ ‖x.diskFunction w‖ ^ 2) 0 r
    simp only [add_zero] at h1'
    rw [← h1', DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def]
    congr 1; funext t
    rw [circleChar_eq_toCircle,
      hx_disk _ (circleChar_eq_toCircle t ▸ mul_circleChar_mem_ball hr0.le hr1 t), Real.rpow_two]
  have hsq : ‖x‖ ^ 2 = ‖f‖ ^ 2 := tendsto_nhds_unique
    (x.tendsto_circleAverage_norm_sq_diskFunction.congr' hcongr)
    (by simpa only [Real.rpow_two] using DiskHardySpace.tendsto_radialMean f)
  nlinarith [norm_nonneg x, norm_nonneg f]

/-- **Parseval's identity in $H^2(\mathbb{D})$**: the squared norms of the Taylor coefficients of
`f : DiskHardySpace 2` sum to `‖f‖ ^ 2`. -/
theorem parseval_diskHardySpace_two (f : DiskHardySpace 2) :
    HasSum (fun n : ℕ ↦ ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2) (‖f‖ ^ 2) := by
  obtain ⟨x, _, hx_coeff, hx_norm⟩ := exists_tauCetiHardySpace_eq f
  have hsum : Summable (fun n : ℕ ↦ ‖DiskHardySpace.taylorCoeffCLM 2 n f‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, TauCeti.hardyBasis_repr, hx_coeff] using
      (lp.memℓp (TauCeti.hardyBasis.repr x)).summable (by norm_num)
  have htsum := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (TauCeti.hardyBasis.repr x)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    TauCeti.hardyBasis_repr, hx_coeff, hx_norm] at htsum
  rw [htsum]
  exact hsum.hasSum

private lemma satisfiesHardyBound_of_weighted
    (g : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) :
    DiskHardySpace.SatisfiesHardyBound 2 g := by
  let h1 : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨‖g‖ ^ 2, fun r hr ↦ ?_⟩
  let g_r : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t ↦ g ((r : ℂ) * PolydiscHardyCore.circleChar t),
      continuous_radialSlice g.continuousOn hr.1 hr.2⟩
  let gL2 : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g_r
  have hsum_abs : Summable (fun n : ℕ ↦ ‖g.coeff n‖ * r ^ n) := by
    refine ((summable_geometric_of_lt_one hr.1 hr.2).mul_left ‖g‖).of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1 n)) fun n ↦ ?_
    have hcoeff_le : ‖g.coeff n‖ ≤ ‖g‖ := by
      simpa using g.norm_coeff_le n
    exact mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hr.1 n)
  let c : ℕ → ℂ := fun n ↦ g.coeff n * (r : ℂ) ^ n
  have hc_mem : Memℓp c 2 := memℓp_gen (by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine (by simpa using g.summable_norm_sq_mul :
        Summable fun n : ℕ ↦ ‖g.coeff n‖ ^ 2).of_nonneg_of_le
      (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    simp only [c, norm_mul, norm_pow, Complex.norm_of_nonneg hr.1, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (pow_nonneg hr.1 _) (pow_le_one₀ hr.1 hr.2.le)))
  let cLp : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨c, hc_mem⟩
  let x : TauCeti.HardySpace := TauCeti.hardyBasis.repr.symm cLp
  have hx_rep : ∀ n : ℕ, TauCeti.hardyBasis.repr x n = c n := fun n ↦
    congrArg (fun y : lp (fun _ : ℕ ↦ ℂ) 2 ↦ y n) (TauCeti.hardyBasis.repr.apply_symm_apply cLp)
  have hx_hasSum : HasSum (fun n : ℕ ↦ c n • TauCeti.hardyBasis n) x := by
    simpa only [hx_rep] using TauCeti.hardyBasis.hasSum_repr x
  have hxL2_hasSum :
      HasSum (fun n : ℕ ↦ c n • AddCircle.fourierBasis (T := 1) (n : ℤ))
        (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    have hmap := hx_hasSum.map TauCeti.hardySubmodule.subtypeL
      TauCeti.hardySubmodule.subtypeL.continuous
    simpa only [Function.comp_def, TauCeti.hardySubmodule.subtypeL_apply, SetLike.val_smul,
      TauCeti.coe_hardyBasis] using hmap
  have hsumm_C : Summable (fun n : ℕ ↦ c n • AddCircle.fourier (T := 1) (n : ℤ)) :=
    Summable.of_norm_bounded hsum_abs fun n ↦ by
      simp only [c, norm_smul, AddCircle.fourier_norm, mul_one, norm_mul, norm_pow,
        Complex.norm_of_nonneg hr.1]
      exact le_rfl
  have hg_series : g_r = ∑' n : ℕ, c n • AddCircle.fourier (T := 1) (n : ℤ) := by
    ext t
    rw [tsum_apply hsumm_C t]
    refine ((g.hasSum_coeff_mul_pow
      (mul_circleChar_mem_ball hr.1 hr.2 t)).tsum_eq.symm).trans ?_
    congr 1; funext n
    simp only [c, _root_.smul_apply, smul_eq_mul, mul_pow,
      PolydiscHardyCore.circleChar_pow]
    ring
  have hgL2_eq : gL2 = (x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) := by
    have htoLp : gL2 = ∑' n : ℕ, c n • AddCircle.fourierBasis (T := 1) (n : ℤ) := by
      dsimp [gL2]
      rw [hg_series, ContinuousLinearMap.map_tsum _ hsumm_C]
      congr 1; funext n; simp [AddCircle.coe_fourierBasis]
    rw [htoLp, hxL2_hasSum.tsum_eq]
  calc
    DiskHardySpace.radialMean 2 g r
        = ∫ t : AddCircle (1 : ℝ), ‖g_r t‖ ^ 2 ∂AddCircle.haarAddCircle := by
          simp only [DiskHardySpace.radialMean_def, PolydiscHardyCore.unitCircleMeasure_def, g_r,
            ContinuousMap.coe_mk, Real.rpow_two]
      _ = ∫ t : AddCircle (1 : ℝ), ‖gL2 t‖ ^ 2 ∂AddCircle.haarAddCircle :=
          integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
            AddCircle.haarAddCircle g_r).symm.mono fun t ht ↦ by dsimp only [gL2]; rw [ht])
      _ = ‖gL2‖ ^ 2 := Lp.integral_norm_sq_eq_norm_sq gL2
      _ = ‖(x : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))‖ ^ 2 := by rw [hgL2_eq]
      _ = ‖x‖ ^ 2 := by rw [Submodule.norm_coe]
      _ = ‖cLp‖ ^ 2 := by rw [LinearIsometryEquiv.norm_map]
      _ = ∑' n : ℕ, ‖c n‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) cLp
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, cLp, lp.coe_mk] using h
      _ ≤ ∑' n : ℕ, ‖g.coeff n‖ ^ 2 * (1 : ℝ) := by
          refine Summable.tsum_le_tsum (fun n ↦ ?_) ?_ g.summable_norm_sq_mul
          · simp only [c, norm_mul, norm_pow, Complex.norm_of_nonneg hr.1, mul_pow, mul_one]
            exact mul_le_of_le_one_right (sq_nonneg _)
              (pow_le_one₀ (pow_nonneg hr.1 _) (pow_le_one₀ hr.1 hr.2.le))
          · simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
              hc_mem.summable (by norm_num)
      _ = ‖g‖ ^ 2 := g.norm_sq_eq_tsum.symm

theorem diskHardyTwo_norm_map (f : DiskHardySpace 2) :
    ‖ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) f f.differentiableOn
        ((parseval_diskHardySpace_two f).summable.congr fun n ↦ by
          rw [mul_one, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, div_eq_inv_mul])‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_tsum]
  conv_rhs => rw [← (parseval_diskHardySpace_two f).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_ofHolomorphicOn, mul_one, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv,
    div_eq_inv_mul]

/-- Canonical complex-linear isometric equivalence between `DiskHardySpace 2` ($H^2(\mathbb{D})$)
and `WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))`, preserving function values on `ℂ`. -/
def diskHardyTwoEquiv :
    DiskHardySpace 2 ≃ₗᵢ[ℂ] WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ)) where
  toFun f :=
    ofHolomorphicOn f f.differentiableOn
      ((parseval_diskHardySpace_two f).summable.congr fun n ↦ by
        rw [mul_one, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, div_eq_inv_mul])
  invFun g :=
    DiskHardySpace.mkOfDifferentiableOn g g.differentiableOn
      (by exact satisfiesHardyBound_of_weighted g)
  left_inv f := DiskHardySpace.ext fun z hz ↦ by
    rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz]
  right_inv g := ext fun z hz ↦ by
    rw [ofHolomorphicOn_apply_of_mem _ _ _ hz,
      DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz]
  map_add' f₁ f₂ := ext fun z hz ↦ by
    rw [add_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      DiskHardySpace.add_apply]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, smul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, DiskHardySpace.smul_apply]
  norm_map' f := diskHardyTwo_norm_map f

/-- `diskHardyTwoEquiv` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem diskHardyTwoEquiv_apply_fun (f : DiskHardySpace 2) (z : ℂ) :
    diskHardyTwoEquiv f z = f z := by
  change (ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) (f : ℂ → ℂ) f.differentiableOn _) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact ofHolomorphicOn_apply_of_mem _ _ _ hz
  · rw [ofHolomorphicOn_apply_of_notMem _ _ _ hz, f.eq_zero_of_notMem hz]

/-- Definitional function-level characterization of `diskHardyTwoEquiv`. -/
theorem diskHardyTwoEquiv_def (f : DiskHardySpace 2) :
    (diskHardyTwoEquiv f : ℂ → ℂ) = f :=
  funext fun z ↦ diskHardyTwoEquiv_apply_fun f z

/-- `diskHardyTwoEquiv` preserves the underlying function `ℂ → ℂ`. -/
@[simp, grind =]
theorem diskHardyTwoEquiv_apply (f : DiskHardySpace 2) :
    (diskHardyTwoEquiv f : ℂ → ℂ) = f :=
  diskHardyTwoEquiv_def f

/-- `diskHardyTwoEquiv.symm` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem diskHardyTwoEquiv_symm_apply_fun
    (f : WeightedHardySpace (fun _ : ℕ ↦ (1 : ℝ))) (z : ℂ) :
    diskHardyTwoEquiv.symm f z = f z := by
  change (DiskHardySpace.mkOfDifferentiableOn (f : ℂ → ℂ) f.differentiableOn
    (satisfiesHardyBound_of_weighted f)) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact DiskHardySpace.mkOfDifferentiableOn_apply_of_mem _ _ hz
  · rw [DiskHardySpace.mkOfDifferentiableOn_apply_of_notMem _ _ hz, f.eq_zero_of_notMem hz]

/-- `diskHardyTwoEquiv` preserves Taylor coefficients at `0`. -/
@[simp, grind =]
theorem coeff_diskHardyTwoEquiv (f : DiskHardySpace 2) (n : ℕ) :
    (diskHardyTwoEquiv f).coeff n = DiskHardySpace.taylorCoeffCLM 2 n f := by
  change (ofHolomorphicOn (β := fun _ : ℕ ↦ (1 : ℝ)) (f : ℂ → ℂ) f.differentiableOn _).coeff n =
    DiskHardySpace.taylorCoeffCLM 2 n f
  rw [coeff_ofHolomorphicOn, DiskHardySpace.taylorCoeffCLM_eq_iteratedDeriv, div_eq_inv_mul]

/-- `diskHardyTwoEquiv` sends `DiskHardySpace.monomial 2 n` to
`WeightedHardySpace.monomial (fun _ : ℕ ↦ (1 : ℝ)) n`. -/
@[simp]
theorem diskHardyTwoEquiv_monomial (n : ℕ) :
    diskHardyTwoEquiv (DiskHardySpace.monomial 2 n) = monomial (fun _ : ℕ ↦ (1 : ℝ)) n := by
  ext z hz
  rw [diskHardyTwoEquiv_apply_fun, DiskHardySpace.monomial_apply_of_mem n hz,
    monomial_apply_of_mem _ n hz]

end HardyBridge

/-! ### Bergman $A^2(\mathbb{D})$ Parseval Bridge -/

section BergmanBridge

private lemma summable_norm_taylorCoeff_mul_pow_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n := by
  set ρ : ℝ := (r + 1) / 2
  have hρ0 : 0 < ρ := by dsimp [ρ]; linarith
  have hρ1 : ρ < 1 := by dsimp [ρ]; linarith
  have hrρ : r / ρ < 1 := (div_lt_one hρ0).mpr (by dsimp [ρ]; linarith)
  have hdiff : DiffContOnCl ℂ F (ball (0 : ℂ) ρ) :=
    ⟨hF.mono (ball_subset_ball hρ1.le),
      hF.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρ1))⟩
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_bound_of_continuousOn
    (hF.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hρ1)))
  refine ((summable_geometric_of_lt_one (div_nonneg hr0 hρ0.le) hrρ).mul_left
    (max M 0)).of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 n)) fun n ↦ ?_
  have hbound := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ0 hdiff
    (C := max M 0) fun w hw ↦ (hM w hw).trans (le_max_left _ _)
  have hfac : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  calc
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ * r ^ n
        = (‖iteratedDeriv n F 0‖ * (n.factorial : ℝ)⁻¹) * r ^ n := by
          rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
    _ ≤ ((n.factorial * max M 0 / ρ ^ n) * (n.factorial : ℝ)⁻¹) * r ^ n :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbound (inv_nonneg.mpr hfac.le)) (pow_nonneg hr0 n)
    _ = max M 0 * (r / ρ) ^ n := by
          simp only [ρ, div_pow]
          field_simp [hfac.ne', (by linarith : r + 1 ≠ 0)]

private lemma setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦
      ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2))
      (∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂diskAreaMeasure) := by
  let c : ℕ → ℂ := fun n ↦ iteratedDeriv n F 0 / (n.factorial : ℂ)
  have hsum : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) :=
    summable_norm_taylorCoeff_mul_pow_of_differentiableOn hF hr0 hr1
  let B : ℝ := ∑' n : ℕ, ‖c n‖ * r ^ n
  let S : ℕ → ℂ → ℂ := fun N z ↦ ∑ n ∈ Finset.range N, c n * z ^ n
  have hS_bound : ∀ N : ℕ, ∀ z ∈ ball (0 : ℂ) r, ‖S N z‖ ≤ B := fun N z hz ↦ by
    have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
    calc
      ‖S N z‖ ≤ ∑ n ∈ Finset.range N, ‖c n * z ^ n‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.range N, ‖c n‖ * r ^ n := Finset.sum_le_sum fun n _ ↦ by
            rw [norm_mul, norm_pow]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzr n)
              (norm_nonneg _)
      _ ≤ B := hsum.sum_le_tsum _ fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)
  let μr : Measure ℂ := diskAreaMeasure.restrict (ball (0 : ℂ) r)
  have hdct : Tendsto (fun N : ℕ ↦ ∫ z, star (S N z) * S N z ∂μr) atTop
      (𝓝 (∫ z, star (F z) * F z ∂μr)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B ^ 2)
      (fun N ↦ (Continuous.aestronglyMeasurable (by fun_prop : Continuous fun z : ℂ ↦
        star (S N z) * S N z))) (integrable_const (B ^ 2)) (fun N ↦ ?_) ?_
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [norm_mul, norm_star, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hS_bound N z hz) 2
    · refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      have hz1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
      have hhas : HasSum (fun n : ℕ ↦ c n * z ^ n) (F z) :=
        (Complex.hasSum_taylorSeries_on_ball hF hz1).congr_fun fun n ↦ by
          simp only [c, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring
      exact hhas.tendsto_sum_nat.star.mul hhas.tendsto_sum_nat
  have hsum_eval : ∀ N : ℕ, ∫ z, star (S N z) * S N z ∂μr =
      ∑ n ∈ Finset.range N,
        ((‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) : ℝ) : ℂ) := fun N ↦ by
    have hint_mon : ∀ m n : ℕ,
        Integrable (fun z : ℂ ↦ (star (c m) * c n) * (star (z ^ m) * z ^ n)) μr := fun m n ↦ by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop))
        (‖star (c m) * c n‖ * r ^ (m + n))
        (ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_)
      have hzr : ‖z‖ ≤ r := (mem_ball_zero_iff.mp hz).le
      calc
        ‖(star (c m) * c n) * (star (z ^ m) * z ^ n)‖
            = ‖star (c m) * c n‖ * (‖z‖ ^ m * ‖z‖ ^ n) := by
              rw [norm_mul]; congr 1; rw [norm_mul, norm_star, norm_pow, norm_pow]
        _ ≤ ‖star (c m) * c n‖ * r ^ (m + n) := by
            rw [pow_add]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hzr m)
                (pow_le_pow_left₀ (norm_nonneg _) hzr n) (pow_nonneg (norm_nonneg _) _)
                (pow_nonneg hr0 _)) (norm_nonneg _)
    have hexpand : (fun z : ℂ ↦ star (S N z) * S N z) =
        fun z ↦ ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N,
          (star (c m) * c n) * (star (z ^ m) * z ^ n) := funext fun z ↦ by
      dsimp only [S]
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [star_mul]
      ring
    rw [hexpand, integral_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ hint_mon m n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [integral_finsetSum _ fun n _ ↦ hint_mon m n]
    have hdiag : ∀ n ∈ Finset.range N,
        ∫ z, (star (c m) * c n) * (star (z ^ m) * z ^ n) ∂μr =
          if m = n then ((‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) : ℝ) : ℂ) else 0 := by
      intro n _
      rw [integral_const_mul]
      change (star (c m) * c n) * ∫ z in ball (0 : ℂ) r, star (z ^ m) * z ^ n ∂diskAreaMeasure = _
      rw [setIntegral_star_pow_mul_pow_diskAreaMeasure hr0 hr1.le m n]
      split_ifs with hmn
      · subst hmn
        have hcc : star (c m) * c m = ((‖c m‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
        rw [hcc]
        push_cast
        ring
      · simp
    rw [Finset.sum_congr rfl hdiag, Finset.sum_ite_eq]
    simp [hm]
  have hre : Tendsto (fun N : ℕ ↦
      ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)) atTop
      (𝓝 (∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂diskAreaMeasure)) := by
    have hlim := Complex.continuous_re.tendsto _ |>.comp hdct
    have hL : (fun N : ℕ ↦ (∫ z, star (S N z) * S N z ∂μr).re) =
        fun N : ℕ ↦ ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2) := by
      funext N
      rw [hsum_eval N, Complex.re_sum]
      exact Finset.sum_congr rfl fun n _ ↦ Complex.ofReal_re _
    have hR : (∫ z, star (F z) * F z ∂μr).re =
        ∫ z in ball (0 : ℂ) r, ‖F z‖ ^ 2 ∂diskAreaMeasure := by
      have hfun : (fun z : ℂ ↦ star (F z) * F z) = fun z : ℂ ↦ ((‖F z‖ ^ 2 : ℝ) : ℂ) := by
        funext z
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hfun, integral_complex_ofReal, Complex.ofReal_re]
    simpa only [Function.comp_def, hL, hR] using hlim
  exact (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by positivity) _).mpr hre

private lemma rk_mem_and_tendsto :
    (∀ k : ℕ, 0 ≤ 1 - 1 / ((k : ℝ) + 2) ∧ 1 - 1 / ((k : ℝ) + 2) < 1) ∧
      Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hdiv_pos : 0 < 1 / ((k : ℝ) + 2) := div_pos zero_lt_one (by linarith)
    exact ⟨by linarith, by linarith⟩
  · have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1

/-- **Parseval's identity in $A^2(\mathbb{D})$**: the weighted squared norms of the Taylor
coefficients of `f : DiskBergmanSpace 2` sum to `‖f‖ ^ 2`. -/
theorem parseval_diskBergmanSpace_two (f : DiskBergmanSpace 2) :
    HasSum (fun n : ℕ ↦ ‖DiskBergmanSpace.taylorCoeffCLM 2 n f‖ ^ 2 * ((n : ℝ) + 1)⁻¹)
      (‖f‖ ^ 2) := by
  let a : ℕ → ℂ := fun n ↦ DiskBergmanSpace.taylorCoeffCLM 2 n f
  have hf_int : Integrable (fun z ↦ ‖f z‖ ^ 2) diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.integrable_norm_rpow
  have hnorm_eq : ‖f‖ ^ 2 = ∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure := by
    simpa only [Real.rpow_two] using f.norm_rpow_eq_integral
  have hr_eq : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      HasSum (fun n : ℕ ↦ ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2))
        (∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure) := fun {r} hr0 hr1 ↦ by
    have hraw := setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn f.differentiableOn hr0 hr1
    refine hraw.congr_fun fun n ↦ ?_
    have hc : iteratedDeriv n f 0 / (n.factorial : ℂ) = a n := by
      simp only [a, DiskBergmanSpace.taylorCoeffCLM_apply]
      ring
    rw [hc]
  have hfin_le : ∀ N : ℕ, ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤ ‖f‖ ^ 2 := by
    intro N
    refine le_of_tendsto (x := 𝓝[<] (1 : ℝ)) (by
      simpa using ((by fun_prop : Continuous fun r : ℝ ↦
        ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)).tendsto
          1).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have hsum_r := hr_eq hr0.le hr1
    calc
      ∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ * r ^ (2 * n + 2)
          ≤ ∫ z in ball (0 : ℂ) r, ‖f z‖ ^ 2 ∂diskAreaMeasure :=
            hsum_r.summable.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq hsum_r.tsum_eq
      _ ≤ ∫ z, ‖f z‖ ^ 2 ∂diskAreaMeasure :=
          setIntegral_le_integral hf_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ = ‖f‖ ^ 2 := hnorm_eq.symm
  have hsumm : Summable (fun n : ℕ ↦ ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹) :=
    summable_of_sum_range_le (fun n ↦ by positivity) hfin_le
  have hle : ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ ≤ ‖f‖ ^ 2 :=
    hsumm.tsum_le_of_sum_range_le hfin_le
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_mem := rk_mem_and_tendsto.1
  have hrk_lim := rk_mem_and_tendsto.2
  have hge_k : ∀ k : ℕ,
      ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂diskAreaMeasure ≤
        ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ := fun k ↦ by
    have hsum_k := hr_eq (hrk_mem k).1 (hrk_mem k).2
    rw [← hsum_k.tsum_eq]
    refine hsum_k.summable.tsum_le_tsum (fun n ↦ ?_) hsumm
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (hrk_mem k).1 (hrk_mem k).2.le)
  have hlim_ball :
      Tendsto (fun k : ℕ ↦ ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂diskAreaMeasure)
        atTop (𝓝 (‖f‖ ^ 2)) := by
    have hcongr : ∀ k : ℕ, ∫ z in ball (0 : ℂ) (rk k), ‖f z‖ ^ 2 ∂diskAreaMeasure =
        ∫ z, (ball (0 : ℂ) (rk k)).indicator (fun w ↦ ‖f w‖ ^ 2) z ∂diskAreaMeasure :=
      fun k ↦ (integral_indicator measurableSet_ball).symm
    simp_rw [hcongr, hnorm_eq]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ ‖f z‖ ^ 2)
      (fun k ↦ (hf_int.aestronglyMeasurable.indicator measurableSet_ball)) hf_int
      (fun k ↦ Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ ball (0 : ℂ) (rk k)
        · simp [hz]
        · simp [hz]) ?_
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with z hz
    have hev : ∀ᶠ k in atTop, ‖z‖ < rk k := (tendsto_order.mp hrk_lim).1 ‖z‖ hz
    refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    exact (indicator_of_mem (mem_ball_zero_iff.mpr hk) (fun w ↦ ‖f w‖ ^ 2)).symm
  have hge : ‖f‖ ^ 2 ≤ ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ :=
    le_of_tendsto hlim_ball (Eventually.of_forall hge_k)
  have heq : ∑' n : ℕ, ‖a n‖ ^ 2 * ((n : ℝ) + 1)⁻¹ = ‖f‖ ^ 2 := le_antisymm hle hge
  rw [← heq]
  exact hsumm.hasSum

private lemma memLp_of_weightedBergman
    (g : WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) :
    MemLp g (ENNReal.ofReal 2) diskAreaMeasure := by
  have haesm : AEStronglyMeasurable g diskAreaMeasure :=
    aestronglyMeasurable_diskAreaMeasure_of_continuousOn g.continuousOn
  rw [memLp_iff_eLpNorm_of_pos (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top haesm,
    ENNReal.toReal_ofReal (by norm_num)]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (ne_of_lt ?_)
  let rk : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hrk_mem := rk_mem_and_tendsto.1
  have hrk_lim := rk_mem_and_tendsto.2
  let F : ℕ → ℂ → ℝ≥0∞ := fun k z ↦
    (ball (0 : ℂ) (rk k)).indicator (fun w ↦ ‖g w‖ₑ ^ (2 : ℝ)) z
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) diskAreaMeasure := fun k ↦
    ((haesm.eNorm.pow_const (2 : ℝ)).indicator measurableSet_ball)
  have hF_lim : ∀ᵐ z ∂diskAreaMeasure, ‖g z‖ₑ ^ (2 : ℝ) ≤ liminf (fun k ↦ F k z) atTop := by
    filter_upwards [ae_norm_lt_one_diskAreaMeasure] with z hz
    have hev : ∀ᶠ k in atTop, ‖z‖ < rk k := (tendsto_order.mp hrk_lim).1 ‖z‖ hz
    have htend : Tendsto (fun k ↦ F k z) atTop (𝓝 (‖g z‖ₑ ^ (2 : ℝ))) :=
      tendsto_const_nhds.congr' (hev.mono fun k hk ↦
        (indicator_of_mem (mem_ball_zero_iff.mpr hk) (fun w ↦ ‖g w‖ₑ ^ (2 : ℝ))).symm)
    exact htend.liminf_eq.ge
  have hF_le : ∀ k : ℕ, ∫⁻ z, F k z ∂diskAreaMeasure ≤ ENNReal.ofReal (‖g‖ ^ 2) := fun k ↦ by
    have hsum_k := setIntegral_ball_norm_sq_eq_hasSum_of_differentiableOn
      g.differentiableOn (hrk_mem k).1 (hrk_mem k).2
    have hle_real : ∫ z in ball (0 : ℂ) (rk k), ‖g z‖ ^ 2 ∂diskAreaMeasure ≤ ‖g‖ ^ 2 := by
      rw [← hsum_k.tsum_eq, g.norm_sq_eq_tsum]
      refine hsum_k.summable.tsum_le_tsum (fun n ↦ ?_) g.summable_norm_sq_mul
      simp only [coeff_eq_iteratedDeriv]
      exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (hrk_mem k).1 (hrk_mem k).2.le)
    have hint_k : IntegrableOn (fun z : ℂ ↦ ‖g z‖ ^ 2) (ball (0 : ℂ) (rk k)) diskAreaMeasure := by
      have hsub : closedBall (0 : ℂ) (rk k) ⊆ ball (0 : ℂ) 1 :=
        closedBall_subset_ball (hrk_mem k).2
      obtain ⟨Mg, hMg⟩ := (isCompact_closedBall (0 : ℂ) (rk k)).exists_bound_of_continuousOn
        (g.continuousOn.mono hsub)
      refine Integrable.of_bound
        ((g.continuousOn.mono (ball_subset_ball (hrk_mem k).2.le)).norm.pow 2
          |>.aestronglyMeasurable isOpen_ball.measurableSet) (Mg ^ 2) ?_
      refine ae_restrict_of_forall_mem measurableSet_ball fun z hz ↦ ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hMg z (ball_subset_closedBall hz)) 2
    have hlint_eq : ∫⁻ z, F k z ∂diskAreaMeasure =
        ENNReal.ofReal (∫ z in ball (0 : ℂ) (rk k), ‖g z‖ ^ 2 ∂diskAreaMeasure) := by
      rw [← integral_indicator measurableSet_ball,
        ofReal_integral_eq_lintegral_ofReal (hint_k.integrable_indicator measurableSet_ball)
          (Eventually.of_forall (indicator_nonneg fun _ _ ↦ sq_nonneg _))]
      refine lintegral_congr fun z ↦ ?_
      by_cases hz : z ∈ ball (0 : ℂ) (rk k)
      · simp only [F, indicator_of_mem hz, ← ofReal_norm]
        norm_cast
        rw [ENNReal.ofReal_pow (norm_nonneg _)]
      · simp [F, indicator_of_notMem hz]
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal hle_real
  calc
    ∫⁻ z, ‖g z‖ₑ ^ (2 : ℝ) ∂diskAreaMeasure
        ≤ ∫⁻ z, liminf (fun k ↦ F k z) atTop ∂diskAreaMeasure := lintegral_mono_ae hF_lim
    _ ≤ liminf (fun k ↦ ∫⁻ z, F k z ∂diskAreaMeasure) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal (‖g‖ ^ 2) :=
        liminf_le_of_frequently_le' (Eventually.of_forall hF_le).frequently
    _ < ⊤ := ENNReal.ofReal_lt_top

private lemma bergmanCoeff_eq_iteratedDeriv (f : DiskBergmanSpace 2) (n : ℕ) :
    iteratedDeriv n f 0 / (n.factorial : ℂ) = DiskBergmanSpace.taylorCoeffCLM 2 n f := by
  simp only [DiskBergmanSpace.taylorCoeffCLM_apply]
  ring

theorem diskBergmanTwo_norm_map (f : DiskBergmanSpace 2) :
    ‖ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) f f.differentiableOn
        ((parseval_diskBergmanSpace_two f).summable.congr fun n ↦ by
          rw [bergmanCoeff_eq_iteratedDeriv])‖ = ‖f‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq_tsum]
  conv_rhs => rw [← (parseval_diskBergmanSpace_two f).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [coeff_ofHolomorphicOn, bergmanCoeff_eq_iteratedDeriv]

/-- Canonical complex-linear isometric equivalence between `DiskBergmanSpace 2` ($A^2(\mathbb{D})$)
and `WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)`, preserving function values on `ℂ`. -/
def diskBergmanTwoEquiv :
    DiskBergmanSpace 2 ≃ₗᵢ[ℂ] WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) where
  toFun f :=
    ofHolomorphicOn f f.differentiableOn
      ((parseval_diskBergmanSpace_two f).summable.congr fun n ↦ by
        rw [bergmanCoeff_eq_iteratedDeriv])
  invFun g :=
    DiskBergmanSpace.mkOfDifferentiableOn 2 g g.differentiableOn
      (by exact memLp_of_weightedBergman g)
  left_inv f := DiskBergmanSpace.ext fun z hz ↦ by
    rw [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz]
  right_inv g := ext fun z hz ↦ by
    rw [ofHolomorphicOn_apply_of_mem _ _ _ hz,
      DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem 2 _ _ _ hz]
  map_add' f₁ f₂ := ext fun z hz ↦ by
    rw [add_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      DiskBergmanSpace.add_apply]
  map_smul' c f := ext fun z hz ↦ by
    rw [RingHom.id_apply, smul_apply, ofHolomorphicOn_apply_of_mem _ _ _ hz,
      ofHolomorphicOn_apply_of_mem _ _ _ hz, DiskBergmanSpace.smul_apply]
  norm_map' f := diskBergmanTwo_norm_map f

/-- `diskBergmanTwoEquiv` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem diskBergmanTwoEquiv_apply_fun (f : DiskBergmanSpace 2) (z : ℂ) :
    diskBergmanTwoEquiv f z = f z := by
  change (ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
    (f : ℂ → ℂ) f.differentiableOn _) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · exact ofHolomorphicOn_apply_of_mem _ _ _ hz
  · rw [ofHolomorphicOn_apply_of_notMem _ _ _ hz, f.apply_of_notMem hz]

/-- Definitional function-level characterization of `diskBergmanTwoEquiv`. -/
theorem diskBergmanTwoEquiv_def (f : DiskBergmanSpace 2) :
    (diskBergmanTwoEquiv f : ℂ → ℂ) = f :=
  funext fun z ↦ diskBergmanTwoEquiv_apply_fun f z

/-- `diskBergmanTwoEquiv.symm` preserves pointwise function values on `ℂ`. -/
@[simp, grind =]
theorem diskBergmanTwoEquiv_symm_apply_fun
    (f : WeightedHardySpace (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)) (z : ℂ) :
    diskBergmanTwoEquiv.symm f z = f z := by
  change (DiskBergmanSpace.mkOfDifferentiableOn 2 (f : ℂ → ℂ) f.differentiableOn
    (memLp_of_weightedBergman f)) z = f z
  by_cases hz : z ∈ ball (0 : ℂ) 1
  · simp [DiskBergmanSpace.mkOfDifferentiableOn_apply_of_mem, hz]
  · simp [hz, f.eq_zero_of_notMem hz]

/-- `diskBergmanTwoEquiv` preserves Taylor coefficients at `0`. -/
@[simp, grind =]
theorem coeff_diskBergmanTwoEquiv (f : DiskBergmanSpace 2) (n : ℕ) :
    (diskBergmanTwoEquiv f).coeff n = DiskBergmanSpace.taylorCoeffCLM 2 n f := by
  change (ofHolomorphicOn (β := fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹)
    (f : ℂ → ℂ) f.differentiableOn _).coeff n = DiskBergmanSpace.taylorCoeffCLM 2 n f
  rw [coeff_ofHolomorphicOn, bergmanCoeff_eq_iteratedDeriv]

/-- `diskBergmanTwoEquiv` sends `DiskBergmanSpace.monomial 2 n` to
`WeightedHardySpace.monomial (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) n`. -/
@[simp]
theorem diskBergmanTwoEquiv_monomial (n : ℕ) :
    diskBergmanTwoEquiv (DiskBergmanSpace.monomial 2 n) =
      monomial (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) n := by
  ext z hz
  rw [diskBergmanTwoEquiv_apply_fun, DiskBergmanSpace.monomial_apply_of_mem 2 n hz,
    monomial_apply_of_mem _ n hz]

private lemma memLp_two (f : DiskBergmanSpace 2) : MemLp f 2 diskAreaMeasure := by
  simpa only [ENNReal.ofReal_ofNat] using f.memLp

private def bergmanToL2 : DiskBergmanSpace 2 →ₗᵢ[ℂ] Lp ℂ 2 diskAreaMeasure where
  toFun f := (memLp_two f).toLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (f + g)),
      Lp.coeFn_add ((memLp_two f).toLp f) ((memLp_two g).toLp g),
      MemLp.coeFn_toLp (memLp_two f), MemLp.coeFn_toLp (memLp_two g)] with z hfg hadd hf hg
    rw [hfg, hadd, Pi.add_apply, hf, hg]
    rfl
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_two (c • f)),
      Lp.coeFn_smul c ((memLp_two f).toLp f), MemLp.coeFn_toLp (memLp_two f)] with z hcf hsmul hf
    rw [hcf, RingHom.id_apply, hsmul, Pi.smul_apply, hf]
    rfl
  norm_map' f := by
    change ‖(memLp_two f).toLp f‖ = ‖f‖
    rw [Lp.norm_toLp, DiskBergmanSpace.norm_eq_eLpNorm]
    congr 2
    norm_num

/-- Area-integral inner-product bridge for $A^2(\mathbb{D})$: the $L^2(\mathbb{D}, \mathrm{d}A)$
inner product of `f, g : DiskBergmanSpace 2` equals the weighted Hardy inner product
`⟪diskBergmanTwoEquiv f, diskBergmanTwoEquiv g⟫_ℂ`. -/
theorem integral_star_mul_eq_inner_diskBergmanTwoEquiv (f g : DiskBergmanSpace 2) :
    ∫ z, star (f z) * g z ∂diskAreaMeasure =
      ⟪diskBergmanTwoEquiv f, diskBergmanTwoEquiv g⟫_ℂ := by
  have hinner_L2 : ⟪bergmanToL2 f, bergmanToL2 g⟫_ℂ = ∫ z, star (f z) * g z ∂diskAreaMeasure := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_two f), MemLp.coeFn_toLp (memLp_two g)] with z hf hg
    change ⟪((memLp_two f).toLp f : ℂ → ℂ) z, ((memLp_two g).toLp g : ℂ → ℂ) z⟫_ℂ = _
    rw [hf, hg, RCLike.inner_apply, Complex.star_def, mul_comm]
  rw [← hinner_L2]
  have hiso :
      ⟪bergmanToL2 (diskBergmanTwoEquiv.symm (diskBergmanTwoEquiv f)),
        bergmanToL2 (diskBergmanTwoEquiv.symm (diskBergmanTwoEquiv g))⟫_ℂ =
        ⟪diskBergmanTwoEquiv f, diskBergmanTwoEquiv g⟫_ℂ :=
    (bergmanToL2.comp diskBergmanTwoEquiv.symm.toLinearIsometry).inner_map_map
      (diskBergmanTwoEquiv f) (diskBergmanTwoEquiv g)
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hiso

end BergmanBridge

end WeightedHardySpace

end Complex
