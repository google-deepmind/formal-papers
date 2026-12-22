/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CoronaAlgebra.Basic
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffGreen
import PaperLib.Analysis.CoronaCauchyBeltrami.WolffKoszul
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.HolomorphicFunctions.Montel.Basic
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Complex.Wirtinger.Potential
import TauCeti.Analysis.Fourier.Hardy.Basic
import TauCeti.Analysis.Fourier.Hardy.DiskFunction
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Wolff's `H¹₀`-Duality Proof of Carleson's Corona Theorem on the Unit Disc

This module completes T. Wolff's proof of Carleson's corona theorem on the open unit disc
`Metric.ball (0 : ℂ) 1` on top of `WolffGreen`, `WolffCarleson`, and `WolffKoszul`:

1. **Hahn–Banach extension, `L¹`-`L^∞` duality, and Hardy `H²` correction**: given the smooth `∂̄`
   solution `a_{j,k}` to `∂̄ a_{j,k} = koszulG f j k` on `closedBall 0 ((1 + R) / 2)`
   (`IsCompact.exists_contDiff_conjWirtingerDeriv_apply_one_eq`), we extend the
   functional `u ↦ ∫ a_{j,k} u` from `A₀ = span {e_{m+1}}` to `L¹(∂𝔻)` with norm
   `≤ wolffDualConst n δ`, represent it by `ψ_{j,k} ∈ L^∞(∂𝔻)` (`MeasureTheory.Lp.dualEquiv`),
   and lift `a_{j,k} - ψ_{j,k}` to `TauCeti.HardySpace` with holomorphic `diskFunction` `h_{j,k}`.
2. **Smooth corona theorem**: setting
   `g_j = koszulPhi f j + ∑ k, ((a_{j,k} - h_{j,k}) - (a_{k,j} - h_{k,j})) * f_k`, we verify
   holomorphy on `ball 0 1` (`∂̄ g_j = 0`), the Bézout identity `∑ j, f_j * g_j = 1`, and the
   uniform bound `‖g_j‖ ≤ δ⁻¹ + 2 n · wolffDualConst n δ` via radial `L¹` convergence and the
   Poisson integral representation.
3. **Normal-family reduction (`Complex.carleson_corona_ball_proved`)**: dilating an arbitrary
   `IsCoronaTupleOn (ball 0 1) δ f` by `r_m = 1 - 1 / (m + 2) ↑ 1` and extracting a locally
   uniformly convergent subsequence via `TauCeti.montel` proves Carleson's corona theorem.
-/

namespace Complex

open MeasureTheory Metric Real Filter Topology Set
open scoped ComplexConjugate ENNReal

/-! ### Section 1: Hahn–Banach extension, `L¹`-`L^∞` duality, and Hardy `H²` correction -/

private lemma fourier_natCast_eq_toCircle_pow (m : ℕ) (t : AddCircle (1 : ℝ)) :
    AddCircle.fourier (T := 1) (m : ℤ) t = (AddCircle.toCircle t : ℂ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, AddCircle.fourier_add, ih, AddCircle.fourier_one, pow_succ]

/-- Dominated convergence for radial limits of continuous functions on `closedBall 0 1` in `L¹`. -/
private lemma tendsto_integral_norm_radial_sub_zero {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall (0 : ℂ) 1)) :
    Tendsto (fun r : ℝ ↦ ∫ t : AddCircle (1 : ℝ),
        ‖F ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - F (AddCircle.toCircle t : ℂ)‖
          ∂AddCircle.haarAddCircle)
      (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hF
  have hmem_cl : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t : AddCircle (1 : ℝ),
      (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun r hr t ↦ by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Circle.norm_coe, mul_one]
    exact hr.2.le
  have ht0 : ∫ _t : AddCircle (1 : ℝ), (0 : ℝ) ∂AddCircle.haarAddCircle = 0 := by simp
  rw [← ht0]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : AddCircle (1 : ℝ) ↦ 2 * M) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hc1 : Continuous fun t : AddCircle (1 : ℝ) ↦ F ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
      hF.comp_continuous (continuous_const.mul (continuous_subtypeVal.comp
        (AddCircle.continuous_toCircle (T := 1)))) (hmem_cl r hr)
    have hc2 : Continuous fun t : AddCircle (1 : ℝ) ↦ F (AddCircle.toCircle t : ℂ) :=
      hF.comp_continuous (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
        fun t ↦ by simp
    exact (hc1.sub hc2).norm.aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    refine Filter.Eventually.of_forall fun t ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hM _ (hmem_cl r hr t)
    have h2 := hM (AddCircle.toCircle t : ℂ) (by simp)
    exact (norm_sub_le _ _).trans (by linarith)
  · refine Filter.Eventually.of_forall fun t ↦ ?_
    have hζ : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
    have harg : Tendsto (fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ)) (𝓝[<] 1)
        (nhdsWithin (AddCircle.toCircle t : ℂ) (closedBall (0 : ℂ) 1)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous fun r : ℝ ↦ (r : ℂ) * (AddCircle.toCircle t : ℂ) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
        exact hmem_cl r hr t
    have hlim := ((hF _ hζ).tendsto.comp harg).sub_const (F (AddCircle.toCircle t : ℂ))
    simpa [sub_self] using hlim.norm

/-- For each pair `(j, k)`, Hahn–Banach + `L¹` duality + Hardy `H²` produces a `C²` function
`a`, a holomorphic function `h` on `ball 0 1`, and a boundary function `ψ ∈ L^∞(∂𝔻)` with
`‖ψ‖ ≤ wolffDualConst n δ` such that `∂̄ a = koszulG f j k` on `ball 0 1` and
`(a - h)(r e^{iθ}) → ψ(θ)` in `L¹(∂𝔻)` as `r → 1⁻`. -/
private theorem exists_dbar_solution_with_bdd_boundary {n : ℕ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hbound : ∀ m, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f m z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) (j k : Fin n) :
    ∃ (a h : ℂ → ℂ) (ψ : Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1))),
      ContDiff ℝ 2 a ∧
      (∀ z ∈ ball (0 : ℂ) 1, TauCeti.conjWirtingerDeriv a z 1 = koszulG f j k z) ∧
      DifferentiableOn ℂ h (ball (0 : ℂ) 1) ∧
      (∀ᵐ t ∂AddCircle.haarAddCircle (T := 1), ‖ψ t‖ ≤ wolffDualConst n δ) ∧
      Tendsto (fun r : ℝ ↦ ∫ t : AddCircle (1 : ℝ),
          ‖(a ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - h ((r : ℂ) * (AddCircle.toCircle t : ℂ))) -
            ψ t‖ ∂AddCircle.haarAddCircle)
        (𝓝[<] 1) (𝓝 0) := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)
  set r₁ := (1 + R) / 2
  have hr₁ : 1 < r₁ := by dsimp only [r₁]; linarith
  have hr₁R : r₁ < R := by dsimp only [r₁]; linarith
  obtain ⟨a, ha_cd, ha_eq⟩ :=
    (isCompact_closedBall (0 : ℂ) r₁).exists_contDiff_conjWirtingerDeriv_apply_one_eq (n := 2)
      (by norm_num) isOpen_ball (closedBall_subset_ball hr₁R) (contDiffOn_koszulG hδ hf hlow j k)
  let a_cont : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun t ↦ a (AddCircle.toCircle t : ℂ),
      ha_cd.continuous.comp
        (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))⟩
  let a_Linf : Lp ℂ ∞ μ := ContinuousMap.toLp ∞ μ ℂ a_cont
  let L : StrongDual ℂ (Lp ℂ 1 μ) := MeasureTheory.Lp.toDual ℂ μ ∞ 1 a_Linf
  let A₀ : Submodule ℂ (Lp ℂ 1 μ) :=
    Submodule.span ℂ (Set.range fun m : ℕ ↦ AddCircle.fourierLp (T := 1) 1 ((m + 1 : ℕ) : ℤ))
  -- Every `u ∈ A₀` is a.e. represented by an entire function `q` with `q 0 = 0`
  have hA₀_rep : ∀ u ∈ A₀, ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ q 0 = 0 ∧
      (u : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ] fun t ↦ q (AddCircle.toCircle t : ℂ) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      refine ⟨fun w ↦ w ^ (m + 1), differentiable_pow _, by simp, ?_⟩
      filter_upwards [AddCircle.coeFn_fourierLp (T := 1) 1 ((m + 1 : ℕ) : ℤ)] with t ht
      rw [ht, fourier_natCast_eq_toCircle_pow]
    | zero =>
      refine ⟨0, differentiable_const 0, rfl, ?_⟩
      filter_upwards [Lp.coeFn_zero ℂ 1 μ] with t ht
      exact ht
    | add x y _ _ hx hy =>
      obtain ⟨q₁, hq₁, hq₁0, h₁⟩ := hx
      obtain ⟨q₂, hq₂, hq₂0, h₂⟩ := hy
      refine ⟨fun w ↦ q₁ w + q₂ w, hq₁.add hq₂, by simp [hq₁0, hq₂0], ?_⟩
      filter_upwards [Lp.coeFn_add x y, h₁, h₂] with t hadd ht₁ ht₂
      rw [hadd, Pi.add_apply, ht₁, ht₂]
    | smul c x _ hx =>
      obtain ⟨q, hq, hq0, h₁⟩ := hx
      refine ⟨fun w ↦ c * q w, (differentiable_const c).mul hq, by simp [hq0], ?_⟩
      filter_upwards [Lp.coeFn_smul c x, h₁] with t hsmul ht₁
      rw [hsmul, Pi.smul_apply, ht₁, smul_eq_mul]
  -- Bound `‖L.comp A₀.subtypeL‖ ≤ wolffDualConst n δ`
  have hL_bound : ‖L.comp A₀.subtypeL‖ ≤ wolffDualConst n δ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (wolffDualConst_nonneg n hδ) fun ⟨u, hu⟩ ↦ ?_
    obtain ⟨q, hq, hq0, hu_ae⟩ := hA₀_rep u hu
    have hLu : L u = Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1 := by
      simp only [L, MeasureTheory.Lp.toDual_apply]
      calc ∫ t, a_Linf t * u t ∂μ
          = ∫ t, a (AddCircle.toCircle t : ℂ) * q (AddCircle.toCircle t : ℂ) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ a_cont, hu_ae] with
              t ha' hu'
            rw [ha', hu']; rfl
        _ = Real.circleAverage (fun ζ ↦ a ζ * q ζ) 0 1 := by
            simpa only [Complex.ofReal_one, one_mul, add_zero] using
              AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
                (fun ζ ↦ a ζ * q ζ) 0 1
    have hu_norm : ‖(⟨u, hu⟩ : A₀)‖ = Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
      change ‖u‖ = Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1
      rw [MeasureTheory.L1.norm_eq_integral_norm]
      calc ∫ t, ‖u t‖ ∂μ
          = ∫ t, ‖q (AddCircle.toCircle t : ℂ)‖ ∂μ :=
            integral_congr_ae (hu_ae.fun_comp norm)
        _ = Real.circleAverage (fun ζ ↦ ‖q ζ‖) 0 1 := by
            simpa only [Complex.ofReal_one, one_mul, add_zero] using
              AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
                (fun ζ ↦ ‖q ζ‖) 0 1
    change ‖L u‖ ≤ wolffDualConst n δ * ‖(⟨u, hu⟩ : A₀)‖
    rw [hLu, hu_norm]
    exact norm_circleAverage_mul_le_wolffDualConst hδ hr₁ hr₁R hf hbound hlow ha_cd ha_eq hq hq0
  -- Hahn–Banach extension and `L¹`-`L^∞` representation
  obtain ⟨Φ, hΦ_ext, hΦ_norm⟩ := exists_extension_norm_eq A₀ (L.comp A₀.subtypeL)
  let ψ : Lp ℂ ∞ μ := (MeasureTheory.Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm Φ
  have hψ_norm : ‖ψ‖ ≤ wolffDualConst n δ := by
    have heq : ‖ψ‖ = ‖Φ‖ :=
      (MeasureTheory.Lp.dualEquiv ℂ μ ∞ 1 ENNReal.one_ne_top).symm.norm_map Φ
    linarith
  have hψ_ae : ∀ᵐ t ∂μ, ‖ψ t‖ ≤ wolffDualConst n δ := by
    filter_upwards [ae_le_eLpNormEssSup (f := (ψ : AddCircle (1 : ℝ) → ℂ)) (μ := μ)] with t ht
    have he : eLpNormEssSup (ψ : AddCircle (1 : ℝ) → ℂ) μ = ‖ψ‖ₑ := by
      rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable ψ)]
    rw [he] at ht
    have hto := ENNReal.toReal_mono eNorm_ne_top ht
    simpa [toReal_eNorm] using hto.trans hψ_norm
  -- Construct `h_bdry = a_Linf - ψ ∈ HardySpace`
  let h_bdry : Lp ℂ 2 μ := ((Lp.memLp (a_Linf - ψ)).mono_exponent le_top).toLp ⇑(a_Linf - ψ)
  have hh_ae : (h_bdry : AddCircle (1 : ℝ) → ℂ) =ᵐ[μ]
      fun t ↦ a (AddCircle.toCircle t : ℂ) - ψ t := by
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (a_Linf - ψ)).mono_exponent le_top),
      Lp.coeFn_sub a_Linf ψ, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ a_cont] with t h1 h2 h3
    rw [h1, h2, Pi.sub_apply, h3]; rfl
  have hh_mem : h_bdry ∈ TauCeti.hardySubmodule := by
    rw [TauCeti.mem_hardySubmodule_iff]
    intro m hm
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -m - 1)
    have hneg_m : -m = ((p + 1 : ℕ) : ℤ) := by omega
    let ep : Lp ℂ 1 μ := AddCircle.fourierLp (T := 1) 1 ((p + 1 : ℕ) : ℤ)
    have hep_mem : ep ∈ A₀ := Submodule.subset_span ⟨p, rfl⟩
    have hΦ_eq_L : Φ ep = L ep := hΦ_ext ⟨ep, hep_mem⟩
    have hint_a : Integrable (fun t ↦ a_Linf t * ep t) μ := by
      refine (integrable_const (‖a_Linf‖ : ℝ)).mono'
        ((Lp.aestronglyMeasurable a_Linf).mul (Lp.aestronglyMeasurable ep)) ?_
      filter_upwards [ae_le_eLpNormEssSup (f := (a_Linf : AddCircle (1 : ℝ) → ℂ)) (μ := μ),
        AddCircle.coeFn_fourierLp (T := 1) 1 ((p + 1 : ℕ) : ℤ)] with t hat het
      have he : eLpNormEssSup (a_Linf : AddCircle (1 : ℝ) → ℂ) μ = ‖a_Linf‖ₑ := by
        rw [Lp.eNorm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable a_Linf)]
      rw [he] at hat
      have ha_le : ‖a_Linf t‖ ≤ ‖a_Linf‖ := by
        simpa [toReal_eNorm] using ENNReal.toReal_mono eNorm_ne_top hat
      rw [norm_mul, het, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
      exact ha_le
    have hint_ψ : Integrable (fun t ↦ ψ t * ep t) μ := by
      refine (integrable_const (wolffDualConst n δ)).mono'
        ((Lp.aestronglyMeasurable ψ).mul (Lp.aestronglyMeasurable ep)) ?_
      filter_upwards [hψ_ae,
        AddCircle.coeFn_fourierLp (T := 1) 1 ((p + 1 : ℕ) : ℤ)] with t hψt het
      rw [norm_mul, het, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
      exact hψt
    rw [AddCircle.fourierCoeff]
    have hcongr : (fun t ↦ AddCircle.fourier (T := 1) (-m) t • h_bdry t) =ᵐ[μ]
        fun t ↦ a_Linf t * ep t - ψ t * ep t := by
      filter_upwards [hh_ae, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ a_cont,
        AddCircle.coeFn_fourierLp (T := 1) 1 ((p + 1 : ℕ) : ℤ)] with t hht hat het
      have hat' : a_Linf t = a (AddCircle.toCircle t : ℂ) := hat
      rw [hht, ← hat', hneg_m, ← het, smul_eq_mul]
      change ep t * (a_Linf t - ψ t) = a_Linf t * ep t - ψ t * ep t
      ring
    rw [integral_congr_ae hcongr, integral_sub hint_a hint_ψ]
    have h1 : ∫ t, a_Linf t * ep t ∂μ = L ep := (MeasureTheory.Lp.toDual_apply a_Linf ep).symm
    have h2 : ∫ t, ψ t * ep t ∂μ = Φ ep :=
      MeasureTheory.Lp.integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top Φ ep
    rw [h1, h2, hΦ_eq_L, sub_self]
  let H : TauCeti.HardySpace := ⟨h_bdry, hh_mem⟩
  refine ⟨a, H.diskFunction, ψ, ha_cd, fun z hz ↦ ha_eq z (ball_subset_closedBall
    (ball_subset_ball hr₁.le hz)), H.differentiableOn_diskFunction, hψ_ae, ?_⟩
  -- Radial `L¹` convergence: `(a - H.diskFunction)(r ζ) → ψ` as `r → 1⁻`
  have hdisk_cont : ∀ r ∈ Ioo (0 : ℝ) 1, Continuous fun t : AddCircle (1 : ℝ) ↦
      H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) := fun r hr ↦
    H.differentiableOn_diskFunction.continuousOn.comp_continuous
      (continuous_const.mul (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1))))
      fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Circle.norm_coe, mul_one]
        exact hr.2
  have ha_lim := tendsto_integral_norm_radial_sub_zero ha_cd.continuous.continuousOn
  have hH_L2 := H.tendsto_eLpNorm_diskFunction_sub
  have hH_L1 : Tendsto (fun r : ℝ ↦ ∫ t : AddCircle (1 : ℝ),
        ‖H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (a (AddCircle.toCircle t : ℂ) - ψ t)‖ ∂μ)
      (𝓝[<] 1) (𝓝 0) := by
    have htoReal : Tendsto (fun r : ℝ ↦
        (eLpNorm (fun t ↦ H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (H : Lp ℂ 2 μ) t) 2 μ).toReal) (𝓝[<] 1) (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hH_L2
      simpa [Function.comp_def] using h
    refine squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      ?_ htoReal
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hmeas : AEStronglyMeasurable (fun t : AddCircle (1 : ℝ) ↦
        H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
          (a (AddCircle.toCircle t : ℂ) - ψ t)) μ :=
      (hdisk_cont r hr).aestronglyMeasurable.sub
        (a_cont.continuous.aestronglyMeasurable.sub (Lp.aestronglyMeasurable ψ))
    have h12 : eLpNorm (fun t : AddCircle (1 : ℝ) ↦
          H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            (a (AddCircle.toCircle t : ℂ) - ψ t)) 1 μ ≤
        eLpNorm (fun t : AddCircle (1 : ℝ) ↦
          H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (H : Lp ℂ 2 μ) t) 2 μ := by
      have hcongr : eLpNorm (fun t : AddCircle (1 : ℝ) ↦
            H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              (a (AddCircle.toCircle t : ℂ) - ψ t)) 1 μ =
          eLpNorm (fun t : AddCircle (1 : ℝ) ↦
            H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (H : Lp ℂ 2 μ) t) 1 μ := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [hh_ae] with t ht
        change _ - _ = _ - h_bdry t
        rw [ht]
      rw [hcongr]
      exact eLpNorm_le_eLpNorm_of_exponent_le one_le_two
    have hfin : eLpNorm (fun t : AddCircle (1 : ℝ) ↦
        H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - (H : Lp ℂ 2 μ) t) 2 μ ≠ ⊤ := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
        (hdisk_cont r hr).continuousOn
      have hmem : MemLp (fun t : AddCircle (1 : ℝ) ↦
          H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ))) 2 μ :=
        (memLp_top_of_bound (hdisk_cont r hr).aestronglyMeasurable M
          (Eventually.of_forall fun t ↦ hM t (Set.mem_univ t))).mono_exponent le_top
      exact (hmem.sub (Lp.memLp h_bdry)).eLpNorm_lt_top.ne
    rw [integral_norm_eq_lintegral_eNorm hmeas, ← eLpNorm_one_eq_lintegral_eNorm hmeas]
    exact ENNReal.toReal_mono hfin h12
  refine squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    ?_ (by simpa using ha_lim.add hH_L1)
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have ha_r_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
      a ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μ :=
    (ha_cd.continuous.comp (continuous_const.mul (continuous_subtypeVal.comp
      (AddCircle.continuous_toCircle (T := 1))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have ha_b_int : Integrable (fun t : AddCircle (1 : ℝ) ↦ a (AddCircle.toCircle t : ℂ)) μ :=
    a_cont.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH_r_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
      H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μ :=
    (hdisk_cont r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hψ_int : Integrable (fun t : AddCircle (1 : ℝ) ↦ ψ t) μ :=
    (Lp.memLp ψ).integrable le_top
  have ha_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
      ‖a ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - a (AddCircle.toCircle t : ℂ)‖) μ :=
    (ha_r_int.sub ha_b_int).norm
  have hH_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
      ‖H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
        (a (AddCircle.toCircle t : ℂ) - ψ t)‖) μ :=
    (hH_r_int.sub (ha_b_int.sub hψ_int)).norm
  rw [← integral_add ha_int hH_int]
  refine integral_mono ((ha_r_int.sub hH_r_int).sub hψ_int).norm (ha_int.add hH_int) fun t ↦ ?_
  have hid : (a ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
      H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ))) - ψ t =
      (a ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - a (AddCircle.toCircle t : ℂ)) -
      (H.diskFunction ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
        (a (AddCircle.toCircle t : ℂ) - ψ t)) := by ring
  rw [hid]
  exact norm_sub_le _ _

/-! ### Section 2: Smooth corona theorem on the unit disc -/

/-- **Smooth corona theorem**: if `f : Fin n → ℂ → ℂ` is holomorphic on `ball 0 R` (`1 < R`)
with `‖f m z‖ ≤ 1` on `closedBall 0 1` and `max_m ‖f m z‖ ≥ δ` on `ball 0 R`, then there exists
a holomorphic Bézout tuple `g : Fin n → ℂ → ℂ` on `ball 0 1` bounded uniformly by
`δ⁻¹ + 2 * n * wolffDualConst n δ`. -/
private theorem exists_corona_solution_smooth {n : ℕ} {δ R : ℝ}
    (hδ : 0 < δ) (hR : 1 < R)
    {f : Fin n → ℂ → ℂ} (hf : ∀ m, DifferentiableOn ℂ (f m) (ball (0 : ℂ) R))
    (hbound : ∀ m, ∀ z ∈ closedBall (0 : ℂ) 1, ‖f m z‖ ≤ 1)
    (hlow : ∀ z ∈ ball (0 : ℂ) R, ∃ m, δ ≤ ‖f m z‖) :
    ∃ g : Fin n → ℂ → ℂ,
      (∀ j : Fin n, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1)) ∧
      (∀ j : Fin n, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ δ⁻¹ + 2 * (n : ℝ) * wolffDualConst n δ) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1) := by
  let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle (T := 1)
  choose a h ψ ha_cd ha_eq hh_diff hψ_ae hbh_lim using fun j k ↦
    exists_dbar_solution_with_bdd_boundary hδ hR hf hbound hlow j k
  let b : Fin n → Fin n → ℂ → ℂ := fun j k z ↦ a j k z - h j k z
  let g : Fin n → ℂ → ℂ := fun j z ↦ koszulPhi f j z + ∑ k : Fin n, (b j k z - b k j z) * f k z
  -- 1. Bézout identity `∑ j, f j z * g j z = 1`
  have hbezout : ∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j z * g j z = 1 := by
    intro z hz
    have hsum_anti : ∑ j : Fin n, ∑ k : Fin n, f j z * ((b j k z - b k j z) * f k z) = 0 := by
      set S := ∑ j : Fin n, ∑ k : Fin n, f j z * ((b j k z - b k j z) * f k z)
      have hswap : S = -S := by
        calc S
            = ∑ k : Fin n, ∑ j : Fin n, f j z * ((b j k z - b k j z) * f k z) := Finset.sum_comm
          _ = ∑ k : Fin n, ∑ j : Fin n, -(f k z * ((b k j z - b j k z) * f j z)) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
          _ = -S := by simp only [S, Finset.sum_neg_distrib]
      have h2 : (2 : ℂ) * S = 0 := by
        calc (2 : ℂ) * S = S + S := by ring
          _ = -S + S := by nth_rw 1 [hswap]
          _ = 0 := neg_add_cancel S
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    calc ∑ j : Fin n, f j z * g j z
        = ∑ j : Fin n, (f j z * koszulPhi f j z +
            ∑ k : Fin n, f j z * ((b j k z - b k j z) * f k z)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [g, mul_add, Finset.mul_sum]
      _ = (∑ j : Fin n, f j z * koszulPhi f j z) +
            ∑ j : Fin n, ∑ k : Fin n, f j z * ((b j k z - b k j z) * f k z) :=
          Finset.sum_add_distrib
      _ = 1 := by
          rw [sum_mul_koszulPhi_eq_one hδ (hlow z (ball_subset_ball hR.le hz)), hsum_anti, add_zero]
  -- 2. Holomorphy of `g j` on `ball 0 1` via `∂̄(g j) = 0`
  have hg_hol : ∀ j : Fin n, DifferentiableOn ℂ (g j) (ball (0 : ℂ) 1) := by
    intro j z hz
    have hzR : z ∈ ball (0 : ℂ) R := ball_subset_ball hR.le hz
    have hf_at : ∀ m, DifferentiableAt ℂ (f m) z := fun m ↦
      (hf m).differentiableAt (isOpen_ball.mem_nhds hzR)
    have hphi_at : ∀ m, DifferentiableAt ℝ (koszulPhi f m) z := fun m ↦
      differentiableAt_koszulPhi hδ hf hlow m hzR
    have hb_at : ∀ i l, DifferentiableAt ℝ (b i l) z := fun i l ↦
      ((ha_cd i l).differentiable (by norm_num) z).sub
        (((hh_diff i l).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ)
    have hb_dbar : ∀ i l, TauCeti.conjWirtingerDeriv (b i l) z 1 = koszulG f i l z := fun i l ↦ by
      have hsub := TauCeti.conjWirtingerDeriv_sub ((ha_cd i l).differentiable (by norm_num) z)
        (((hh_diff i l).differentiableAt (isOpen_ball.mem_nhds hz)).restrictScalars ℝ)
      have hb_eq : b i l = a i l - h i l := rfl
      have h1 : TauCeti.conjWirtingerDeriv (b i l) z 1 =
          TauCeti.conjWirtingerDeriv (a i l) z 1 - TauCeti.conjWirtingerDeriv (h i l) z 1 := by
        rw [hb_eq, hsub]; rfl
      rw [h1, ha_eq i l z hz, ((hh_diff i l).differentiableAt
        (isOpen_ball.mem_nhds hz)).conjWirtingerDeriv_eq_zero]
      simp
    have hterm_diff : ∀ k : Fin n, DifferentiableAt ℝ (fun w ↦ (b j k w - b k j w) * f k w) z :=
      fun k ↦ ((hb_at j k).sub (hb_at k j)).mul ((hf_at k).restrictScalars ℝ)
    have hg_diffR : DifferentiableAt ℝ (g j) z :=
      (hphi_at j).add (DifferentiableAt.fun_sum fun k _ ↦ hterm_diff k)
    refine ((TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hg_diffR).mpr ?_
      ).differentiableWithinAt
    have hadd := TauCeti.conjWirtingerDeriv_add (hphi_at j)
      (DifferentiableAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm_diff k)
    have hg_eq : g j = koszulPhi f j + fun a ↦ ∑ c : Fin n, (b j c a - b c j a) * f c a := rfl
    have h1 : TauCeti.conjWirtingerDeriv (g j) z 1 =
        TauCeti.conjWirtingerDeriv (koszulPhi f j) z 1 +
          ∑ k : Fin n, TauCeti.conjWirtingerDeriv (fun w ↦ (b j k w - b k j w) * f k w) z 1 := by
      have hsum := TauCeti.conjWirtingerDeriv_fun_sum (s := Finset.univ)
        (fun k _ ↦ hterm_diff k)
      rw [hg_eq, hadd, hsum]
      simp
    rw [h1, conjWirtingerDeriv_koszulPhi hδ hf hlow j hzR]
    have hterm_eq : ∀ k : Fin n,
        TauCeti.conjWirtingerDeriv (fun w ↦ (b j k w - b k j w) * f k w) z 1 =
          koszulPhi f j z * (f k z * koszulDbarPhi f k z) -
            (f k z * koszulPhi f k z) * koszulDbarPhi f j z := fun k ↦ by
      have hdiff_sub : DifferentiableAt ℝ (fun w ↦ b j k w - b k j w) z :=
        (hb_at j k).sub (hb_at k j)
      rw [conjWirtingerDeriv_mul_apply_one hdiff_sub ((hf_at k).restrictScalars ℝ),
        (hf_at k).conjWirtingerDeriv_eq_zero]
      have hsub := TauCeti.conjWirtingerDeriv_sub (hb_at j k) (hb_at k j)
      have hsub_eq : (fun w ↦ b j k w - b k j w) = b j k - b k j := rfl
      have h2 : TauCeti.conjWirtingerDeriv (fun w ↦ b j k w - b k j w) z 1 =
          koszulG f j k z - koszulG f k j z := by
        rw [hsub_eq, hsub]
        change TauCeti.conjWirtingerDeriv (b j k) z 1 - TauCeti.conjWirtingerDeriv (b k j) z 1 = _
        rw [hb_dbar, hb_dbar]
      rw [h2, koszulG_eq_mul, koszulG_eq_mul]
      simp only [zero_apply, mul_zero, zero_add]
      ring
    simp_rw [hterm_eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_mul_koszulDbarPhi_eq_zero hδ hf hlow hzR, sum_mul_koszulPhi_eq_one hδ (hlow z hzR)]
    ring
  -- 3. Uniform norm bound via Poisson integral and radial `L¹` convergence
  have hg_bound : ∀ j : Fin n, ∀ z ∈ ball (0 : ℂ) 1,
      ‖g j z‖ ≤ δ⁻¹ + 2 * (n : ℝ) * wolffDualConst n δ := by
    intro j z hz
    set C_bd := δ⁻¹ + 2 * (n : ℝ) * wolffDualConst n δ
    have hcl_R : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := closedBall_subset_ball hR
    have hphi_cont : ContinuousOn (koszulPhi f j) (closedBall (0 : ℂ) 1) :=
      continuousOn_koszulPhi hδ hR hf hlow j
    let g_bdry : AddCircle (1 : ℝ) → ℂ := fun t ↦
      koszulPhi f j (AddCircle.toCircle t : ℂ) +
        ∑ k : Fin n, (ψ j k t - ψ k j t) * f k (AddCircle.toCircle t : ℂ)
    -- Pointwise a.e. bound `‖g_bdry t‖ ≤ C_bd`
    have hg_bdry_ae : ∀ᵐ t ∂μ, ‖g_bdry t‖ ≤ C_bd := by
      have hall : ∀ᵐ t ∂μ, ∀ k : Fin n,
          ‖ψ j k t‖ ≤ wolffDualConst n δ ∧ ‖ψ k j t‖ ≤ wolffDualConst n δ := by
        rw [ae_all_iff]
        intro k
        exact (hψ_ae j k).and (hψ_ae k j)
      filter_upwards [hall] with t ht
      have hζ_cl : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
      have hphi_le : ‖koszulPhi f j (AddCircle.toCircle t : ℂ)‖ ≤ δ⁻¹ :=
        norm_koszulPhi_le_inv_delta hδ j (hlow _ (hcl_R hζ_cl))
      have hsum_le : ‖∑ k : Fin n, (ψ j k t - ψ k j t) * f k (AddCircle.toCircle t : ℂ)‖ ≤
          2 * (n : ℝ) * wolffDualConst n δ := by
        calc ‖∑ k : Fin n, (ψ j k t - ψ k j t) * f k (AddCircle.toCircle t : ℂ)‖
            ≤ ∑ k : Fin n, ‖(ψ j k t - ψ k j t) * f k (AddCircle.toCircle t : ℂ)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k : Fin n, (2 * wolffDualConst n δ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul]
              have hdiff : ‖ψ j k t - ψ k j t‖ ≤ 2 * wolffDualConst n δ :=
                (norm_sub_le _ _).trans (by linarith [(ht k).1, (ht k).2])
              have hfk1 : ‖f k (AddCircle.toCircle t : ℂ)‖ ≤ 1 := hbound k _ hζ_cl
              calc ‖ψ j k t - ψ k j t‖ * ‖f k (AddCircle.toCircle t : ℂ)‖
                  ≤ (2 * wolffDualConst n δ) * 1 :=
                    mul_le_mul hdiff hfk1 (norm_nonneg _) (by
                      have := wolffDualConst_nonneg n hδ; linarith)
                _ = 2 * wolffDualConst n δ := mul_one _
          _ = 2 * (n : ℝ) * wolffDualConst n δ := by simp; ring
      exact (norm_add_le _ _).trans (add_le_add hphi_le hsum_le)
    have hg_bdry_meas : AEStronglyMeasurable g_bdry μ := by
      have hc1 : Continuous fun t : AddCircle (1 : ℝ) ↦
          koszulPhi f j (AddCircle.toCircle t : ℂ) :=
        hphi_cont.comp_continuous
          (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
          fun t ↦ by simp
      refine hc1.aestronglyMeasurable.add (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ ?_)
      have hcfk : Continuous fun t : AddCircle (1 : ℝ) ↦ f k (AddCircle.toCircle t : ℂ) :=
        ((hf k).continuousOn.mono hcl_R).comp_continuous
          (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
          fun t ↦ by simp
      exact ((Lp.aestronglyMeasurable (ψ j k)).sub (Lp.aestronglyMeasurable (ψ k j))).mul
        hcfk.aestronglyMeasurable
    have hint_g_bdry : Integrable g_bdry μ :=
      (integrable_const C_bd).mono' hg_bdry_meas hg_bdry_ae
    -- `L¹` radial convergence `∫ t, ‖g j (r ζ) - g_bdry t‖ ∂μ → 0`
    have hg_L1 : Tendsto (fun r : ℝ ↦ ∫ t : AddCircle (1 : ℝ),
          ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ)
        (𝓝[<] 1) (𝓝 0) := by
      have hphi_lim := tendsto_integral_norm_radial_sub_zero hphi_cont
      have hf_lim : ∀ k : Fin n, Tendsto (fun r : ℝ ↦ ∫ t : AddCircle (1 : ℝ),
            ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f k (AddCircle.toCircle t : ℂ)‖ ∂μ)
          (𝓝[<] 1) (𝓝 0) := fun k ↦
        tendsto_integral_norm_radial_sub_zero ((hf k).continuousOn.mono hcl_R)
      let R_rhs : ℝ → ℝ := fun r ↦
        (∫ t, ‖koszulPhi f j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            koszulPhi f j (AddCircle.toCircle t : ℂ)‖ ∂μ) +
        ∑ k : Fin n,
          ((∫ t, ‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ ∂μ) +
           (∫ t, ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖ ∂μ) +
           (2 * wolffDualConst n δ) *
             ∫ t, ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
               f k (AddCircle.toCircle t : ℂ)‖ ∂μ)
      have hR_lim : Tendsto R_rhs (𝓝[<] 1) (𝓝 0) := by
        have hsum_lim : Tendsto (fun r : ℝ ↦ ∑ k : Fin n,
            ((∫ t, ‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ ∂μ) +
             (∫ t, ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖ ∂μ) +
             (2 * wolffDualConst n δ) *
               ∫ t, ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
                 f k (AddCircle.toCircle t : ℂ)‖ ∂μ)) (𝓝[<] 1) (𝓝 0) := by
          have h0 : (0 : ℝ) = ∑ _k : Fin n, (0 : ℝ) := by simp
          rw [h0]
          refine tendsto_finsetSum _ fun k _ ↦ ?_
          have ht := ((hbh_lim j k).add (hbh_lim k j)).add
            ((hf_lim k).const_mul (2 * wolffDualConst n δ))
          simpa [b] using ht
        simpa using hphi_lim.add hsum_lim
      refine squeeze_zero' (Eventually.of_forall fun r ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        ?_ hR_lim
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hmem_ball : ∀ t : AddCircle (1 : ℝ),
          (r : ℂ) * (AddCircle.toCircle t : ℂ) ∈ ball (0 : ℂ) 1 := fun t ↦ by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Circle.norm_coe, mul_one]
        exact hr.2
      have hcont_g : Continuous fun t : AddCircle (1 : ℝ) ↦
          g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
        (hg_hol j).continuousOn.comp_continuous
          (continuous_const.mul
            (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1))))
          hmem_ball
      have hint_lhs : Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖) μ :=
        ((hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
          hint_g_bdry).norm
      have hint_phi : Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖koszulPhi f j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
            koszulPhi f j (AddCircle.toCircle t : ℂ)‖) μ := by
        have hc1 : Continuous fun t : AddCircle (1 : ℝ) ↦
            koszulPhi f j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
          hphi_cont.comp_continuous (continuous_const.mul (continuous_subtypeVal.comp
            (AddCircle.continuous_toCircle (T := 1)))) fun t ↦ ball_subset_closedBall (hmem_ball t)
        have hc2 : Continuous fun t : AddCircle (1 : ℝ) ↦
            koszulPhi f j (AddCircle.toCircle t : ℂ) :=
          hphi_cont.comp_continuous
            (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
            fun t ↦ by simp
        exact (hc1.sub hc2).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : ∀ i l : Fin n, Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖b i l ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ i l t‖) μ := fun i l ↦ by
        have hcb : Continuous fun t : AddCircle (1 : ℝ) ↦
            b i l ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
          ((ha_cd i l).continuous.continuousOn.sub (hh_diff i l).continuousOn).comp_continuous
            (continuous_const.mul (continuous_subtypeVal.comp
              (AddCircle.continuous_toCircle (T := 1)))) hmem_ball
        exact ((hcb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
          ((Lp.memLp (ψ i l)).integrable le_top)).norm
      have hint_f : ∀ k : Fin n, Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f k (AddCircle.toCircle t : ℂ)‖) μ :=
        fun k ↦ by
          have hc1 : Continuous fun t : AddCircle (1 : ℝ) ↦
              f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
            ((hf k).continuousOn.mono hcl_R).comp_continuous (continuous_const.mul
              (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1))))
              fun t ↦ ball_subset_closedBall (hmem_ball t)
          have hc2 : Continuous fun t : AddCircle (1 : ℝ) ↦ f k (AddCircle.toCircle t : ℂ) :=
            ((hf k).continuousOn.mono hcl_R).comp_continuous
              (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
              fun t ↦ by simp
          exact (hc1.sub hc2).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      have hR_eq : R_rhs r = ∫ t : AddCircle (1 : ℝ),
          (‖koszulPhi f j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              koszulPhi f j (AddCircle.toCircle t : ℂ)‖ +
           ∑ k : Fin n,
             (‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ +
              ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖ +
              (2 * wolffDualConst n δ) *
                ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
                  f k (AddCircle.toCircle t : ℂ)‖)) ∂μ := by
        have hint_sum : ∀ k ∈ (Finset.univ : Finset (Fin n)),
            Integrable (fun t : AddCircle (1 : ℝ) ↦
              ‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ +
              ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖ +
              (2 * wolffDualConst n δ) *
                ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - f k (AddCircle.toCircle t : ℂ)‖) μ :=
          fun k _ ↦ ((hint_b j k).add (hint_b k j)).add ((hint_f k).const_mul _)
        dsimp only [R_rhs]
        rw [integral_add hint_phi (integrable_finsetSum _ hint_sum),
          integral_finsetSum _ hint_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h12 : Integrable (fun t : AddCircle (1 : ℝ) ↦
            ‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ +
            ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖) μ :=
          (hint_b j k).add (hint_b k j)
        rw [integral_add h12 ((hint_f k).const_mul _),
          integral_add (hint_b j k) (hint_b k j), integral_const_mul]
      rw [hR_eq]
      have hint_rhs : Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖koszulPhi f j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
              koszulPhi f j (AddCircle.toCircle t : ℂ)‖ +
           ∑ k : Fin n,
             (‖b j k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ j k t‖ +
              ‖b k j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - ψ k j t‖ +
              (2 * wolffDualConst n δ) *
                ‖f k ((r : ℂ) * (AddCircle.toCircle t : ℂ)) -
                  f k (AddCircle.toCircle t : ℂ)‖)) μ :=
        hint_phi.add (integrable_finsetSum _ fun k _ ↦
          ((hint_b j k).add (hint_b k j)).add ((hint_f k).const_mul _))
      refine integral_mono_ae hint_lhs hint_rhs ?_
      have hall : ∀ᵐ t ∂μ, ∀ k : Fin n,
          ‖ψ j k t‖ ≤ wolffDualConst n δ ∧ ‖ψ k j t‖ ≤ wolffDualConst n δ := by
        rw [ae_all_iff]; intro k; exact (hψ_ae j k).and (hψ_ae k j)
      filter_upwards [hall] with t ht
      set w := (r : ℂ) * (AddCircle.toCircle t : ℂ)
      set ζ := (AddCircle.toCircle t : ℂ)
      have hsplit : g j w - g_bdry t = (koszulPhi f j w - koszulPhi f j ζ) +
          ∑ k : Fin n, (((b j k w - ψ j k t) - (b k j w - ψ k j t)) * f k w +
            (ψ j k t - ψ k j t) * (f k w - f k ζ)) := by
        simp only [g, g_bdry]
        rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)))
      have hfk_w : ‖f k w‖ ≤ 1 := hbound k w (ball_subset_closedBall (hmem_ball t))
      have hψ_diff : ‖ψ j k t - ψ k j t‖ ≤ 2 * wolffDualConst n δ :=
        (norm_sub_le _ _).trans (by linarith [(ht k).1, (ht k).2])
      calc ‖((b j k w - ψ j k t) - (b k j w - ψ k j t)) * f k w +
              (ψ j k t - ψ k j t) * (f k w - f k ζ)‖
          ≤ ‖(b j k w - ψ j k t) - (b k j w - ψ k j t)‖ * ‖f k w‖ +
              ‖ψ j k t - ψ k j t‖ * ‖f k w - f k ζ‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ (‖b j k w - ψ j k t‖ + ‖b k j w - ψ k j t‖) * 1 +
              (2 * wolffDualConst n δ) * ‖f k w - f k ζ‖ :=
            add_le_add
              (mul_le_mul (norm_sub_le _ _) hfk_w (norm_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_right hψ_diff (norm_nonneg _))
        _ = ‖b j k w - ψ j k t‖ + ‖b k j w - ψ k j t‖ +
              (2 * wolffDualConst n δ) * ‖f k w - f k ζ‖ := by ring
    -- Poisson integral bound for `g j (r * z)` and limit `r → 1⁻`
    have hK_cont : Continuous fun t : AddCircle (1 : ℝ) ↦
        poissonKernel 0 z (AddCircle.toCircle t : ℂ) := by
      have hK : ContinuousOn (poissonKernel 0 z) (sphere (0 : ℂ) |(1 : ℝ)|) :=
        TauCeti.continuousOn_poissonKernel
          (Set.disjoint_right.mp (by simpa [abs_one] using sphere_disjoint_ball) hz)
      exact hK.comp_continuous
        (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1)))
        fun t ↦ by simp [abs_one]
    have hK_nn : ∀ t : AddCircle (1 : ℝ), 0 ≤ poissonKernel 0 z (AddCircle.toCircle t : ℂ) :=
      fun t ↦ TauCeti.poissonKernel_nonneg (by
        simp only [sub_zero, Circle.norm_coe]
        exact (mem_ball_zero_iff.mp hz).le)
    have hK_le : ∀ t : AddCircle (1 : ℝ),
        poissonKernel 0 z (AddCircle.toCircle t : ℂ) ≤ 2 / (1 - ‖z‖) := fun t ↦ by
      rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe, one_pow]
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hdist : 1 - ‖z‖ ≤ ‖(AddCircle.toCircle t : ℂ) - z‖ := by
        have htri := norm_sub_norm_le (AddCircle.toCircle t : ℂ) z
        rw [Circle.norm_coe] at htri; linarith
      have h1mz : 0 < 1 - ‖z‖ := by linarith
      have hdist_pos : 0 < ‖(AddCircle.toCircle t : ℂ) - z‖ := lt_of_lt_of_le h1mz hdist
      have hsq : (1 - ‖z‖) ^ 2 ≤ ‖(AddCircle.toCircle t : ℂ) - z‖ ^ 2 :=
        pow_le_pow_left₀ h1mz.le hdist 2
      have hnum : 1 - ‖z‖ ^ 2 ≤ 2 * (1 - ‖z‖) := by nlinarith [norm_nonneg z]
      rw [div_le_div_iff₀ (sq_pos_of_pos hdist_pos) h1mz]
      nlinarith
    have hK_int1 : (∫ t : AddCircle (1 : ℝ), poissonKernel 0 z (AddCircle.toCircle t : ℂ) ∂μ) =
        1 := by
      have h1 := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1) (poissonKernel 0 z) 0 1
      simp only [Complex.ofReal_one, one_mul, add_zero] at h1
      rw [h1]
      have h2 := TauCeti.planarPoissonIntegral_const (c := (0 : ℂ)) (R := 1)
        (by simpa [abs_one] using hz) (1 : ℝ)
      rw [TauCeti.planarPoissonIntegral_def] at h2
      have hfun : (poissonKernel (0 : ℂ) z • fun _ : ℂ ↦ (1 : ℝ)) = poissonKernel 0 z := by
        funext w; simp
      rwa [hfun] at h2
    have hbdry_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
        poissonKernel 0 z (AddCircle.toCircle t : ℂ) • g_bdry t) μ := by
      refine (integrable_const ((2 / (1 - ‖z‖)) * C_bd)).mono'
        (hK_cont.aestronglyMeasurable.smul hg_bdry_meas) ?_
      filter_upwards [hg_bdry_ae] with t ht
      rw [norm_smul, Real.norm_of_nonneg (hK_nn t)]
      exact mul_le_mul (hK_le t) ht (norm_nonneg _) (by
        have := mem_ball_zero_iff.mp hz; positivity)
    have hrad_le : ∀ᶠ r : ℝ in 𝓝[<] 1,
        ‖g j ((r : ℂ) * z)‖ ≤ C_bd + (2 / (1 - ‖z‖)) *
          ∫ t : AddCircle (1 : ℝ),
            ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      have hr_inv : 1 < r⁻¹ := one_lt_inv_iff₀.mpr hr
      have hg_dil : DifferentiableOn ℂ (fun w ↦ g j ((r : ℂ) * w)) (ball (0 : ℂ) r⁻¹) := by
        refine (hg_hol j).comp (differentiableOn_const (r : ℂ) |>.mul differentiableOn_id) ?_
        intro w hw
        rw [mem_ball_zero_iff] at hw ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        have hmul := mul_lt_mul_of_pos_left hw hr.1
        rwa [mul_inv_cancel₀ hr.1.ne'] at hmul
      have hpois := holomorphic_eq_circleAverage_poissonKernel_smul hr_inv hg_dil hz
      have hhaar := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
        (fun ζ ↦ poissonKernel 0 z ζ • g j ((r : ℂ) * ζ)) 0 1
      simp only [Complex.ofReal_one, one_mul, add_zero] at hhaar
      rw [hpois, ← hhaar]
      have hcont_gr : Continuous fun t : AddCircle (1 : ℝ) ↦
          g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) :=
        (hg_hol j).continuousOn.comp_continuous
          (continuous_const.mul
            (continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1))))
          fun t ↦ by
            rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
              Circle.norm_coe, mul_one]
            exact hr.2
      have hgr_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
          poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
            g j ((r : ℂ) * (AddCircle.toCircle t : ℂ))) μ :=
        (hK_cont.smul hcont_gr).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hdiff_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
          ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖) μ :=
        ((hcont_gr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).sub
          hint_g_bdry).norm
      have hsub_int : Integrable (fun t : AddCircle (1 : ℝ) ↦
          poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
            (g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t)) μ :=
        (hgr_int.sub hbdry_int).congr (Eventually.of_forall fun t ↦ (smul_sub _ _ _).symm)
      have hsplit_int : (∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
            g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) ∂μ) =
          (∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) • g_bdry t ∂μ) +
          (∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
            (g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t) ∂μ) := by
        rw [← integral_add hbdry_int hsub_int]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [← smul_add, add_sub_cancel]
      rw [hsplit_int]
      have hterm1 : ‖∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) • g_bdry t ∂μ‖ ≤ C_bd := by
        calc ‖∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) • g_bdry t ∂μ‖
            ≤ ∫ t, ‖poissonKernel 0 z (AddCircle.toCircle t : ℂ) • g_bdry t‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) * C_bd ∂μ := by
              refine integral_mono_ae hbdry_int.norm
                ((hK_cont.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _)).mul_const C_bd) ?_
              filter_upwards [hg_bdry_ae] with t ht
              rw [norm_smul, Real.norm_of_nonneg (hK_nn t)]
              exact mul_le_mul_of_nonneg_left ht (hK_nn t)
          _ = C_bd := by rw [integral_mul_const, hK_int1, one_mul]
      have hterm2 : ‖∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
            (g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t) ∂μ‖ ≤
          (2 / (1 - ‖z‖)) *
            ∫ t, ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ := by
        calc ‖∫ t, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
                (g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t) ∂μ‖
            ≤ ∫ t, ‖poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
                (g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t)‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ t, (2 / (1 - ‖z‖)) *
                ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ := by
              refine integral_mono hsub_int.norm (hdiff_int.const_mul _) fun t ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hK_nn t)]
              exact mul_le_mul_of_nonneg_right (hK_le t) (norm_nonneg _)
          _ = (2 / (1 - ‖z‖)) *
                ∫ t, ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ :=
              integral_const_mul _ _
      exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
    have hlhs_lim : Tendsto (fun r : ℝ ↦ ‖g j ((r : ℂ) * z)‖) (𝓝[<] 1) (𝓝 ‖g j z‖) := by
      have harg : Tendsto (fun r : ℝ ↦ (r : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
        have hc : Continuous fun r : ℝ ↦ (r : ℂ) * z := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      exact (((hg_hol j).continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp
        harg).norm
    have hrhs_lim : Tendsto (fun r : ℝ ↦ C_bd + (2 / (1 - ‖z‖)) *
          ∫ t : AddCircle (1 : ℝ),
            ‖g j ((r : ℂ) * (AddCircle.toCircle t : ℂ)) - g_bdry t‖ ∂μ)
        (𝓝[<] 1) (𝓝 C_bd) := by
      simpa using (tendsto_const_nhds.add (hg_L1.const_mul (2 / (1 - ‖z‖))))
    exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hrad_le
  exact ⟨g, hg_hol, hg_bound, hbezout⟩

/-! ### Section 3: Normal-family reduction via Montel's theorem -/

/-- **Carleson's corona theorem on the open unit disc**, proved via Wolff's `H¹₀`-duality method
and normal-family approximation (`TauCeti.montel`). -/
public theorem carleson_corona_ball_proved {n : ℕ} (_hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : Fin n → ℂ → ℂ, IsCoronaTupleOn (Metric.ball (0 : ℂ) 1) δ f →
        HasCoronaBezoutSolutionOn (Metric.ball (0 : ℂ) 1) C f := by
  let C : ℝ := δ⁻¹ + 2 * (n : ℝ) * wolffDualConst n δ
  have hC0 : 0 ≤ C := by
    have := wolffDualConst_nonneg n hδ
    positivity
  refine ⟨C, hC0, fun f hf ↦ ?_⟩
  rcases isCoronaTupleOn_iff.mp hf with ⟨_, _, hf_hol, hf_le1, hf_low⟩
  -- For each `m : ℕ`, solve the smooth dilated corona problem for `r m = 1 - 1 / (m + 2)`
  let r : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 2)
  have hr_mem : ∀ m : ℕ, r m ∈ Ioo (0 : ℝ) 1 := fun m ↦ by
    have hm : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have h1 : 0 < 1 / ((m : ℝ) + 2) := by positivity
    have h2 : 1 / ((m : ℝ) + 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    exact ⟨by simp only [r]; linarith, by simp only [r]; linarith⟩
  have hsol_m : ∀ m : ℕ, ∃ G : ℂ → (Fin n → ℂ),
      DifferentiableOn ℂ G (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ C) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ∑ j : Fin n, f j ((r m : ℂ) * z) * G z j = 1) := by
    intro m
    have hr0 := (hr_mem m).1
    have hr1 := (hr_mem m).2
    have hR : 1 < (r m)⁻¹ := one_lt_inv_iff₀.mpr ⟨hr0, hr1⟩
    let fm : Fin n → ℂ → ℂ := fun j z ↦ f j ((r m : ℂ) * z)
    have hfm_maps : MapsTo (fun z : ℂ ↦ (r m : ℂ) * z) (ball (0 : ℂ) (r m)⁻¹) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hmul := mul_lt_mul_of_pos_left hz hr0
      rwa [mul_inv_cancel₀ hr0.ne'] at hmul
    have hfm_hol : ∀ j, DifferentiableOn ℂ (fm j) (ball (0 : ℂ) (r m)⁻¹) := fun j ↦
      (hf_hol j).1.comp (differentiableOn_const (r m : ℂ) |>.mul differentiableOn_id) hfm_maps
    have hfm_bd : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, ‖fm j z‖ ≤ 1 := fun j z hz ↦
      hf_le1 j _ (hfm_maps (closedBall_subset_ball hR hz))
    have hfm_low : ∀ z ∈ ball (0 : ℂ) (r m)⁻¹, ∃ j, δ ≤ ‖fm j z‖ := fun z hz ↦
      hf_low _ (hfm_maps hz)
    obtain ⟨gm, hgm_hol, hgm_bd, hgm_sum⟩ :=
      exists_corona_solution_smooth hδ hR hfm_hol hfm_bd hfm_low
    refine ⟨fun z j ↦ gm j z, ?_, ?_, hgm_sum⟩
    · intro z hz
      exact differentiableWithinAt_pi.mpr fun j ↦ hgm_hol j z hz
    · intro z hz
      exact (pi_norm_le_iff_of_nonneg hC0).mpr fun j ↦ hgm_bd j z hz
  choose G hG_hol hG_bd hG_sum using hsol_m
  -- Extract a locally uniformly convergent holomorphic subsequence via `TauCeti.montel`
  obtain ⟨φ, G_lim, hφ_mono, hG_lim_hol, hG_lim_unif⟩ :=
    TauCeti.montel isOpen_ball hG_hol (TauCeti.isLocallyBoundedOn_of_forall_norm_le hG_bd)
  have hG_lim_bd : ∀ j : Fin n, ∀ z ∈ ball (0 : ℂ) 1, ‖G_lim z j‖ ≤ C := fun j z hz ↦ by
    have hpt : Tendsto (fun m ↦ G (φ m) z) atTop (𝓝 (G_lim z)) :=
      hG_lim_unif.tendsto_at hz
    have hpt_j : Tendsto (fun m ↦ ‖G (φ m) z j‖) atTop (𝓝 ‖G_lim z j‖) :=
      ((continuous_apply j).tendsto (G_lim z) |>.comp hpt).norm
    exact le_of_tendsto hpt_j (Eventually.of_forall fun m ↦
      (norm_le_pi_norm (G (φ m) z) j).trans (hG_bd (φ m) z hz))
  refine ⟨hC0, fun j z ↦ G_lim z j, ?_, hG_lim_bd, ?_⟩
  · intro j
    exact ⟨fun z hz ↦ (differentiableWithinAt_pi.mp (hG_lim_hol z hz)) j, C, hC0, hG_lim_bd j⟩
  · intro z hz
    have hr_lim : Tendsto (fun m : ℕ ↦ r (φ m)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Nat.cast_add, one_div] using
          (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
      have h1 : Tendsto r atTop (𝓝 1) := by
        simpa [r] using tendsto_const_nhds.sub hdiv
      exact h1.comp hφ_mono.tendsto_atTop
    have harg : Tendsto (fun m ↦ (r (φ m) : ℂ) * z) atTop (𝓝 z) := by
      have h := (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const z
      simpa using h
    have hpt : Tendsto (fun m ↦ G (φ m) z) atTop (𝓝 (G_lim z)) :=
      hG_lim_unif.tendsto_at hz
    have hsum_lim : Tendsto (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * G (φ m) z j)
        atTop (𝓝 (∑ j : Fin n, f j z * G_lim z j)) := by
      refine tendsto_finsetSum _ fun j _ ↦ ?_
      have hfj_lim : Tendsto (fun m ↦ f j ((r (φ m) : ℂ) * z)) atTop (𝓝 (f j z)) :=
        ((hf_hol j).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp harg
      have hGj_lim : Tendsto (fun m ↦ G (φ m) z j) atTop (𝓝 (G_lim z j)) :=
        (continuous_apply j).tendsto (G_lim z) |>.comp hpt
      exact hfj_lim.mul hGj_lim
    have hconst : (fun m ↦ ∑ j : Fin n, f j ((r (φ m) : ℂ) * z) * G (φ m) z j) = fun _ ↦ 1 :=
      funext fun m ↦ hG_sum (φ m) z hz
    rw [hconst] at hsum_lim
    exact tendsto_nhds_unique hsum_lim tendsto_const_nhds

end Complex
