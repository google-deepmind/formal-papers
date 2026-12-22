module

public import PaperLib.Analysis.Fourier.CircleExtension.Expansion

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Fatou Approximation with Spectral Deficit and the Sharp Circle Extension Conjecture

This module passes from finite trigonometric polynomials to general functions in
$L^2(\mathrm{AddCircle}(2\pi))$ via symmetric Fourier partial sums and Fatou's lemma, preserving
quantitative off-zero spectral deficits, characterizing constant extremizers, and stating the
canonical sharp circle Fourier extension conjecture under standard Lean axioms:

1. **Symmetric partial-sum convergence**: `circleFourierExt_tendsto_of_memLp_two` proves both $L^2$
   norm convergence and pointwise convergence of `circleFourierExt` along symmetric partial sums
   `Finset.Icc (-N) N`.
2. **Fatou upgrade with spectral deficit and extremizers**:
   `integral_norm_pow_six_circleFourierExt_le_of_trigPoly_deficit` upgrades trigonometric-polynomial
   $L^6$ bounds with off-zero $\ell^6$ deficit to all $f \in L^2(\mathbb{S}^1)$ with spectrum in
   `A`, and `fourierCoeff_eq_zero_of_circleFourierExt_eq_of_deficit`,
   `ae_eq_const_of_fourierCoeff_eq_zero`, and
   `integral_norm_pow_six_circleFourierExt_eq_of_fourierCoeff_eq_zero` characterize constant
   extremizers.
3. **Canonical sharp circle Fourier extension conjecture**:
   `SharpCircleFourierExtensionConjecture`, its constant-function attainment witness
   `circleFourierExt_const_eq_sharp_bound`, and its ratio formulation
   `sharpCircleFourierExtensionConjecture_iff_ratio`.

## Main declarations

* `MeasureTheory.circleFourierExt_tendsto_of_memLp_two`,
  `MeasureTheory.integral_norm_pow_six_circleFourierExt_le_of_trigPoly_deficit`,
  `MeasureTheory.fourierCoeff_eq_zero_of_circleFourierExt_eq_of_deficit`,
  `MeasureTheory.ae_eq_const_of_fourierCoeff_eq_zero`,
  `MeasureTheory.integral_norm_pow_six_circleFourierExt_eq_of_fourierCoeff_eq_zero`.
* `MeasureTheory.SharpCircleFourierExtensionConjecture`,
  `MeasureTheory.sharpCircleFourierExtensionConjecture_def`,
  `MeasureTheory.sharpCircleFourierExtensionConjecture_iff`,
  `MeasureTheory.circleFourierExt_const_eq_sharp_bound`,
  `MeasureTheory.sharpCircleFourierExtensionConjecture_iff_ratio`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real ENNReal InnerProductSpace ComplexConjugate

namespace MeasureTheory

local instance instFactTwoPiPosCircleExtFatou : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma integral_volume_eq_two_pi_mul_haar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : AddCircle (2 * π) → E) :
    (∫ w : AddCircle (2 * π), f w) =
      (2 * π : ℝ) • ∫ w : AddCircle (2 * π), f w ∂AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure,
    ENNReal.toReal_ofReal Real.two_pi_pos.le]

/-! ### Section 1: $L^2(\mathbb{S}^1) \to L^6(\mathbb{R}^2)$ Fatou approximation with deficit -/

private lemma tendsto_Icc_finset_atTop :
    Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  refine fun S ↦ ⟨S.sup Int.natAbs, fun N hN k hk ↦ Finset.mem_Icc.mpr (abs_le.mp ?_)⟩
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr ((Finset.le_sup (f := Int.natAbs) hk).trans hN)

private lemma partialSum_Lp_ae_eq {f : AddCircle (2 * π) → ℂ}
    (hhaar : MemLp f 2 AddCircle.haarAddCircle) (S : Finset ℤ) :
    ((∑ k ∈ S, AddCircle.fourierCoeff (hhaar.toLp : AddCircle (2 * π) → ℂ) k •
        AddCircle.fourierLp (T := 2 * π) 2 k :
        Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π))) :
        AddCircle (2 * π) → ℂ) =ᵐ[AddCircle.haarAddCircle]
      circleTrigPoly S (AddCircle.fourierCoeff f) := by
  let F := hhaar.toLp
  have hcoeff : ∀ k : ℤ,
      AddCircle.fourierCoeff (F : AddCircle (2 * π) → ℂ) k = AddCircle.fourierCoeff f k :=
    fun k ↦ congrFun (AddCircle.fourierCoeff_congr_ae hhaar.coeFn_toLp) k
  have hfin_ae : ∀ᵐ w ∂AddCircle.haarAddCircle, ∀ k ∈ S,
      ((AddCircle.fourierCoeff (F : AddCircle (2 * π) → ℂ) k •
          AddCircle.fourierLp (T := 2 * π) 2 k :
          Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π))) : AddCircle (2 * π) → ℂ) w =
        AddCircle.fourierCoeff f k * AddCircle.fourier (T := 2 * π) k w :=
    (ae_ball_iff S.countable_toSet).mpr fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (AddCircle.fourierCoeff (F : AddCircle (2 * π) → ℂ) k)
          (AddCircle.fourierLp (T := 2 * π) 2 k), AddCircle.coeFn_fourierLp (T := 2 * π) 2 k]
        with w h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, hcoeff k]
  filter_upwards [Lp.coeFn_finsetSum S
      (fun k ↦ AddCircle.fourierCoeff (F : AddCircle (2 * π) → ℂ) k •
        AddCircle.fourierLp (T := 2 * π) 2 k),
      hfin_ae] with w hw1 hw2
  rw [hw1, Finset.sum_apply, circleTrigPoly_apply]; exact Finset.sum_congr rfl fun k hk ↦ hw2 k hk

private lemma integral_norm_sq_sub_partialSum_tendsto {f : AddCircle (2 * π) → ℂ}
    (hf : MemLp f 2 volume) :
    Tendsto (fun N : ℕ ↦ ∫ w : AddCircle (2 * π),
        ‖f w - circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (AddCircle.fourierCoeff f) w‖ ^ 2)
      atTop (𝓝 0) := by
  have hhaar : MemLp f 2 AddCircle.haarAddCircle := hf.haarAddCircle
  let F : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) := hhaar.toLp
  have hsub : Tendsto (fun N : ℕ ↦ F - ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      AddCircle.fourierCoeff F k • AddCircle.fourierLp (T := 2 * π) 2 k) atTop (𝓝 (F - F)) :=
    tendsto_const_nhds.sub ((AddCircle.hasSum_fourier_series_L2 F).comp tendsto_Icc_finset_atTop)
  rw [sub_self] at hsub
  refine (by simpa [norm_zero] using ((hsub.norm).pow 2).const_mul (2 * π) :
      Tendsto (fun N : ℕ ↦ 2 * π * ‖F - ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        AddCircle.fourierCoeff F k • AddCircle.fourierLp (T := 2 * π) 2 k‖ ^ 2)
        atTop (𝓝 0)).congr fun N ↦ ?_
  let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let G : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * π)) :=
    ∑ k ∈ S, AddCircle.fourierCoeff F k • AddCircle.fourierLp (T := 2 * π) 2 k
  have hre := congrArg (RCLike.re (K := ℂ)) (L2.inner_def (F - G) (F - G))
  rw [← integral_re (L2.integrable_inner (F - G) (F - G))] at hre
  simp only [← norm_sq_eq_re_inner] at hre
  rw [integral_volume_eq_two_pi_mul_haar, smul_eq_mul, hre]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub F G, hhaar.coeFn_toLp, partialSum_Lp_ae_eq hhaar S]
    with w hsub hF hG
  rw [hsub, Pi.sub_apply, hF, hG]

/-- **Convergence of symmetric Fourier partial sums** for any `f ∈ L²(AddCircle (2 * π))`:
both the $L^2(\mathbb{S}^1)$ norms squared and the pointwise circle Fourier extensions converge
to those of `f`. -/
theorem circleFourierExt_tendsto_of_memLp_two {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun N : ℕ ↦ ∫ w : AddCircle (2 * π),
        ‖circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) (AddCircle.fourierCoeff f) w‖ ^ 2)
      atTop (𝓝 (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2)) ∧
    ∀ x : EuclideanSpace ℝ (Fin 2), Tendsto (fun N : ℕ ↦ circleFourierExt
        (circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) (AddCircle.fourierCoeff f)) x)
      atTop (𝓝 (circleFourierExt f x)) := by
  have hhaar : MemLp f 2 AddCircle.haarAddCircle := hf.haarAddCircle
  constructor
  · have hsum : HasSum (fun k : ℤ ↦ ‖AddCircle.fourierCoeff f k‖ ^ 2)
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 ∂AddCircle.haarAddCircle) := by
      have hint : (∫ w : AddCircle (2 * π), ‖(hhaar.toLp : AddCircle (2 * π) → ℂ) w‖ ^ 2
            ∂AddCircle.haarAddCircle) =
          ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 ∂AddCircle.haarAddCircle :=
        integral_congr_ae (by filter_upwards [hhaar.coeFn_toLp] with w hw; rw [hw])
      simpa only [AddCircle.fourierCoeff_congr_ae hhaar.coeFn_toLp, hint] using
        AddCircle.hasSum_sq_fourierCoeff hhaar.toLp
    rw [integral_volume_eq_two_pi_mul_haar, smul_eq_mul]
    exact ((hsum.comp tendsto_Icc_finset_atTop).const_mul (2 * π)).congr fun N ↦
      (integral_norm_sq_circleTrigPoly _ _).symm
  · intro x
    have hsqrt : Tendsto (fun N : ℕ ↦ √(2 * π) * √(∫ w : AddCircle (2 * π),
        ‖f w - circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ))
          (AddCircle.fourierCoeff f) w‖ ^ 2))
        atTop (𝓝 0) := by
      simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0 |>.comp
        (integral_norm_sq_sub_partialSum_tendsto hf)).const_mul √(2 * π)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) hsqrt
    let fN := circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) (AddCircle.fourierCoeff f)
    have hadd := circleFourierExt_add (f := f - fN) (g := fN)
      ((hf.integrable one_le_two).sub (integrable_circleTrigPoly _ _))
      (integrable_circleTrigPoly _ _) x
    rw [sub_add_cancel f fN] at hadd
    rw [show circleFourierExt fN x - circleFourierExt f x = -(circleFourierExt (f - fN) x) by
      linear_combination -hadd, norm_neg]
    exact norm_circleFourierExt_le (hf.sub (memLp_two_circleTrigPoly _ _)) x

private lemma lintegral_circleFourierExt_le_of_eventually
    {f : AddCircle (2 * π) → ℂ} {S : ℕ → Finset ℤ} {C d : ℝ} (hd : 0 ≤ d)
    (hext : ∀ x : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun N ↦ circleFourierExt (circleTrigPoly (S N) (AddCircle.fourierCoeff f)) x)
        atTop (𝓝 (circleFourierExt f x)))
    (hL2 : Tendsto (fun N ↦ ∫ w : AddCircle (2 * π),
        ‖circleTrigPoly (S N) (AddCircle.fourierCoeff f) w‖ ^ 2)
      atTop (𝓝 (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2)))
    (hev : ∀ᶠ N in atTop,
      (∫ x : EuclideanSpace ℝ (Fin 2),
        ‖circleFourierExt (circleTrigPoly (S N) (AddCircle.fourierCoeff f)) x‖ ^ 6) + d ≤
        C * (∫ w : AddCircle (2 * π),
          ‖circleTrigPoly (S N) (AddCircle.fourierCoeff f) w‖ ^ 2) ^ 3) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖circleFourierExt f x‖ ^ 6)) +
        ENNReal.ofReal d ≤ ENNReal.ofReal (C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) := by
  let F : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun N x ↦
    ENNReal.ofReal (‖circleFourierExt (circleTrigPoly (S N) (AddCircle.fourierCoeff f)) x‖ ^ 6)
  have hfatou : (∫⁻ x, ENNReal.ofReal (‖circleFourierExt f x‖ ^ 6)) ≤
      liminf (fun N ↦ ∫⁻ x, F N x) atTop := by
    simp_rw [show ∀ x, ENNReal.ofReal (‖circleFourierExt f x‖ ^ 6) = liminf (fun N ↦ F N x) atTop
      from fun x ↦ ((ENNReal.continuous_ofReal.tendsto _).comp
        (((hext x).norm).pow 6)).liminf_eq.symm]
    exact lintegral_liminf_le fun N ↦ ENNReal.measurable_ofReal.comp
      (((continuous_circleFourierExt (integrable_circleTrigPoly _ _)).norm.pow 6).measurable)
  have hlim_rhs : Tendsto (fun N ↦ ENNReal.ofReal
      (C * (∫ w : AddCircle (2 * π),
        ‖circleTrigPoly (S N) (AddCircle.fourierCoeff f) w‖ ^ 2) ^ 3 - d))
      atTop (𝓝 (ENNReal.ofReal (C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 - d))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (((hL2.pow 3).const_mul C).sub tendsto_const_nhds)
  have hle_ev : ∀ᶠ N in atTop, (∫⁻ x, F N x) ≤ ENNReal.ofReal
      (C * (∫ w : AddCircle (2 * π),
        ‖circleTrigPoly (S N) (AddCircle.fourierCoeff f) w‖ ^ 2) ^ 3 - d) := by
    filter_upwards [hev] with N hN
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_pow_six_circleFourierExt_circleTrigPoly _ _)
      (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsub_nn : 0 ≤ C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 - d :=
    ge_of_tendsto (((hL2.pow 3).const_mul C).sub tendsto_const_nhds) <| by
      filter_upwards [hev] with N hN
      have hint_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 2),
          ‖circleFourierExt (circleTrigPoly (S N) (AddCircle.fourierCoeff f)) x‖ ^ 6 :=
        integral_nonneg fun _ ↦ by positivity
      linarith
  calc (∫⁻ x, ENNReal.ofReal (‖circleFourierExt f x‖ ^ 6)) + ENNReal.ofReal d
      ≤ ENNReal.ofReal (C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 - d) + ENNReal.ofReal d :=
        add_le_add_left (hfatou.trans ((liminf_le_liminf hle_ev).trans hlim_rhs.liminf_eq.le)) _
    _ = ENNReal.ofReal (C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) := by
        rw [← ENNReal.ofReal_add hsub_nn hd, sub_add_cancel]

/-- **Fatou upgrade with quantitative spectral deficit**:
if every finite trigonometric polynomial with frequencies in `A` satisfies the $L^6$ extension
bound with off-zero spectral deficit `δ * ∑_{k ∈ S \ {0}} ‖c k‖^6`, then every
`f ∈ L²(AddCircle (2 * π))` with `fourierSpectrum f ⊆ A` satisfies `MemLp (circleFourierExt f) 6`,
the sharp $L^6$ bound, and the pointwise off-zero deficit bound for every `k ≠ 0`. -/
theorem integral_norm_pow_six_circleFourierExt_le_of_trigPoly_deficit
    {A : Set ℤ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hpoly : ∀ (S : Finset ℤ), (S : Set ℤ) ⊆ A → ∀ c : ℤ → ℂ,
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (circleTrigPoly S c) x‖ ^ 6) +
        δ * ∑ k ∈ S.erase 0, ‖c k‖ ^ 6 ≤
        C * (∫ w : AddCircle (2 * π), ‖circleTrigPoly S c w‖ ^ 2) ^ 3)
    {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume) (hspec : fourierSpectrum f ⊆ A) :
    MemLp (circleFourierExt f) 6 volume ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖circleFourierExt f x‖ ^ 6) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
        C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) ∧
      ∀ k : ℤ, k ≠ 0 →
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) +
          δ * ‖AddCircle.fourierCoeff f k‖ ^ 6 ≤
            C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by
  classical
  let S : ℕ → Finset ℤ := fun N ↦
    (Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun k ↦ AddCircle.fourierCoeff f k ≠ 0)
  have hfN_eq : ∀ N : ℕ, circleTrigPoly (S N) (AddCircle.fourierCoeff f) =
      circleTrigPoly (Finset.Icc (-(N : ℤ)) (N : ℤ)) (AddCircle.fourierCoeff f) := fun N ↦ by
    ext w; dsimp only [S]; rw [circleTrigPoly_apply, circleTrigPoly_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have hSA : ∀ N, (S N : Set ℤ) ⊆ A := fun N _ hk ↦
    hspec ((mem_fourierSpectrum_iff f _).mpr (Finset.mem_filter.mp hk).2)
  obtain ⟨htend_L2, htend_ext⟩ := circleFourierExt_tendsto_of_memLp_two hf
  have hL2 : Tendsto (fun N ↦ ∫ w : AddCircle (2 * π),
      ‖circleTrigPoly (S N) (AddCircle.fourierCoeff f) w‖ ^ 2)
      atTop (𝓝 (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2)) := by simpa only [hfN_eq] using htend_L2
  have hext : ∀ x : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun N ↦ circleFourierExt (circleTrigPoly (S N) (AddCircle.fourierCoeff f)) x)
        atTop (𝓝 (circleFourierExt f x)) := fun x ↦ by simpa only [hfN_eq] using htend_ext x
  have hzero_enn := lintegral_circleFourierExt_le_of_eventually (C := C) le_rfl hext hL2
    (Filter.Eventually.of_forall fun N ↦ by
      rw [add_zero]
      have hnn : 0 ≤ δ * ∑ k ∈ (S N).erase 0, ‖AddCircle.fourierCoeff f k‖ ^ 6 :=
        mul_nonneg hδ (Finset.sum_nonneg fun _ _ ↦ by positivity)
      linarith [hpoly (S N) (hSA N) (AddCircle.fourierCoeff f)])
  simp only [ENNReal.ofReal_zero, add_zero] at hzero_enn
  have hcont_ext := continuous_circleFourierExt (hf.integrable one_le_two)
  have hint6 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖circleFourierExt f x‖ ^ 6) volume :=
    ⟨(hcont_ext.norm.pow 6).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)]
      exact lt_of_le_of_lt hzero_enn ENNReal.ofReal_lt_top⟩
  have hmem6 : MemLp (circleFourierExt f) 6 volume := by
    have hiff := integrable_norm_rpow_iff (μ := volume) (p := (6 : ℝ≥0∞))
      hcont_ext.aestronglyMeasurable (by norm_num) (by norm_num)
    rw [show ((6 : ℝ≥0∞).toReal) = ((6 : ℕ) : ℝ) by norm_num] at hiff
    simp_rw [Real.rpow_natCast] at hiff; exact hiff.mp hint6
  have hbound_real : ∀ (d : ℝ), 0 ≤ d →
      (∫⁻ x, ENNReal.ofReal (‖circleFourierExt f x‖ ^ 6)) + ENNReal.ofReal d ≤
        ENNReal.ofReal (C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) + d ≤
        C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := fun d hd hle ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal hint6 (ae_of_all _ fun _ ↦ by positivity),
      ← ENNReal.ofReal_add (integral_nonneg fun _ ↦ by positivity) hd] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (pow_nonneg
      (integral_nonneg fun _ ↦ by positivity) 3))).mp hle
  have hmain : ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
      C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by
    simpa only [add_zero] using hbound_real 0 le_rfl (by simpa using hzero_enn)
  refine ⟨hmem6, hint6, hmain, fun k hk0 ↦ ?_⟩
  by_cases hck : AddCircle.fourierCoeff f k = 0
  · simpa [hck] using hmain
  · refine hbound_real (δ * ‖AddCircle.fourierCoeff f k‖ ^ 6) (by positivity)
      (lintegral_circleFourierExt_le_of_eventually (by positivity) hext hL2 ?_)
    filter_upwards [eventually_ge_atTop k.natAbs] with N hN
    have hkS : k ∈ (S N).erase 0 := Finset.mem_erase.mpr ⟨hk0, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr (abs_le.mp (by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hN)),
        hck⟩⟩
    have hmul_le : δ * ‖AddCircle.fourierCoeff f k‖ ^ 6 ≤
        δ * ∑ m ∈ (S N).erase 0, ‖AddCircle.fourierCoeff f m‖ ^ 6 :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun m : ℤ ↦ ‖AddCircle.fourierCoeff f m‖ ^ 6)
          (fun _ _ ↦ by positivity) hkS) hδ
    linarith [hpoly (S N) (hSA N) (AddCircle.fourierCoeff f)]

/-- Extremizer consequence of a positive spectral deficit: if `0 < δ` and equality holds in the
sharp $L^6$ inequality, then every nonzero Fourier coefficient vanishes. -/
theorem fourierCoeff_eq_zero_of_circleFourierExt_eq_of_deficit
    {C δ : ℝ} (hδ : 0 < δ) {f : AddCircle (2 * π) → ℂ}
    (hdef : ∀ k : ℤ, k ≠ 0 →
      (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) +
        δ * ‖AddCircle.fourierCoeff f k‖ ^ 6 ≤
          C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3)
    (heq : ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 =
      C * (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3) :
    ∀ k : ℤ, k ≠ 0 → AddCircle.fourierCoeff f k = 0 := fun k hk ↦ by
  have hle := hdef k hk; rw [heq] at hle
  have hpow : ‖AddCircle.fourierCoeff f k‖ ^ 6 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith) hδ) (by positivity)
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 6 ≠ 0)).mp hpow)

/-- An `L²` function on `AddCircle (2 * π)` whose nonzero Fourier coefficients all vanish is
almost everywhere equal to the constant `AddCircle.fourierCoeff f 0`. -/
theorem ae_eq_const_of_fourierCoeff_eq_zero {f : AddCircle (2 * π) → ℂ}
    (hf : MemLp f 2 volume) (h0 : ∀ k : ℤ, k ≠ 0 → AddCircle.fourierCoeff f k = 0) :
    f =ᵐ[volume] fun _ : AddCircle (2 * π) ↦ AddCircle.fourierCoeff f 0 := by
  have hhaar : MemLp f 2 AddCircle.haarAddCircle := hf.haarAddCircle
  let c : ℂ := AddCircle.fourierCoeff f 0; let g : AddCircle (2 * π) → ℂ := fun _ ↦ c
  have hsub_haar : MemLp (f - g) 2 AddCircle.haarAddCircle := hhaar.sub (memLp_const c)
  have hcoeff_sub : ∀ k : ℤ, AddCircle.fourierCoeff (f - g) k = 0 := fun k ↦ by
    have hadd := congrFun (AddCircle.fourierCoeff_add (hhaar.integrable one_le_two)
      ((memLp_const c).neg.integrable one_le_two)) k
    rw [sub_eq_add_neg f g, hadd, Pi.add_apply,
      show AddCircle.fourierCoeff (-g) k = -AddCircle.fourierCoeff g k by
        simpa using AddCircle.fourierCoeff_const_smul g (-1 : ℂ) k,
      congrFun (AddCircle.fourierCoeff_const c) k, Pi.single_apply]
    by_cases hk : k = 0
    · subst hk; simp [c]
    · simp [hk, h0 k hk]
  have hzero_sum : HasSum
      (fun k : ℤ ↦
        ‖AddCircle.fourierCoeff (hsub_haar.toLp : AddCircle (2 * π) → ℂ) k‖ ^ 2) 0 := by
    simp_rw [AddCircle.fourierCoeff_congr_ae hsub_haar.coeFn_toLp, hcoeff_sub, norm_zero,
      zero_pow (by norm_num : 2 ≠ 0)]; exact hasSum_zero
  have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (hsub_haar.integrable_norm_pow (by norm_num))).mp <|
      (integral_congr_ae (by filter_upwards [hsub_haar.coeFn_toLp] with w hw; rw [hw])).symm.trans
        ((AddCircle.hasSum_sq_fourierCoeff hsub_haar.toLp).unique hzero_sum)
  rw [AddCircle.volume_eq_smul_haarAddCircle]; refine Measure.ae_smul_measure ?_ _
  filter_upwards [hae_sq] with w hw
  exact sub_eq_zero.mp (norm_eq_zero.mp
    ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by simpa using hw)))

/-- Conversely, if `f ∈ L²(AddCircle (2 * π))` has vanishing nonzero Fourier coefficients, then
`f` attains equality in the sharp circle Fourier extension inequality. -/
theorem integral_norm_pow_six_circleFourierExt_eq_of_fourierCoeff_eq_zero
    {f : AddCircle (2 * π) → ℂ} (hf : MemLp f 2 volume)
    (h0 : ∀ k : ℤ, k ≠ 0 → AddCircle.fourierCoeff f k = 0) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 =
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by
  have hae := ae_eq_const_of_fourierCoeff_eq_zero hf h0
  have hext : ∀ x, circleFourierExt f x =
      circleFourierExt (fun _ : AddCircle (2 * π) ↦ AddCircle.fourierCoeff f 0) x :=
    fun x ↦ circleFourierExt_congr_ae hae x
  have hL2 : ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 = 2 * π * ‖AddCircle.fourierCoeff f 0‖ ^ 2 :=
    (integral_congr_ae (by filter_upwards [hae] with w hw; rw [hw])).trans
      (integral_norm_sq_const_addCircle _)
  simp_rw [hext]; rw [integral_norm_pow_six_circleFourierExt_const, hL2]; ring

/-! ### Section 2: Canonical sharp circle Fourier extension conjecture -/

/-- **Sharp Fourier Extension Conjecture on the Unit Circle** (dimension `d = 2`, Tomas–Stein
exponent `6`, Shao; Carneiro–Foschi–Oliveira e Silva–Thiele): for every
`f ∈ L²(AddCircle (2 * π))`,
`‖circleFourierExt f‖_{L^6(ℝ²)}^6 ≤ (2π)^4 (∫_0^∞ J_0(r)^6 r dr) ‖f‖_{L^2(𝕊¹)}^6`. -/
def SharpCircleFourierExtensionConjecture : Prop :=
  ∀ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume →
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3

/-- Definitional unfolding of `SharpCircleFourierExtensionConjecture`. -/
theorem sharpCircleFourierExtensionConjecture_def :
    SharpCircleFourierExtensionConjecture ↔
      ∀ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume →
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
          (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
            (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by rfl

@[simp, grind =] theorem sharpCircleFourierExtensionConjecture_iff :
    SharpCircleFourierExtensionConjecture ↔
      ∀ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume →
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6 ≤
          (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
            (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 := by rfl

/-- Constant-function sharpness witness: every constant function attains exact equality in the
sharp circle Fourier extension inequality. -/
theorem circleFourierExt_const_eq_sharp_bound (c : ℂ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt (fun _ : AddCircle (2 * π) ↦ c) x‖ ^ 6 =
      (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) *
        (∫ _w : AddCircle (2 * π), ‖c‖ ^ 2) ^ 3 := by
  rw [integral_norm_pow_six_circleFourierExt_const, integral_norm_sq_const_addCircle]; ring

/-- Equivalence between the product and ratio formulations of
`SharpCircleFourierExtensionConjecture` (guarding against zero `L²` norm in the denominator). -/
theorem sharpCircleFourierExtensionConjecture_iff_ratio :
    SharpCircleFourierExtensionConjecture ↔
      ∀ f : AddCircle (2 * π) → ℂ, MemLp f 2 volume →
        0 < ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 →
        (∫ x : EuclideanSpace ℝ (Fin 2), ‖circleFourierExt f x‖ ^ 6) /
            (∫ w : AddCircle (2 * π), ‖f w‖ ^ 2) ^ 3 ≤
          (2 * π) ^ 4 * (∫ r in Ioi (0 : ℝ), Real.besselJ 0 r ^ 6 * r) := by
  constructor
  · intro h f hf hpos; exact (div_le_iff₀ (pow_pos hpos 3)).mpr (h f hf)
  · intro h f hf
    by_cases hpos : 0 < ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2
    · exact (div_le_iff₀ (pow_pos hpos 3)).mp (h f hf hpos)
    · have hzero : ∫ w : AddCircle (2 * π), ‖f w‖ ^ 2 = 0 :=
        le_antisymm (not_lt.mp hpos) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae_sq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hf.integrable_norm_pow (by norm_num))).mp hzero
      have hae0 : f =ᵐ[volume] 0 := by
        filter_upwards [hae_sq] with w hw
        exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (by simpa using hw))
      have hext0 : ∀ x, circleFourierExt f x = 0 := fun x ↦
        (circleFourierExt_congr_ae hae0 x).trans (circleFourierExt_zero x)
      simp [hext0, hzero]

end MeasureTheory
