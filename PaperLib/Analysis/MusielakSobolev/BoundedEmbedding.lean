/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MusielakSobolev.ConjugateScaling
public import PaperLib.Analysis.MusielakSobolev.FractionalCalculus
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import PaperLib.Analysis.Sobolev.Musielak.LipschitzMeasureDensity
import PaperLib.Analysis.Sobolev.Musielak.PointwiseEmbedding
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Fractional Musielak--Sobolev Embeddings on Bounded Lipschitz Domains

Critical continuous embedding `W^{s, G}(Ω) ↪ L^{\widehat{G}_x^*}(Ω)` and subcritical compact
embeddings `W^{s, G}(Ω) ↪ L^A(Ω)` (`A ≺≺_Ω \widehat{G}_x^*`) on bounded Lipschitz domains
`Ω ⊆ ℝ^{n + 1}`, proved unconditionally under standard Lean axioms:

1. **Critical continuous embedding**:
   `fractionalMusielakSobolev_continuous_embedding_bounded` with uniform constant
   `C(n, Ω, s, ℓ, m, C₁, C₂, β) > 0` across all two-point generalized $N$-functions `G` satisfying
   uniform scaling `(ℓ, m)` (`1 < ℓ ≤ m`, `s * m < n + 1`), `(ℬ_f)`, and `TwoPointA1 (n + 1) Ω G β`,
   proved via uniform Ahlfors ball density, dyadic ball-average telescoping, the two-point `(A1)`
   key estimate at exponent `1 / θ` (`θ = (1 + ℓ) / 2`), dyadic Hedberg--Orlicz summation, and the
   Hardy--Littlewood maximal inequality on `ℝ^{n + 1}`, together with the continuous linear operator
   corollaries `criticalEmbeddingCLM` and `subcriticalEmbeddingCLM`.
2. **Subcritical compact embedding**: sequential precompactness
   `compactEmbedding_of_essentialSlowGrowthOn` and `isCompactOperator_subcriticalEmbeddingCLM` under
   `EssentialSlowGrowthOn Ω A \widehat{G}_x^*`, proved by combining weak reflexivity with interior
   `L¹` precompactness and slow-growth Vitali convergence.

See `PaperLib.Analysis.MusielakSobolev.BoundedEmbeddingWitnesses` for base cases, domain
witnesses, and sharpness counterexamples.

##
(Azroul--Benkirane--Shimi--Srati, *Appl. Anal.* 100, 2021; Harjulehto--Hästö, Springer LNM 2236,
2019; Fernández Bonder--Salort, *J. Funct. Anal.* 277, 2019).

## References

* Anouar Bahrouni, Hlel Missaoui, Hichem Ounaies, *On the fractional Musielak-Sobolev spaces in
  R d : Embedding results & applications*, arXiv:2302.09073 (2023) (source licensed under CC BY
  4.0).
-/

namespace MeasureTheory

open Filter Function MeasureTheory Metric PaperLib.MeasureTheory Set Topology
open scoped ENNReal NNReal Real InnerProductSpace RealInnerProductSpace

noncomputable section
public section

/-! ### 1. Critical continuous embedding and CLM corollaries -/

section BoundedContinuousEmbedding

private lemma isGenNFunction_diagTrace_fracSobolevConjugate {n : ℕ} {s ℓ m : ℝ}
    (hs0 : 0 < s) (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m) :
    IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x) := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  have hdt := hsc.diagTrace_univ.fracDonaldsonTrudingerOn (Nat.succ_pos n) hs0 hG.diagTrace hℓ0
    hℓm hm_crit
  exact hG.diagTrace.fracSobolevConjugate (Nat.succ_pos n) hs0 fun x ↦ hdt x (mem_univ x)

/-- **Fractional Musielak--Sobolev critical embedding on bounded Lipschitz domains**: for every
bounded Lipschitz domain `Ω ⊆ ℝ^{n + 1}` and parameters `s ∈ (0, 1)`, `1 < ℓ ≤ m` with
`s * m < n + 1`, `0 < C₁ ≤ C₂`, and `0 < β ≤ 1`, there exists a uniform constant `C > 0` depending
only on `(n, Ω, s, ℓ, m, C₁, C₂, β)` such that for every two-point generalized $N$-function `G`
satisfying uniform scaling `(ℓ, m)`, uniform unit bounds `(C₁, C₂)`, and `TwoPointA1 (n + 1) Ω G β`,
every `u ∈ W^{s, G}(Ω)` lies in `L^{\widehat{G}_x^*}(Ω)` with `‖u‖_{L^{\widehat{G}_x^*}} ≤ C ‖u‖`
(E. Azroul, A. Benkirane, M. Shimi, and M. Srati, *Applicable Analysis* 100 (2021), 1790--1812;
P. Harjulehto and P. Hästö, *Orlicz Spaces and Generalized Orlicz Spaces*, Lecture Notes in
Mathematics 2236, Springer (2019), Ch. 6; J. Fernández Bonder and A. M. Salort, *Journal of
Functional Analysis* 277 (2019), 333--367). -/
theorem fractionalMusielakSobolev_continuous_embedding_bounded
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (_hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
        [Fact (IsGenNFunction (uncurryTwoPoint G))],
        HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m →
        UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂ →
        TwoPointA1 (n + 1) Ω G β →
        ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
          MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) u
            (volume.restrict Ω) ∧
          musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) u
            (volume.restrict Ω) ≤ C * ‖u‖ := by
  have hΩ_meas : MeasurableSet Ω := hΩ_lip.isOpen.measurableSet
  have hΩ_fin : volume Ω ≠ ∞ := hΩ_bdd.measure_lt_top.ne
  obtain ⟨R₀, c, hR₀, hc, _, hR₀_vol, hdens⟩ :=
    exists_ball_measure_density_of_isLipschitzDomain_of_isBounded hΩ_bdd hΩ_lip
  let d : ℕ := n + 1
  have hd : 0 < d := Nat.succ_pos n
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  have hm0 : 0 < m := hℓ0.trans_le hℓm
  have hC₂ : 0 < C₂ := hC₁.trans_le hC₁₂
  have hℓ_crit : s * ℓ < (d : ℝ) := (mul_le_mul_of_nonneg_left hℓm hs0.le).trans_lt hm_crit
  set ℓstar : ℝ := fracSobolevConjugateExp d s ℓ
  set mstar : ℝ := fracSobolevConjugateExp d s m
  have hℓstar1 : 1 < ℓstar := one_lt_fracSobolevConjugateExp hs0 hℓ.le hℓ_crit
  have hℓstar0 : 0 < ℓstar := zero_lt_one.trans hℓstar1
  set θ : ℝ := (1 + ℓ) / 2
  have hθ0 : 0 < θ := by dsimp [θ]; linarith
  set ω : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : 0 < ω :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  set c_β : ℝ := β ^ (-(m / ℓ))
  set T₀ : ℝ := max 1 ((C₁⁻¹) ^ (1 / ℓ))
  set C_hed : ℝ :=
    ((1 - (2 : ℝ) ^ (-s))⁻¹ + (1 - (2 : ℝ) ^ (s - (d : ℝ) / m))⁻¹) *
      ω ^ (-(s / (d : ℝ))) * ℓstar⁻¹
  set A₀ : ℝ := (1 + (C₁ * c * (R₀ ^ d * ω))⁻¹) +
    ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s * (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀)
  set A₁ : ℝ := ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * (2 * c_β / β + c_β) * C_hed
  set K_max : ℝ := ((2 : ℝ) ^ d / (c * ω)) ^ θ⁻¹ / c
  have hq₁_lt1 : (2 : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hs0)
  have hq₂_lt1 : (2 : ℝ) ^ (s - (d : ℝ) / m) < 1 := by
    refine Real.rpow_lt_one_of_one_lt_of_neg one_lt_two ?_
    rw [sub_lt_zero, lt_div_iff₀ hm0]; exact hm_crit
  have hA₀_pos : 0 < A₀ := by
    have h1 : 0 < 1 + (C₁ * c * (R₀ ^ d * ω))⁻¹ := by positivity
    have h2 : 0 ≤ ((2 : ℝ) ^ d * (2 : ℝ) ^ s / c) * R₀ ^ s *
        (1 - (2 : ℝ) ^ (-s))⁻¹ * (c_β * T₀) := by
      have : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.2 hq₁_lt1
      have : 0 < c_β := Real.rpow_pos_of_pos hβ0 _
      have : 0 < T₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      positivity
    linarith
  have hA₁_pos : 0 < A₁ := by
    have : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.2 hq₁_lt1
    have : 0 < 1 - (2 : ℝ) ^ (s - (d : ℝ) / m) := sub_pos.2 hq₂_lt1
    have : 0 < c_β := Real.rpow_pos_of_pos hβ0 _
    positivity
  set C₂star : ℝ := max 1 ((ℓstar * min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m))) ^ (-mstar))
  have hC₂star_pos : 0 < C₂star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set I_Λ : ℝ := K_max ^ θ * (TauCeti.maximalFunctionConst d θ).toReal
  have hI_Λ_nn : 0 ≤ I_Λ := mul_nonneg (Real.rpow_nonneg (by positivity) θ) ENNReal.toReal_nonneg
  set ρ : ℝ := 1 + C₂star * volume.real Ω + I_Λ
  have hρ_ge1 : 1 ≤ ρ := by
    have : 0 ≤ C₂star * volume.real Ω := mul_nonneg hC₂star_pos.le ENNReal.toReal_nonneg
    linarith
  have hρ_pos : 0 < ρ := zero_lt_one.trans_le hρ_ge1
  set K : ℝ := 2 * ρ * max A₀ A₁
  have hK_pos : 0 < K :=
    mul_pos (mul_pos zero_lt_two hρ_pos) (lt_of_lt_of_le hA₀_pos (le_max_left _ _))
  set lam₀ : ℝ := max 1 (((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ (1 / ℓ))
  have hlam₀_ge1 : 1 ≤ lam₀ := le_max_left _ _
  have hlam₀_pos : 0 < lam₀ := zero_lt_one.trans_le hlam₀_ge1
  refine ⟨K * lam₀, mul_pos hK_pos hlam₀_pos, fun G hG hsc hb ha1 u ↦ ?_⟩
  let Φstar : EuclideanSpace ℝ (Fin d) → ℝ → ℝ :=
    fun x ↦ fracSobolevConjugate d s (diagTrace G x)
  have hΦstar : IsGenNFunction Φstar :=
    isGenNFunction_diagTrace_fracSobolevConjugate hs0 hℓ hℓm hm_crit hG.out hsc
  by_cases hu : u = 0
  · subst hu
    have hae0 : (⇑(0 : FractionalMusielakSobolev d s G Ω) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
      FractionalMusielakSobolev.coeFn_zero
    have hzero : eMusielakLuxemburgNorm Φstar (⇑(0 : FractionalMusielakSobolev d s G Ω))
        (volume.restrict Ω) = 0 := by
      rw [eMusielakLuxemburgNorm_congr_ae hae0, eMusielakLuxemburgNorm_zero hΦstar]
    refine ⟨⟨(0 : FractionalMusielakSobolev d s G Ω).aestronglyMeasurable, by
      rw [hzero]; exact ENNReal.zero_lt_top⟩, ?_⟩
    rw [musielakLuxemburgNorm_def, hzero, ENNReal.toReal_zero, norm_zero, mul_zero]
  · set r : ℝ := u.jointLuxemburgNorm
    have hr_pos : 0 < r := lt_of_le_of_ne u.jointLuxemburgNorm_nonneg
      (Ne.symm (mt u.jointLuxemburgNorm_eq_zero_iff.1 hu))
    have hr_le_norm : r ≤ ‖u‖ := u.jointLuxemburgNorm_le_norm
    set v : FractionalMusielakSobolev d s G Ω := r⁻¹ • u
    have hv_mod : v.eJointModular ≤ 1 := u.eJointModular_div_jointLuxemburgNorm_le_one
    rw [FractionalMusielakSobolev.eJointModular_def] at hv_mod
    set w : FractionalMusielakSobolev d s G Ω := lam₀⁻¹ • v
    have hw_ae_smul : (⇑w : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] lam₀⁻¹ • ⇑v :=
      FractionalMusielakSobolev.coeFn_smul lam₀⁻¹ v
    have hw_mod : genMusielakModular (diagTrace G) (⇑w) (volume.restrict Ω) ≤ 1 := by
      have hle : genMusielakModular (diagTrace G) (⇑w) (volume.restrict Ω) ≤
          genMusielakModular (diagTrace G) (⇑v) (volume.restrict Ω) := by
        refine genMusielakModular_mono_ae hG.out.diagTrace (hw_ae_smul.mono fun x hx ↦ ?_)
        rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.2 hlam₀_pos.le)]
        exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hlam₀_ge1)
      exact hle.trans (le_self_add.trans hv_mod)
    have hlam₀_pow : lam₀ ^ (-ℓ) ≤ min 1 (c ^ 2 * ω / (2 : ℝ) ^ d) := by
      refine le_min ?_ ?_
      · exact Real.rpow_le_one_of_one_le_of_nonpos hlam₀_ge1 (neg_nonpos.2 hℓ0.le)
      · have hge : ((2 : ℝ) ^ d / (c ^ 2 * ω)) ^ (1 / ℓ) ≤ lam₀ := le_max_right _ _
        have hpow : (2 : ℝ) ^ d / (c ^ 2 * ω) ≤ lam₀ ^ ℓ := by
          have h := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hge hℓ0.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hℓ0.ne', Real.rpow_one] at h
        rw [Real.rpow_neg hlam₀_pos.le]
        simpa only [inv_div] using inv_anti₀ (by positivity) hpow
    have hw_gag : fracGagliardoModular d s G Ω (⇑w) ≤
        ENNReal.ofReal (min 1 (c ^ 2 * ω / (2 : ℝ) ^ d)) := by
      have hae_dq : fracDiffQuot s (⇑w) =ᵐ[fracGagliardoMeasure d Ω]
          lam₀⁻¹ • fracDiffQuot s (⇑v) :=
        (fracDiffQuot_congr_ae s hw_ae_smul).trans
          (EventuallyEq.of_eq (fracDiffQuot_const_smul s lam₀⁻¹ (⇑v)))
      rw [fracGagliardoModular_def, genMusielakModular_congr_ae hae_dq, genMusielakModular_def]
      have hpt : ∀ p, ENNReal.ofReal (uncurryTwoPoint G p ‖(lam₀⁻¹ • fracDiffQuot s (⇑v)) p‖) ≤
          ENNReal.ofReal (lam₀ ^ (-ℓ)) *
            ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s (⇑v) p‖) := fun p ↦ by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam₀_pos.le _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsc_p := (hasScalingBounds_iff.1 (hsc p (mem_univ p))
          ‖fracDiffQuot s (⇑v) p‖ (norm_nonneg _) lam₀⁻¹ (inv_nonneg.2 hlam₀_pos.le)).2
        rw [simonenkoUpper_of_le_one hℓ0 hℓm (inv_nonneg.2 hlam₀_pos.le)
          (inv_le_one_of_one_le₀ hlam₀_ge1), Real.inv_rpow hlam₀_pos.le,
          ← Real.rpow_neg hlam₀_pos.le, mul_comm ‖fracDiffQuot s (⇑v) p‖] at hsc_p
        simpa only [Pi.smul_apply, smul_eq_mul, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.2 hlam₀_pos.le)] using hsc_p
      calc
        ∫⁻ p, ENNReal.ofReal (uncurryTwoPoint G p ‖(lam₀⁻¹ • fracDiffQuot s (⇑v)) p‖)
              ∂(fracGagliardoMeasure d Ω)
            ≤ ∫⁻ p, ENNReal.ofReal (lam₀ ^ (-ℓ)) *
                ENNReal.ofReal (uncurryTwoPoint G p ‖fracDiffQuot s (⇑v) p‖)
                ∂(fracGagliardoMeasure d Ω) := lintegral_mono hpt
        _ = ENNReal.ofReal (lam₀ ^ (-ℓ)) * fracGagliardoModular d s G Ω (⇑v) := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, fracGagliardoModular_def,
                genMusielakModular_def]
        _ ≤ ENNReal.ofReal (lam₀ ^ (-ℓ)) * 1 :=
              mul_le_mul_right (le_add_self.trans hv_mod) _
        _ ≤ ENNReal.ofReal (min 1 (c ^ 2 * ω / (2 : ℝ) ^ d)) := by
              rw [mul_one]; exact ENNReal.ofReal_le_ofReal hlam₀_pow
    have hw_int : Integrable (⇑w) (volume.restrict Ω) := by
      refine ⟨w.aestronglyMeasurable, ?_⟩
      have hpt : ∀ y, ‖w y‖ₑ ≤ 1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G y ‖w y‖) :=
        fun y ↦ by
          have hnn := (hG.out.diagTrace.isNFunction y).nonneg |w y|
          rw [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
            ← ENNReal.ofReal_mul (inv_nonneg.2 hC₁.le), ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg (inv_nonneg.2 hC₁.le) hnn)]
          exact ENNReal.ofReal_le_ofReal
            (abs_le_one_add_inv_mul_diagTrace hℓ hℓm hC₁ hG.out hsc hb y (w y))
      calc
        ∫⁻ y in Ω, ‖w y‖ₑ ∂volume
            ≤ ∫⁻ y in Ω, (1 + ENNReal.ofReal C₁⁻¹ * ENNReal.ofReal (diagTrace G y ‖w y‖))
                ∂volume := lintegral_mono hpt
        _ = volume Ω + ENNReal.ofReal C₁⁻¹ *
              genMusielakModular (diagTrace G) (⇑w) (volume.restrict Ω) := by
              rw [lintegral_add_left measurable_const, setLIntegral_one,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, genMusielakModular_def]
        _ < ∞ := ENNReal.add_lt_top.2 ⟨hΩ_fin.lt_top,
              ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw_mod.trans_lt ENNReal.one_lt_top)⟩
    obtain ⟨hM_int, hae_pt⟩ := ae_pointwise_hedberg_bound hd hΩ_meas hR₀ hc hR₀_vol hdens
      hs0 hℓ hℓm hm_crit hC₁ hβ0 hβ1 hG.out hsc hb ha1 hw_int hw_mod hw_gag
    set g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal (G p.1 p.2 |fracDiffQuot s (⇑w) p|)
    set h : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
      Ω.indicator fun y ↦ (∫⁻ z in Ω, twoPointGagliardoKernel d (y, z) * g (y, z) ∂volume) ^ θ⁻¹
    set M : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := TauCeti.maximalFunction volume h
    have hb_star := hsc.diagTrace_univ.fracSobolevConjugate_unitBoundsOn hd hs0 hG.out.diagTrace
      hℓ0 hℓm hm_crit hb.diagTrace_univ
    have hdt_all := hsc.diagTrace_univ.fracDonaldsonTrudingerOn hd hs0 hG.out.diagTrace hℓ0 hℓm
      hm_crit
    have hae_mod : ∀ᵐ x ∂(volume.restrict Ω),
        ENNReal.ofReal (Φstar x (‖w x‖ / K)) ≤
          ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star) +
            ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) * (M x) ^ θ := by
      filter_upwards [hae_pt] with x ⟨hMx_lt, hwx⟩
      set Λx : ℝ := K_max ^ θ * (M x).toReal ^ θ
      have hΛx_nn : 0 ≤ Λx := mul_nonneg (Real.rpow_nonneg (by positivity) θ)
        (Real.rpow_nonneg ENNReal.toReal_nonneg θ)
      have hΦx : IsNFunction (diagTrace G x) := hG.out.diagTrace.isNFunction x
      have hdt_x : FracDonaldsonTrudinger d s (diagTrace G x) := hdt_all x (mem_univ x)
      have hsc_x : HasScalingBounds (diagTrace G x) ℓ m := hsc.diagTrace_univ x (mem_univ x)
      have hinv_nn : 0 ≤ fracSobolevConjugateInv d s (diagTrace G x) Λx :=
        fracSobolevConjugateInv_nonneg (d := d) (s := s) hΦx Λx
      have hdiv_le : |w x| / K ≤ (1 / 2 : ℝ) * ρ⁻¹ +
          (1 / 2 : ℝ) * (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) := by
        have hA0_le : A₀ / max A₀ A₁ ≤ 1 :=
          (div_le_one (lt_of_lt_of_le hA₀_pos (le_max_left _ _))).2 (le_max_left _ _)
        have hA1_le : A₁ / max A₀ A₁ ≤ 1 :=
          (div_le_one (lt_of_lt_of_le hA₀_pos (le_max_left _ _))).2 (le_max_right _ _)
        calc
          |w x| / K ≤ (A₀ + A₁ * fracSobolevConjugateInv d s (diagTrace G x) Λx) / K :=
                div_le_div_of_nonneg_right hwx hK_pos.le
          _ = (1 / 2 : ℝ) * ρ⁻¹ * (A₀ / max A₀ A₁) +
                (1 / 2 : ℝ) * (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) *
                  (A₁ / max A₀ A₁) := by
                dsimp [K]
                have hmax_ne : max A₀ A₁ ≠ 0 := (lt_of_lt_of_le hA₀_pos (le_max_left _ _)).ne'
                field_simp [hρ_pos.ne', hmax_ne]
          _ ≤ (1 / 2 : ℝ) * ρ⁻¹ * 1 +
                (1 / 2 : ℝ) * (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) * 1 :=
                add_le_add
                  (mul_le_mul_of_nonneg_left hA0_le (by positivity))
                  (mul_le_mul_of_nonneg_left hA1_le (by positivity))
          _ = (1 / 2 : ℝ) * ρ⁻¹ +
                (1 / 2 : ℝ) * (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) := by ring
      have hmono := (hΦstar.isNFunction x).strictMonoOn_Ici.monotoneOn
        (div_nonneg (abs_nonneg _) hK_pos.le)
        (add_nonneg (mul_nonneg (by norm_num) (inv_nonneg.2 hρ_pos.le))
          (mul_nonneg (by norm_num) (mul_nonneg (inv_nonneg.2 hρ_pos.le) hinv_nn))) hdiv_le
      have hconv := (hΦstar.isNFunction x).convexOn.2 (mem_univ ρ⁻¹)
        (mem_univ (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hconv
      have hsc1 : Φstar x ρ⁻¹ ≤ ρ ^ (-ℓstar) * C₂star := by
        have h1 := hsc_x.fracSobolevConjugate_mul_le_of_le_one hd hs0 hΦx hℓ0 hℓm hℓ_crit hdt_x
          1 (inv_nonneg.2 hρ_pos.le) (inv_le_one_of_one_le₀ hρ_ge1)
        rw [mul_one, Real.inv_rpow hρ_pos.le, ← Real.rpow_neg hρ_pos.le] at h1
        have hunit : Φstar x 1 ≤ C₂star := (hb_star.2.2 x (mem_univ x)).2
        exact h1.trans (mul_le_mul_of_nonneg_left hunit (Real.rpow_nonneg hρ_pos.le _))
      have hsc2 : Φstar x (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) ≤
          ρ ^ (-ℓstar) * Λx := by
        have h1 := hsc_x.fracSobolevConjugate_mul_le_of_le_one hd hs0 hΦx hℓ0 hℓm hℓ_crit hdt_x
          (fracSobolevConjugateInv d s (diagTrace G x) Λx)
          (inv_nonneg.2 hρ_pos.le) (inv_le_one_of_one_le₀ hρ_ge1)
        rwa [Real.inv_rpow hρ_pos.le, ← Real.rpow_neg hρ_pos.le,
          fracSobolevConjugate_fracSobolevConjugateInv hΦx hdt_x, abs_of_nonneg hΛx_nn] at h1
      have hpt_real : Φstar x (‖w x‖ / K) ≤
          1 / 2 * ρ ^ (-ℓstar) * C₂star + 1 / 2 * ρ ^ (-ℓstar) * Λx := by
        rw [Real.norm_eq_abs]
        calc
          Φstar x (|w x| / K)
              ≤ (1 / 2 : ℝ) * Φstar x ρ⁻¹ +
                  (1 / 2 : ℝ) * Φstar x (ρ⁻¹ * fracSobolevConjugateInv d s (diagTrace G x) Λx) :=
                hmono.trans hconv
          _ ≤ (1 / 2 : ℝ) * (ρ ^ (-ℓstar) * C₂star) + (1 / 2 : ℝ) * (ρ ^ (-ℓstar) * Λx) :=
                add_le_add (mul_le_mul_of_nonneg_left hsc1 (by norm_num))
                  (mul_le_mul_of_nonneg_left hsc2 (by norm_num))
          _ = 1 / 2 * ρ ^ (-ℓstar) * C₂star + 1 / 2 * ρ ^ (-ℓstar) * Λx := by ring
      have hM_eq : ENNReal.ofReal ((M x).toReal ^ θ) = (M x) ^ θ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hθ0.le,
          ENNReal.ofReal_toReal hMx_lt.ne]
      calc
        ENNReal.ofReal (Φstar x (‖w x‖ / K))
            ≤ ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star + 1 / 2 * ρ ^ (-ℓstar) * Λx) :=
              ENNReal.ofReal_le_ofReal hpt_real
        _ = ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star) +
              ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) * (M x) ^ θ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              rw [show 1 / 2 * ρ ^ (-ℓstar) * Λx =
                  (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) * (M x).toReal ^ θ by dsimp [Λx]; ring,
                ENNReal.ofReal_mul (by positivity), hM_eq]
    have hmod_w_le :
        ∫⁻ x, ENNReal.ofReal (Φstar x (‖w x‖ / K)) ∂(volume.restrict Ω) ≤ 1 := by
      have hM_const_eq : ENNReal.ofReal (TauCeti.maximalFunctionConst d θ).toReal =
          TauCeti.maximalFunctionConst d θ :=
        ENNReal.ofReal_toReal (TauCeti.maximalFunctionConst_ne_top d θ)
      have hρ_pow : C₂star * volume.real Ω + I_Λ ≤ ρ ^ ℓstar := by
        have h1 : C₂star * volume.real Ω + I_Λ ≤ ρ := by dsimp [ρ]; linarith
        have h2 : ρ ≤ ρ ^ ℓstar := by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hρ_ge1 hℓstar1.le
        exact h1.trans h2
      have hfinal_real :
          1 / 2 * ρ ^ (-ℓstar) * C₂star * volume.real Ω +
            1 / 2 * ρ ^ (-ℓstar) * I_Λ ≤ 1 := by
        have hpos_pow : 0 < ρ ^ ℓstar := Real.rpow_pos_of_pos hρ_pos ℓstar
        have h1 : ρ ^ (-ℓstar) * (C₂star * volume.real Ω + I_Λ) ≤ 1 := by
          rw [Real.rpow_neg hρ_pos.le, inv_mul_le_iff₀ hpos_pow, mul_one]
          exact hρ_pow
        linarith
      calc
        ∫⁻ x, ENNReal.ofReal (Φstar x (‖w x‖ / K)) ∂(volume.restrict Ω)
            ≤ ∫⁻ x, (ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star) +
                ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) * (M x) ^ θ)
                ∂(volume.restrict Ω) := lintegral_mono_ae hae_mod
        _ = ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star) * volume Ω +
              ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) *
                ∫⁻ x in Ω, (M x) ^ θ ∂volume := by
              rw [lintegral_add_left measurable_const, lintegral_const,
                Measure.restrict_apply_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        _ ≤ ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star) * volume Ω +
              ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * K_max ^ θ) *
                TauCeti.maximalFunctionConst d θ := by
              refine add_le_add le_rfl (mul_le_mul_right ?_ _)
              exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans hM_int
        _ = ENNReal.ofReal (1 / 2 * ρ ^ (-ℓstar) * C₂star * volume.real Ω +
              1 / 2 * ρ ^ (-ℓstar) * I_Λ) := by
              rw [← hM_const_eq, ← ENNReal.ofReal_toReal hΩ_fin, ← Measure.real,
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1; dsimp [I_Λ]; ring
        _ ≤ 1 := (ENNReal.ofReal_le_ofReal hfinal_real).trans_eq ENNReal.ofReal_one
    let Knn : ℝ≥0 := ⟨K, hK_pos.le⟩
    have hKnn_pos : 0 < Knn := hK_pos
    have hen_w_le : eMusielakLuxemburgNorm Φstar (⇑w) (volume.restrict Ω) ≤ (Knn : ℝ≥0∞) :=
      (eMusielakLuxemburgNorm_le_coe_iff hΦstar w.aestronglyMeasurable hKnn_pos).2 hmod_w_le
    have hae_uw : (⇑u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict Ω] (lam₀ * r) • ⇑w := by
      filter_upwards [FractionalMusielakSobolev.coeFn_smul lam₀⁻¹ v,
        FractionalMusielakSobolev.coeFn_smul r⁻¹ u] with x hx1 hx2
      dsimp only [w, v, Pi.smul_apply, smul_eq_mul] at hx1 hx2 ⊢
      rw [hx1, hx2]
      field_simp [hlam₀_pos.ne', hr_pos.ne']
    have hen_u_le : eMusielakLuxemburgNorm Φstar (⇑u) (volume.restrict Ω) ≤
        ENNReal.ofReal (K * lam₀ * r) := by
      rw [eMusielakLuxemburgNorm_congr_ae hae_uw, eMusielakLuxemburgNorm_const_smul hΦstar,
        Real.eNorm_of_nonneg (mul_nonneg hlam₀_pos.le hr_pos.le)]
      calc
        ENNReal.ofReal (lam₀ * r) * eMusielakLuxemburgNorm Φstar (⇑w) (volume.restrict Ω)
            ≤ ENNReal.ofReal (lam₀ * r) * (Knn : ℝ≥0∞) := mul_le_mul_right hen_w_le _
        _ = ENNReal.ofReal (K * lam₀ * r) := by
              rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              change lam₀ * r * K = K * lam₀ * r
              ring
    refine ⟨⟨u.aestronglyMeasurable, hen_u_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [musielakLuxemburgNorm_def]
    calc
      (eMusielakLuxemburgNorm Φstar (⇑u) (volume.restrict Ω)).toReal
          ≤ (ENNReal.ofReal (K * lam₀ * r)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hen_u_le
      _ = K * lam₀ * r := ENNReal.toReal_ofReal (by positivity)
      _ ≤ K * lam₀ * ‖u‖ := mul_le_mul_of_nonneg_left hr_le_norm (by positivity)

private noncomputable def criticalEmbeddingLinMap {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))]
    {C : ℝ}
    (hmem : ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
      MemGenMusielakOrlicz (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) u
        (volume.restrict Ω) ∧
      musielakLuxemburgNorm (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) u
        (volume.restrict Ω) ≤ C * ‖u‖) :
    FractionalMusielakSobolev (n + 1) s G Ω →ₗ[ℝ]
      MusielakOrliczSpace ℝ (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))
        (volume.restrict Ω) where
  toFun u := (hmem u).1.toMusielakOrliczSpace u
  map_add' u v := by
    apply MusielakOrliczSpace.ext
    refine (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (u + v)).1).trans ?_
    refine (FractionalMusielakSobolev.coeFn_add u v).trans ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem u).1,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem v).1,
      MusielakOrliczSpace.coeFn_add ((hmem u).1.toMusielakOrliczSpace u)
        ((hmem v).1.toMusielakOrliczSpace v)] with x hu hv hadd
    rw [hadd, Pi.add_apply, Pi.add_apply, hu, hv]
  map_smul' c u := by
    apply MusielakOrliczSpace.ext
    refine (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (c • u)).1).trans ?_
    refine (FractionalMusielakSobolev.coeFn_smul c u).trans ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem u).1,
      MusielakOrliczSpace.coeFn_smul c ((hmem u).1.toMusielakOrliczSpace u)] with x hu hsm
    rw [RingHom.id_apply, hsm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu]

/-- **Uniform critical continuous linear embedding operator family**: extracts a single uniform
operator-norm bound `C > 0` across all two-point kernels `G` meeting `(ℓ, m)`, `(C₁, C₂)`, and
`TwoPointA1` on `Ω`. -/
theorem exists_uniform_criticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ)
        [Fact (IsGenNFunction (uncurryTwoPoint G))]
        [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))],
        HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m →
        UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂ →
        TwoPointA1 (n + 1) Ω G β →
        ∃ T : FractionalMusielakSobolev (n + 1) s G Ω →L[ℝ]
            MusielakOrliczSpace ℝ (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))
              (volume.restrict Ω),
          (∀ u, ‖T u‖ ≤ C * ‖u‖) ∧
          (∀ u, (T u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Ω] ⇑u) := by
  obtain ⟨C, hC_pos, hC⟩ := fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
  refine ⟨C, hC_pos, fun G _ _ hsc hb ha1 ↦ ?_⟩
  let hmem := hC G hsc hb ha1
  let L := criticalEmbeddingLinMap hmem
  have hL : ∀ u, ‖L u‖ ≤ C * ‖u‖ := fun u ↦ by
    change ‖(hmem u).1.toMusielakOrliczSpace u‖ ≤ C * ‖u‖
    rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
    exact (hmem u).2
  let T := LinearMap.mkContinuous L C hL
  refine ⟨T, fun u ↦ (T.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (LinearMap.mkContinuous_norm_le L hC_pos.le hL) (norm_nonneg u)),
    fun u ↦ MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem u).1⟩

/-- **Critical Sobolev embedding continuous linear map** `W^{s, G}(Ω) →L[ℝ] L^{\widehat{G}_x^*}(Ω)`
on a bounded Lipschitz domain `Ω ⊆ ℝ^{n + 1}`. -/
def criticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β) :
    FractionalMusielakSobolev (n + 1) s G Ω →L[ℝ]
      MusielakOrliczSpace ℝ (fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))
        (volume.restrict Ω) :=
  let h := fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
  LinearMap.mkContinuous (criticalEmbeddingLinMap (h.choose_spec.2 G hsc hb ha1)) h.choose
    fun u ↦ by
      change ‖(h.choose_spec.2 G hsc hb ha1 u).1.toMusielakOrliczSpace u‖ ≤ h.choose * ‖u‖
      rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
      exact (h.choose_spec.2 G hsc hb ha1 u).2

@[simp]
theorem coeFn_criticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    (u : FractionalMusielakSobolev (n + 1) s G Ω) :
    (criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Ω] ⇑u :=
  let h := fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (h.choose_spec.2 G hsc hb ha1 u).1

theorem norm_criticalEmbeddingCLM_apply_le
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    (u : FractionalMusielakSobolev (n + 1) s G Ω) :
    ‖criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1 u‖ ≤
      (fractionalMusielakSobolev_continuous_embedding_bounded
        hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1).choose * ‖u‖ := by
  let h := fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
  change ‖(h.choose_spec.2 G hsc hb ha1 u).1.toMusielakOrliczSpace u‖ ≤ h.choose * ‖u‖
  rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
  exact (h.choose_spec.2 G hsc hb ha1 u).2

theorem criticalEmbeddingCLM_injective
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    [Fact (IsGenNFunction fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β) :
    Function.Injective (criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1) := by
  intro u v huv
  apply FractionalMusielakSobolev.ext
  have hae : (criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1 u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Ω]
      (criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
        hsc hb ha1 v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) := by
    rw [huv]
  exact (coeFn_criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1 u).symm.trans (hae.trans (coeFn_criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm
      hm_crit hC₁ hC₁₂ hβ0 hβ1 hsc hb ha1 v))

end BoundedContinuousEmbedding

/-! ### 2. Subcritical continuous and compact embeddings -/

section SubcriticalCompactEmbedding

private lemma bounded_subcritical_pointwise_dom {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {s ℓ m C₁ C₂ : ℝ} (hs0 : 0 < s) (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    (hG : IsGenNFunction (uncurryTwoPoint G))
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} (hA : IsGenNFunction A)
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) :
    ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ x ∈ Ω, ∀ t : ℝ,
      A x t ≤ M_A + fracSobolevConjugate (n + 1) s (diagTrace G x) t := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  let Φstar := fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)
  have hΦstar : IsGenNFunction Φstar :=
    isGenNFunction_diagTrace_fracSobolevConjugate hs0 hℓ hℓm hm_crit hG hsc
  have hsc_star := hsc.diagTrace_univ.fracSobolevConjugate (Nat.succ_pos n) hs0 hG.diagTrace hℓ0
    hℓm hm_crit
  have hb_star := hsc.diagTrace_univ.fracSobolevConjugate_unitBoundsOn (Nat.succ_pos n) hs0
    hG.diagTrace hℓ0 hℓm hm_crit hb.diagTrace_univ
  obtain ⟨T, hT_nn, hT⟩ := hsg 1 zero_lt_one 1 zero_lt_one
  let ℓstar := fracSobolevConjugateExp (n + 1) s ℓ
  let mstar := fracSobolevConjugateExp (n + 1) s m
  let C₂star := max 1 ((fracSobolevConjugateExp (n + 1) s ℓ *
    min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m))) ^ (-fracSobolevConjugateExp (n + 1) s m))
  let M_A : ℝ := C₂star * simonenkoUpper ℓstar mstar T
  have hC₂star_pos : 0 < C₂star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_A_nn : 0 ≤ M_A := mul_nonneg hC₂star_pos.le (simonenkoUpper_nonneg _ _ hT_nn)
  refine ⟨M_A, hM_A_nn, fun x hx t ↦ ?_⟩
  rcases le_or_gt T |t| with ht | ht
  · have h1 := hT x hx t ht
    rw [one_mul, one_mul] at h1
    exact h1.trans (le_add_of_nonneg_left hM_A_nn)
  · have h1 : A x t ≤ A x T := by
      rw [← (hA.isNFunction x).abs t]
      exact (hA.isNFunction x).strictMonoOn_Ici.monotoneOn (abs_nonneg t) hT_nn ht.le
    have h2 : A x T ≤ Φstar x T := by
      have hT_abs : T ≤ |T| := by rw [abs_of_nonneg hT_nn]
      simpa [one_mul] using hT x hx T hT_abs
    have h3 : Φstar x T ≤ M_A := by
      simpa [abs_of_nonneg hT_nn, M_A, C₂star, ℓstar, mstar] using
        (hsc_star.sandwich_of_unitBounds hΦstar hb_star (mem_univ x) T).2
    exact (h1.trans (h2.trans h3)).trans (le_add_of_nonneg_right ((hΦstar.isNFunction x).nonneg t))

private lemma subcritical_mem_and_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [hA : Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) :
    ∃ C_A : ℝ, 0 < C_A ∧ ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
      MemGenMusielakOrlicz A u (volume.restrict Ω) ∧
        musielakLuxemburgNorm A u (volume.restrict Ω) ≤ C_A * ‖u‖ := by
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  let Φstar := fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)
  have hΦstar : IsGenNFunction Φstar :=
    isGenNFunction_diagTrace_fracSobolevConjugate hs0 hℓ hℓm hm_crit hG.out hsc
  have : Fact (IsGenNFunction Φstar) := ⟨hΦstar⟩
  have hsc_star := hsc.diagTrace_univ.fracSobolevConjugate (Nat.succ_pos n) hs0 hG.out.diagTrace
    hℓ0 hℓm hm_crit
  let ℓstar := fracSobolevConjugateExp (n + 1) s ℓ
  let mstar := fracSobolevConjugateExp (n + 1) s m
  have hℓstar : 0 < ℓstar :=
    fracSobolevConjugateExp_pos hs0 hℓ0 ((mul_le_mul_of_nonneg_left hℓm hs0.le).trans_lt hm_crit)
  have hℓm_star : ℓstar ≤ mstar := fracSobolevConjugateExp_mono hs0 hℓ0 hℓm hm_crit
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  let C_crit : ℝ := (fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1).choose
  let T_crit := criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1
  have hT_norm : ∀ w, ‖T_crit w‖ ≤ C_crit * ‖w‖ :=
    norm_criticalEmbeddingCLM_apply_le hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1
  have hC_crit_nn : 0 ≤ C_crit :=
    (fractionalMusielakSobolev_continuous_embedding_bounded
      hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1).choose_spec.1.le
  obtain ⟨M_A, hM_A_nn, hMA⟩ :=
    bounded_subcritical_pointwise_dom hs0 hℓ hℓm hm_crit hG.out hsc hb hA.out hsg
  have hS : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω := ae_restrict_mem hΩ_lip.isOpen.measurableSet
  have hint_star : ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
      Integrable (fun x ↦ Φstar x ‖u x‖) (volume.restrict Ω) ∧
      ∫ x, Φstar x ‖u x‖ ∂(volume.restrict Ω) ≤ simonenkoUpper ℓstar mstar (C_crit * ‖u‖) := by
    intro u
    have hi_T := integrable_of_memGenMusielakOrlicz hΦstar hsc_star
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_crit u))
    have hae : (fun x ↦ Φstar x ‖u x‖) =ᵐ[volume.restrict Ω]
        fun x ↦ Φstar x ‖(T_crit u) x‖ :=
      (coeFn_criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
        hsc hb ha1 u).mono fun x hx ↦ by dsimp only; rw [hx]
    refine ⟨hi_T.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, ← musielakIntegral_def]
    have hle1 := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar hℓm_star
      hsc_star (T_crit u)
    have hle2 : simonenkoUpper ℓstar mstar ‖T_crit u‖ ≤
        simonenkoUpper ℓstar mstar (C_crit * ‖u‖) := by
      rcases le_or_gt (C_crit * ‖u‖) 1 with h1 | h1
      · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (norm_nonneg _) ((hT_norm u).trans h1),
          simonenkoUpper_of_le_one hℓstar hℓm_star (mul_nonneg hC_crit_nn (norm_nonneg _)) h1]
        exact Real.rpow_le_rpow (norm_nonneg _) (hT_norm u) hℓstar.le
      · rw [simonenkoUpper_of_one_le hℓm_star h1.le]
        rcases le_or_gt ‖T_crit u‖ 1 with h2 | h2
        · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (norm_nonneg _) h2]
          exact (Real.rpow_le_one (norm_nonneg _) h2 hℓstar.le).trans
            (Real.one_le_rpow h1.le (hℓstar.trans_le hℓm_star).le)
        · rw [simonenkoUpper_of_one_le hℓm_star h2.le]
          exact Real.rpow_le_rpow (norm_nonneg _) (hT_norm u) (hℓstar.trans_le hℓm_star).le
    exact hle1.trans hle2
  have hint_A : ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
      Integrable (fun x ↦ A x ‖u x‖) (volume.restrict Ω) ∧
      ∫ x, A x ‖u x‖ ∂(volume.restrict Ω) ≤
        M_A * volume.real Ω + simonenkoUpper ℓstar mstar (C_crit * ‖u‖) := by
    intro u
    have hdom_int : Integrable (fun x ↦ M_A + Φstar x ‖u x‖) (volume.restrict Ω) :=
      (integrable_const M_A).add (hint_star u).1
    have hae_le : ∀ᵐ x ∂(volume.restrict Ω), A x ‖u x‖ ≤ M_A + Φstar x ‖u x‖ :=
      hS.mono fun x hx ↦ hMA x hx ‖u x‖
    have hA_int : Integrable (fun x ↦ A x ‖u x‖) (volume.restrict Ω) := by
      refine hdom_int.mono
        (hA.out.aestronglyMeasurable_comp u.aestronglyMeasurable.norm) (hae_le.mono fun x hx ↦ ?_)
      have h0 : 0 ≤ A x ‖u x‖ := (hA.out.isNFunction x).nonneg _
      have h1 : 0 ≤ M_A + Φstar x ‖u x‖ := add_nonneg hM_A_nn ((hΦstar.isNFunction x).nonneg _)
      rwa [Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
    refine ⟨hA_int, (integral_mono_ae hA_int hdom_int hae_le).trans ?_⟩
    rw [integral_add (integrable_const M_A) (hint_star u).1, integral_const, smul_eq_mul,
      Measure.real_def, mul_comm M_A]
    exact add_le_add (by simp [Measure.real_def, mul_comm]) (hint_star u).2
  let K_unit : ℝ := M_A * volume.real Ω + simonenkoUpper ℓstar mstar C_crit
  let R : ℝ := max 1 K_unit
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  refine ⟨R, hR_pos, fun u ↦ ?_⟩
  have hmem : MemGenMusielakOrlicz A (⇑u) (volume.restrict Ω) :=
    MemGenMusielakOrlicz.of_integrable hA.out u.aestronglyMeasurable (hint_A u).1
  refine ⟨hmem, ?_⟩
  by_cases hu : u = 0
  · subst hu
    have hae0 : (⇑(0 : FractionalMusielakSobolev (n + 1) s G Ω) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Ω] 0 :=
      FractionalMusielakSobolev.coeFn_zero
    rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae0,
      eMusielakLuxemburgNorm_zero hA.out, ENNReal.toReal_zero, norm_zero, mul_zero]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
    let w : FractionalMusielakSobolev (n + 1) s G Ω := ‖u‖⁻¹ • u
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hw_int_bound : ∫ x, A x ‖w x‖ ∂(volume.restrict Ω) ≤ R := by
      have h := (hint_A w).2
      rw [hw_norm, mul_one] at h
      exact h.trans (le_max_right _ _)
    have hpt : ∀ x, A x (‖w x‖ / R) ≤ R⁻¹ * A x ‖w x‖ := fun x ↦ by
      have hconv := (hA.out.isNFunction x).convexOn.2 (mem_univ (0 : ℝ)) (mem_univ ‖w x‖)
        (sub_nonneg.2 (inv_le_one_of_one_le₀ hR_ge1)) (inv_nonneg.2 hR_pos.le)
        (sub_add_cancel 1 R⁻¹)
      simp only [smul_eq_mul, mul_zero, (hA.out.isNFunction x).map_zero, zero_add] at hconv
      simpa only [div_eq_inv_mul, mul_comm] using hconv
    have hdiv_int : Integrable (fun x ↦ A x (‖w x‖ / R)) (volume.restrict Ω) := by
      refine ((hint_A w).1.const_mul R⁻¹).mono
        (hA.out.aestronglyMeasurable_comp (w.aestronglyMeasurable.norm.mul_const _))
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg ((hA.out.isNFunction x).nonneg _),
        Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hR_pos.le)
          ((hA.out.isNFunction x).nonneg _))]
      exact hpt x
    have hw_scaled_le : ∫ x, A x (‖w x‖ / R) ∂(volume.restrict Ω) ≤ 1 := by
      calc ∫ x, A x (‖w x‖ / R) ∂(volume.restrict Ω)
          ≤ ∫ x, R⁻¹ * A x ‖w x‖ ∂(volume.restrict Ω) :=
            integral_mono hdiv_int ((hint_A w).1.const_mul R⁻¹) hpt
        _ = R⁻¹ * ∫ x, A x ‖w x‖ ∂(volume.restrict Ω) := integral_const_mul _ _
        _ ≤ R⁻¹ * R := mul_le_mul_of_nonneg_left hw_int_bound (inv_nonneg.2 hR_pos.le)
        _ = 1 := inv_mul_cancel₀ hR_pos.ne'
    have hnorm_w_le : musielakLuxemburgNorm A (⇑w) (volume.restrict Ω) ≤ R := by
      let Rnn : ℝ≥0 := ⟨R, hR_pos.le⟩
      have hRnn : 0 < Rnn := hR_pos
      have hl : ∫⁻ x, ENNReal.ofReal (A x (‖w x‖ / (Rnn : ℝ))) ∂(volume.restrict Ω) ≤ 1 := by
        change ∫⁻ x, ENNReal.ofReal (A x (‖w x‖ / R)) ∂(volume.restrict Ω) ≤ 1
        rw [← ofReal_integral_eq_lintegral_ofReal hdiv_int
          (ae_of_all _ fun x ↦ (hA.out.isNFunction x).nonneg _)]
        exact (ENNReal.ofReal_le_ofReal hw_scaled_le).trans_eq ENNReal.ofReal_one
      have he := (eMusielakLuxemburgNorm_le_coe_iff hA.out w.aestronglyMeasurable hRnn).2 hl
      rw [musielakLuxemburgNorm_def]
      exact (ENNReal.toReal_mono ENNReal.coe_ne_top he).trans_eq (ENNReal.coe_toReal Rnn)
    have hae_uw : ⇑u =ᵐ[volume.restrict Ω] ‖u‖ • ⇑w := by
      filter_upwards [FractionalMusielakSobolev.coeFn_smul ‖u‖⁻¹ u] with x hx
      dsimp only [w, Pi.smul_apply, smul_eq_mul]
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hu_pos.ne']
    rw [musielakLuxemburgNorm_def, eMusielakLuxemburgNorm_congr_ae hae_uw,
      ← musielakLuxemburgNorm_def, musielakLuxemburgNorm_const_smul hA.out,
      Real.norm_of_nonneg hu_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hnorm_w_le hu_pos.le

private noncomputable def subcriticalEmbeddingLinMap {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))} {s : ℝ}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [Fact (IsGenNFunction A)]
    {C : ℝ}
    (hmem : ∀ u : FractionalMusielakSobolev (n + 1) s G Ω,
      MemGenMusielakOrlicz A u (volume.restrict Ω) ∧
      musielakLuxemburgNorm A u (volume.restrict Ω) ≤ C * ‖u‖) :
    FractionalMusielakSobolev (n + 1) s G Ω →ₗ[ℝ]
      MusielakOrliczSpace ℝ A (volume.restrict Ω) where
  toFun u := (hmem u).1.toMusielakOrliczSpace u
  map_add' u v := by
    apply MusielakOrliczSpace.ext
    refine (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (u + v)).1).trans ?_
    refine (FractionalMusielakSobolev.coeFn_add u v).trans ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem u).1,
      MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem v).1,
      MusielakOrliczSpace.coeFn_add ((hmem u).1.toMusielakOrliczSpace u)
        ((hmem v).1.toMusielakOrliczSpace v)] with x hu hv hadd
    rw [hadd, Pi.add_apply, Pi.add_apply, hu, hv]
  map_smul' c u := by
    apply MusielakOrliczSpace.ext
    refine (MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (c • u)).1).trans ?_
    refine (FractionalMusielakSobolev.coeFn_smul c u).trans ?_
    filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem u).1,
      MusielakOrliczSpace.coeFn_smul c ((hmem u).1.toMusielakOrliczSpace u)] with x hu hsm
    rw [RingHom.id_apply, hsm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu]

/-- **Subcritical continuous linear embedding** `W^{s, G}(Ω) →L[ℝ] L^A(Ω)` for any generalized
$N$-function `A` satisfying `EssentialSlowGrowthOn Ω A \widehat{G}_x^*` on a bounded Lipschitz
domain `Ω ⊆ ℝ^{n + 1}` (requiring neither scaling nor near-zero bounds on `A`). -/
def subcriticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) :
    FractionalMusielakSobolev (n + 1) s G Ω →L[ℝ]
      MusielakOrliczSpace ℝ A (volume.restrict Ω) :=
  let h := subcritical_mem_and_bound hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1 hsg
  LinearMap.mkContinuous (subcriticalEmbeddingLinMap h.choose_spec.2) h.choose fun u ↦ by
    change ‖(h.choose_spec.2 u).1.toMusielakOrliczSpace u‖ ≤ h.choose * ‖u‖
    rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
    exact (h.choose_spec.2 u).2

@[simp]
theorem coeFn_subcriticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))
    (u : FractionalMusielakSobolev (n + 1) s G Ω) :
    (subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1 hsg u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume.restrict Ω] ⇑u :=
  let h := subcritical_mem_and_bound hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1 hsg
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (h.choose_spec.2 u).1

private lemma fractionalMusielakSobolev_integrable_of_bounded {d : ℕ} {s C₁ C₂ ℓ m : ℝ}
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m)
    {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : Bornology.IsBounded Ω)
    (u : FractionalMusielakSobolev d s G Ω) :
    Integrable (⇑u) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have hcomp_bd := hsc.diagTrace_univ.genComplement_unitBounds hG.out.diagTrace hℓ hℓm
    hb.diagTrace_univ
  let Ccomp : ℝ := max 1 ((C₁⁻¹) ^ (1 / (ℓ - 1)))
  let χΩ : MusielakOrliczSpace ℝ (genComplement (diagTrace G)) (volume.restrict Ω) :=
    MusielakOrliczSpace.indicatorConstOfBdd MeasurableSet.univ
      (measure_ne_top (volume.restrict Ω) _) (1 : ℝ) ⟨Ccomp, fun x _ ↦ by
        rw [norm_one]
        exact (hcomp_bd.2.2 x (mem_univ x)).2⟩
  have hint := MusielakOrliczSpace.integrable_mul u.toMusielakOrlicz χΩ
  have hae : (fun x ↦ u.toMusielakOrlicz x * χΩ x) =ᵐ[volume.restrict Ω] ⇑u := by
    filter_upwards [MusielakOrliczSpace.coeFn_indicatorConstOfBdd
      (Φ := genComplement (diagTrace G)) MeasurableSet.univ (measure_ne_top (volume.restrict Ω) _)
      (1 : ℝ) ⟨Ccomp, fun x _ ↦ by
        rw [norm_one]; exact (hcomp_bd.2.2 x (mem_univ x)).2⟩] with x hx
    rw [hx, indicator_univ, mul_one, FractionalMusielakSobolev.coeFn_def]
  exact hint.congr hae

/-- **Subcritical compact embedding in `MusielakOrliczSpace`**: on a bounded Lipschitz domain
`Ω ⊆ ℝ^{n + 1}`, every norm-bounded sequence `(u k)` in `W^{s, G}(Ω)` admits a subsequence whose
image under `subcriticalEmbeddingCLM` (`A ≺≺_Ω \widehat{G}_x^*`) converges strongly in `L^A(Ω)`.
-/
theorem compactEmbedding_of_essentialSlowGrowthOn
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [hG : Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [hA : Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x))
    {u : ℕ → FractionalMusielakSobolev (n + 1) s G Ω} (hbdd : ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R) :
    ∃ u₀ : FractionalMusielakSobolev (n + 1) s G Ω, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k ↦
        subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
          hsc hb ha1 hsg (u (φ k))) atTop
        (𝓝 (subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
          hsc hb ha1 hsg u₀)) := by
  obtain ⟨R, hR⟩ := hbdd
  have hℓ0 : 0 < ℓ := zero_lt_one.trans hℓ
  let Φstar := fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)
  have hΦstar : IsGenNFunction Φstar :=
    isGenNFunction_diagTrace_fracSobolevConjugate hs0 hℓ hℓm hm_crit hG.out hsc
  have : Fact (IsGenNFunction Φstar) := ⟨hΦstar⟩
  have hsc_star := hsc.diagTrace_univ.fracSobolevConjugate (Nat.succ_pos n) hs0 hG.out.diagTrace
    hℓ0 hℓm hm_crit
  have hb_star := hsc.diagTrace_univ.fracSobolevConjugate_unitBoundsOn (Nat.succ_pos n) hs0
    hG.out.diagTrace hℓ0 hℓm hm_crit hb.diagTrace_univ
  let ℓstar := fracSobolevConjugateExp (n + 1) s ℓ
  let mstar := fracSobolevConjugateExp (n + 1) s m
  have hℓstar : 0 < ℓstar :=
    fracSobolevConjugateExp_pos hs0 hℓ0 ((mul_le_mul_of_nonneg_left hℓm hs0.le).trans_lt hm_crit)
  have hℓm_star : ℓstar ≤ mstar := fracSobolevConjugateExp_mono hs0 hℓ0 hℓm hm_crit
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  obtain ⟨u₀, φ₁, hφ₁, hw₁⟩ := FractionalMusielakSobolev.exists_subseq_weak_tendsto hℓ hℓm hsc
    ⟨R, hR⟩
  obtain ⟨φ₂, hφ₂, w₀, hw₀_lp, hL1⟩ := FractionalMusielakSobolev.exists_subseq_tendsto_L1 hs0 hℓ hℓm
    hsc hb hΩ_lip.isOpen hΩ_bdd (u := fun k ↦ u (φ₁ k)) ⟨R, fun k ↦ hR (φ₁ k)⟩
  have hmeas : TendstoInMeasure (volume.restrict Ω) (fun k ↦ ⇑(u (φ₁ (φ₂ k)))) atTop w₀ :=
    tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top one_ne_zero ENNReal.one_ne_top hL1
  obtain ⟨φ₃, hφ₃, hae_w₀⟩ := hmeas.exists_seq_tendsto_ae
  let φ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hφ : StrictMono φ := hφ₁.comp (hφ₂.comp hφ₃)
  have hφ₂₃ : StrictMono (φ₂ ∘ φ₃) := hφ₂.comp hφ₃
  have hw_sub : Tendsto (fun k ↦
      toWeakSpace ℝ (FractionalMusielakSobolev (n + 1) s G Ω) (u (φ k))) atTop
      (𝓝 (toWeakSpace ℝ (FractionalMusielakSobolev (n + 1) s G Ω) u₀)) :=
    hw₁.comp hφ₂₃.tendsto_atTop
  have hw_orlicz := FractionalMusielakSobolev.tendsto_toWeakSpace_toMusielakOrlicz hw_sub
  have hw₀_int : Integrable w₀ (volume.restrict Ω) := hw₀_lp.integrable le_rfl
  have hu₀_int : Integrable (⇑u₀) (volume.restrict Ω) :=
    fractionalMusielakSobolev_integrable_of_bounded hℓ hℓm hsc hb hΩ_bdd u₀
  have hw₀_eq_u₀ : w₀ =ᵐ[volume.restrict Ω] ⇑u₀ := by
    refine Integrable.ae_eq_of_forall_setIntegral_eq w₀ (⇑u₀) hw₀_int hu₀_int fun S hS _ ↦ ?_
    have hcomp_bd := hsc.diagTrace_univ.genComplement_unitBounds hG.out.diagTrace hℓ hℓm
      hb.diagTrace_univ
    let Ccomp : ℝ := max 1 ((C₁⁻¹) ^ (1 / (ℓ - 1)))
    let χS : MusielakOrliczSpace ℝ (genComplement (diagTrace G)) (volume.restrict Ω) :=
      MusielakOrliczSpace.indicatorConstOfBdd hS (measure_ne_top (volume.restrict Ω) S)
        (1 : ℝ) ⟨Ccomp, fun x _ ↦ by
          rw [norm_one]
          exact (hcomp_bd.2.2 x (mem_univ x)).2⟩
    let Λ : StrongDual ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Ω)) :=
      (MusielakOrliczSpace.dualityPairing (E := ℝ) (Φ := diagTrace G)
        (μ := volume.restrict Ω)).flip χS
    have hΛ_cont : Continuous (fun w :
        WeakSpace ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Ω)) ↦
        WeakSpace.pairing ℝ (MusielakOrliczSpace ℝ (diagTrace G) (volume.restrict Ω)) w Λ) :=
      LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) Λ
    have hweak_int : Tendsto (fun k ↦ Λ ((u (φ k)).toMusielakOrlicz)) atTop
        (𝓝 (Λ u₀.toMusielakOrlicz)) :=
      (hΛ_cont.tendsto (toWeakSpace ℝ _ u₀.toMusielakOrlicz)).comp hw_orlicz
    have hΛ_eq : ∀ w : FractionalMusielakSobolev (n + 1) s G Ω,
        Λ w.toMusielakOrlicz = ∫ x in S, w x ∂(volume.restrict Ω) := fun w ↦ by
      change MusielakOrliczSpace.dualityPairing w.toMusielakOrlicz χS =
        ∫ x in S, w x ∂(volume.restrict Ω)
      rw [MusielakOrliczSpace.dualityPairing_apply]
      have hae : (fun x ↦ ⟪w.toMusielakOrlicz x, χS x⟫) =ᵐ[volume.restrict Ω]
          S.indicator (⇑w) := by
        filter_upwards [MusielakOrliczSpace.coeFn_indicatorConstOfBdd
          (Φ := genComplement (diagTrace G)) hS (measure_ne_top (volume.restrict Ω) S)
          (1 : ℝ) ⟨Ccomp, fun x _ ↦ by
            rw [norm_one]; exact (hcomp_bd.2.2 x (mem_univ x)).2⟩] with x hx
        rw [RCLike.inner_apply, conj_trivial, hx, FractionalMusielakSobolev.coeFn_def]
        by_cases hxS : x ∈ S <;> simp [hxS]
      rw [integral_congr_ae hae, integral_indicator hS]
    have hL1_int : Tendsto (fun k ↦ ∫ x in S, (u (φ k)) x ∂(volume.restrict Ω)) atTop
        (𝓝 (∫ x in S, w₀ x ∂(volume.restrict Ω))) := by
      have hL1_sub : Tendsto (fun k ↦ eLpNorm (⇑(u (φ k)) - w₀) 1 (volume.restrict Ω)) atTop
          (𝓝 0) := hL1.comp hφ₃.tendsto_atTop
      have hdiff_lim : Tendsto (fun k ↦
          ∫ x in S, (⇑(u (φ k)) x - w₀ x) ∂(volume.restrict Ω)) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun k ↦ ?_)
          (by simpa only [ENNReal.toReal_zero] using
            (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1_sub)
        have hu_int := fractionalMusielakSobolev_integrable_of_bounded hℓ hℓm hsc hb hΩ_bdd
          (u (φ k))
        have hsub_int : Integrable (⇑(u (φ k)) - w₀) (volume.restrict Ω) := hu_int.sub hw₀_int
        have h1 : ‖∫ x in S, (u (φ k) x - w₀ x) ∂(volume.restrict Ω)‖ ≤
            ∫ x in S, ‖u (φ k) x - w₀ x‖ ∂(volume.restrict Ω) := norm_integral_le_integral_norm _
        have h2 : ∫ x in S, ‖u (φ k) x - w₀ x‖ ∂(volume.restrict Ω) ≤
            ∫ x, ‖u (φ k) x - w₀ x‖ ∂(volume.restrict Ω) :=
          setIntegral_le_integral hsub_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
        have h3 : ∫ x, ‖u (φ k) x - w₀ x‖ ∂(volume.restrict Ω) =
            (eLpNorm (⇑(u (φ k)) - w₀) 1 (volume.restrict Ω)).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
            ← integral_norm_eq_lintegral_eNorm hsub_int.aestronglyMeasurable]
          rfl
        exact h1.trans (h2.trans_eq h3)
      have h_eq_sub : ∀ k, ∫ x in S, (u (φ k)) x ∂(volume.restrict Ω) =
          ∫ x in S, (⇑(u (φ k)) x - w₀ x) ∂(volume.restrict Ω) +
          ∫ x in S, w₀ x ∂(volume.restrict Ω) := fun k ↦ by
        have hu_int : IntegrableOn (⇑(u (φ k))) S (volume.restrict Ω) :=
          (fractionalMusielakSobolev_integrable_of_bounded hℓ hℓm hsc hb hΩ_bdd
            (u (φ k))).integrableOn
        have hsub_int : IntegrableOn (fun x ↦ (u (φ k)) x - w₀ x) S (volume.restrict Ω) :=
          hu_int.sub hw₀_int.integrableOn
        have hadd := integral_add hsub_int hw₀_int.integrableOn
        rw [← hadd]
        exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
      simp_rw [h_eq_sub]
      simpa using hdiff_lim.add tendsto_const_nhds
    simp_rw [hΛ_eq] at hweak_int
    exact tendsto_nhds_unique hL1_int hweak_int
  have hae_u₀ : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun k ↦ (u (φ k)) x) atTop (𝓝 (u₀ x)) := by
    filter_upwards [hae_w₀, hw₀_eq_u₀] with x hx1 hx2
    simpa [hx2, φ] using hx1
  let T_crit := criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1
  let C_crit : ℝ := (fractionalMusielakSobolev_continuous_embedding_bounded
    hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1).choose
  have hT_norm : ∀ w, ‖T_crit w‖ ≤ C_crit * ‖w‖ :=
    norm_criticalEmbeddingCLM_apply_le hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
      hsc hb ha1
  have hC_crit_nn : 0 ≤ C_crit :=
    (fractionalMusielakSobolev_continuous_embedding_bounded
      hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1).choose_spec.1.le
  have hR_nn : 0 ≤ R := (norm_nonneg (u 0)).trans (hR 0)
  let C₂star := max 1 ((fracSobolevConjugateExp (n + 1) s ℓ *
    min ((C₂⁻¹) ^ (1 / ℓ)) ((C₂⁻¹) ^ (1 / m))) ^ (-fracSobolevConjugateExp (n + 1) s m))
  have hB_bdd : ∀ T : ℝ, 0 ≤ T → ∃ M : ℝ, ∀ x ∈ Ω, Φstar x T ≤ M := fun T hT_nn ↦
    ⟨C₂star * simonenkoUpper ℓstar mstar T, fun x _ ↦ by
      simpa [abs_of_nonneg hT_nn, C₂star, ℓstar, mstar] using
        (hsc_star.sandwich_of_unitBounds hΦstar hb_star (mem_univ x) T).2⟩
  have hint_star_of : ∀ w : FractionalMusielakSobolev (n + 1) s G Ω,
      Integrable (fun x ↦ Φstar x ‖w x‖) (volume.restrict Ω) ∧
      ∫ x, Φstar x ‖w x‖ ∂(volume.restrict Ω) ≤ simonenkoUpper ℓstar mstar (C_crit * ‖w‖) := by
    intro w
    have hi_T := integrable_of_memGenMusielakOrlicz hΦstar hsc_star
      (MusielakOrliczSpace.memGenMusielakOrlicz (T_crit w))
    have hae : (fun x ↦ Φstar x ‖w x‖) =ᵐ[volume.restrict Ω]
        fun x ↦ Φstar x ‖(T_crit w) x‖ :=
      (coeFn_criticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
        hsc hb ha1 w).mono fun x hx ↦ by dsimp only; rw [hx]
    refine ⟨hi_T.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, ← musielakIntegral_def]
    have hle1 := MusielakOrliczSpace.musielakIntegral_le_simonenkoUpper_norm hℓstar hℓm_star
      hsc_star (T_crit w)
    have hle2 : simonenkoUpper ℓstar mstar ‖T_crit w‖ ≤
        simonenkoUpper ℓstar mstar (C_crit * ‖w‖) := by
      rcases le_or_gt (C_crit * ‖w‖) 1 with h1 | h1
      · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (norm_nonneg _) ((hT_norm w).trans h1),
          simonenkoUpper_of_le_one hℓstar hℓm_star (mul_nonneg hC_crit_nn (norm_nonneg _)) h1]
        exact Real.rpow_le_rpow (norm_nonneg _) (hT_norm w) hℓstar.le
      · rw [simonenkoUpper_of_one_le hℓm_star h1.le]
        rcases le_or_gt ‖T_crit w‖ 1 with h2 | h2
        · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (norm_nonneg _) h2]
          exact (Real.rpow_le_one (norm_nonneg _) h2 hℓstar.le).trans
            (Real.one_le_rpow h1.le (hℓstar.trans_le hℓm_star).le)
        · rw [simonenkoUpper_of_one_le hℓm_star h2.le]
          exact Real.rpow_le_rpow (norm_nonneg _) (hT_norm w) (hℓstar.trans_le hℓm_star).le
    exact hle1.trans hle2
  have hS : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω := ae_restrict_mem hΩ_lip.isOpen.measurableSet
  have hu_bdd_mod : ∀ k, ∫ x, Φstar x ‖(u (φ k)) x‖ ∂(volume.restrict Ω) ≤
      simonenkoUpper ℓstar mstar (C_crit * R) := fun k ↦ by
    refine (hint_star_of (u (φ k))).2.trans ?_
    have hle : C_crit * ‖u (φ k)‖ ≤ C_crit * R :=
      mul_le_mul_of_nonneg_left (hR (φ k)) hC_crit_nn
    rcases le_or_gt (C_crit * R) 1 with h1 | h1
    · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (mul_nonneg hC_crit_nn (norm_nonneg _))
          (hle.trans h1),
        simonenkoUpper_of_le_one hℓstar hℓm_star (mul_nonneg hC_crit_nn hR_nn) h1]
      exact Real.rpow_le_rpow (mul_nonneg hC_crit_nn (norm_nonneg _)) hle hℓstar.le
    · rw [simonenkoUpper_of_one_le hℓm_star h1.le]
      rcases le_or_gt (C_crit * ‖u (φ k)‖) 1 with h2 | h2
      · rw [simonenkoUpper_of_le_one hℓstar hℓm_star (mul_nonneg hC_crit_nn (norm_nonneg _)) h2]
        exact (Real.rpow_le_one (mul_nonneg hC_crit_nn (norm_nonneg _)) h2 hℓstar.le).trans
          (Real.one_le_rpow h1.le (hℓstar.trans_le hℓm_star).le)
      · rw [simonenkoUpper_of_one_le hℓm_star h2.le]
        exact Real.rpow_le_rpow (mul_nonneg hC_crit_nn (norm_nonneg _)) hle
          (hℓstar.trans_le hℓm_star).le
  have hnorm_lim := tendsto_musielakLuxemburgNorm_sub_zero_of_ae_of_essentialSlowGrowthOn hS
    hA.out hΦstar hsg hB_bdd (fun k ↦ (u (φ k)).aestronglyMeasurable)
    (fun k ↦ (hint_star_of (u (φ k))).1)
    ⟨simonenkoUpper ℓstar mstar (C_crit * R), hu_bdd_mod⟩ u₀.aestronglyMeasurable
    (hint_star_of u₀).1 hae_u₀
  refine ⟨u₀, φ, hφ, tendsto_iff_norm_sub_tendsto_zero.2 ?_⟩
  let T_sub := subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1 hsg
  have heq_norm : (fun k ↦ ‖T_sub (u (φ k)) - T_sub u₀‖) =
      fun k ↦ musielakLuxemburgNorm A (fun x ↦ (u (φ k)) x - u₀ x) (volume.restrict Ω) := by
    ext k
    rw [MusielakOrliczSpace.norm_def, musielakLuxemburgNorm_def, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae ?_]
    filter_upwards [MusielakOrliczSpace.coeFn_sub (T_sub (u (φ k))) (T_sub u₀),
      coeFn_subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
        hsc hb ha1 hsg (u (φ k)),
      coeFn_subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
        hsc hb ha1 hsg u₀] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  rwa [heq_norm]

/-- **Compactness of the subcritical embedding operator** `W^{s, G}(Ω) →L[ℝ] L^A(Ω)`. -/
theorem isCompactOperator_subcriticalEmbeddingCLM
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ_lip : Ω.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)))
    {s ℓ m C₁ C₂ β : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hℓ : 1 < ℓ) (hℓm : ℓ ≤ m) (hm_crit : s * m < ((n + 1 : ℕ) : ℝ))
    (hC₁ : 0 < C₁) (hC₁₂ : C₁ ≤ C₂) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ}
    [Fact (IsGenNFunction (uncurryTwoPoint G))]
    (hsc : HasUniformScalingBoundsOn Set.univ (uncurryTwoPoint G) ℓ m)
    (hb : UniformUnitBoundsOn Set.univ (uncurryTwoPoint G) C₁ C₂)
    (ha1 : TwoPointA1 (n + 1) Ω G β)
    {A : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ} [Fact (IsGenNFunction A)]
    (hsg : EssentialSlowGrowthOn Ω A fun x ↦ fracSobolevConjugate (n + 1) s (diagTrace G x)) :
    IsCompactOperator (subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂
      hβ0 hβ1 hsc hb ha1 hsg) := by
  let T := subcriticalEmbeddingCLM hΩ_bdd hΩ_lip hs0 hs1 hℓ hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1
    hsc hb ha1 hsg
  change IsCompactOperator T.toLinearMap
  rw [isCompactOperator_iff_isCompact_closure_image_closedBall T.toLinearMap zero_lt_one]
  refine IsSeqCompact.isCompact fun y hy ↦ ?_
  have hex : ∀ k : ℕ, ∃ u : FractionalMusielakSobolev (n + 1) s G Ω,
      u ∈ Metric.closedBall 0 1 ∧ dist (T u) (y k) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨z, ⟨u, hu, rfl⟩, hzy⟩ := Metric.mem_closure_iff.1 (hy k) (1 / ((k : ℝ) + 1))
      (by positivity)
    exact ⟨u, hu, by simpa [dist_comm] using hzy⟩
  choose u hu_ball hu_dist using hex
  have hbdd : ∃ R : ℝ, ∀ k, ‖u k‖ ≤ R := ⟨1, fun k ↦ by simpa [dist_zero_right] using hu_ball k⟩
  obtain ⟨u₀, φ, hφ, hlim⟩ := compactEmbedding_of_essentialSlowGrowthOn hΩ_bdd hΩ_lip hs0 hs1 hℓ
    hℓm hm_crit hC₁ hC₁₂ hβ0 hβ1 hsc hb ha1 hsg hbdd
  refine ⟨T u₀, isClosed_closure.mem_of_tendsto hlim
    (Eventually.of_forall fun k ↦ subset_closure ⟨u (φ k), hu_ball (φ k), rfl⟩), φ, hφ, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  have hbd : ∀ k, dist (y (φ k)) (T u₀) ≤
      1 / ((φ k : ℝ) + 1) + dist (T (u (φ k))) (T u₀) := fun k ↦ by
    refine (dist_triangle (y (φ k)) (T (u (φ k))) (T u₀)).trans ?_
    refine add_le_add ?_ le_rfl
    rw [dist_comm]
    exact (hu_dist (φ k)).le
  refine squeeze_zero (fun _ ↦ dist_nonneg) hbd ?_
  have h1 : Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have h2 : Tendsto (fun k ↦ dist (T (u (φ k))) (T u₀)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hlim
  simpa only [add_zero] using h1.add h2

end SubcriticalCompactEmbedding

end
end
end MeasureTheory
