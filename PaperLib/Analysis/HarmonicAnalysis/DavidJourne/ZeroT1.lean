module

public import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.Basic

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.MatrixDecay
import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.SchurBound
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Calculus.ContDiff.Convolution

/-!
# Reduced $T(1)$ Theorem (`T₀(1) = T₀^t(1) = 0`): Limit Passage and Dense $L^2$ Extension

Under standard Lean axioms, completion of the reduced David–Journé $T(1)$ theorem
(`MeasureTheory.david_journe_zero_T1_exists_L2_extension`):

1. **Derivative scaling for `Θ_M * φ`** and **tail vanishing** as `M → ∞`
   (`tendsto_zeroT1_calderonThetaConvTest_both`, `tendsto_bilinear_calderonThetaConvTest_left`),
   combining WBP on rescaled balls with off-diagonal Calderón–Zygmund kernel decay.
2. **Limit passage `ε₂ → 0⁺`, `ε₁ → 0⁺`, `M → ∞`** (`norm_zeroT1_pairing_le`) from the uniform
   double Schur estimate (`norm_truncCalderonTest_le`) to the bilinear `L²` bound
   `‖T₀ φ ψ‖ ≤ C_op * ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖`.
3. **Complexification, Riesz representation, and dense extension** via `LinearMap.extendOfNorm`
   and `InnerProductSpace.toDual` to produce
   `T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume` representing `T₀` on real test functions.
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace MeasureTheory

section ZeroT1Proof

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Nontrivial V] [MeasurableSpace V] [BorelSpace V]

/-! ### 1. Limit Passage `ε₁ → 0⁺`, `ε₂ → 0⁺`, `M → ∞` -/

private lemma exists_norm_iteratedFDeriv_calderonThetaConvTest_le (N : ℕ)
    (φ : 𝓓((⊤ : Opens V), ℝ)) :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ k ≤ N, ∀ {M : ℝ}, 0 < M → ∀ x : V,
      ‖iteratedFDeriv ℝ k (calderonThetaConvTest M φ : V → ℝ) x‖ ≤
        C_θ * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ)) := by
  have hL1_int : Integrable (fun y : V ↦ ‖φ y‖) volume :=
    φ.continuous.norm.integrable_of_hasCompactSupport φ.hasCompactSupport.norm
  set L1 : ℝ := ∫ y : V, ‖φ y‖
  have hL1_nn : 0 ≤ L1 := integral_nonneg fun _ ↦ norm_nonneg _
  have hsingle : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ {M : ℝ}, 0 < M → ∀ x : V,
      ‖iteratedFDeriv ℝ k (calderonThetaConvTest M φ : V → ℝ) x‖ ≤
        B * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ)) := fun k ↦ by
    have hcs_k : HasCompactSupport (iteratedFDeriv ℝ k (calderonTheta (V := V))) :=
      hasCompactSupport_calderonTheta.iteratedFDeriv k
    have hcont_k : Continuous (iteratedFDeriv ℝ k (calderonTheta (V := V))) :=
      contDiff_calderonTheta.continuous_iteratedFDeriv (by simp)
    obtain ⟨B₀, hB₀⟩ := hcs_k.exists_bound_of_continuous hcont_k
    refine ⟨(max B₀ 0 + 1) * (L1 + 1), by positivity, fun {M} hM x ↦ ?_⟩
    have hflip : (calderonThetaConvTest M φ : V → ℝ) =
        (φ : V → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] calderonDilate calderonTheta M := by
      ext z
      rw [calderonThetaConvTest_apply, convolution_def,
        ← integral_sub_left_eq_self (fun y : V ↦ calderonDilate calderonTheta M y * φ (z - y))
          volume z]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel, mul_comm]
    have hder : iteratedFDeriv ℝ k (calderonThetaConvTest M φ : V → ℝ) x =
        ∫ y : V, φ y • iteratedFDeriv ℝ k (calderonDilate calderonTheta M) (x - y) := by
      have hconv := (hasCompactSupport_calderonDilate hasCompactSupport_calderonTheta
        M).iteratedFDeriv_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ.continuous.locallyIntegrable (μ := volume))
        (contDiff_calderonDilate contDiff_calderonTheta M) (n := k) (by simp)
      rw [hflip, hconv]
      rfl
    rw [hder]
    have hbd_y : ∀ y : V, ‖φ y • iteratedFDeriv ℝ k (calderonDilate calderonTheta M) (x - y)‖ ≤
        ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * ‖φ y‖ := fun y ↦ by
      rw [norm_smul]
      have hd := norm_iteratedFDeriv_calderonDilate_le contDiff_calderonTheta hM k (x - y)
      have hθ : ‖iteratedFDeriv ℝ k (calderonTheta (V := V)) (M⁻¹ • (x - y))‖ ≤ max B₀ 0 + 1 :=
        (hB₀ _).trans (by linarith [le_max_left B₀ 0])
      calc ‖φ y‖ * ‖iteratedFDeriv ℝ k (calderonDilate calderonTheta M) (x - y)‖
          ≤ ‖φ y‖ * ((M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ)) * (max B₀ 0 + 1)) :=
            mul_le_mul_of_nonneg_left (hd.trans (mul_le_mul_of_nonneg_left hθ (by positivity)))
              (norm_nonneg _)
        _ = ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * ‖φ y‖ := by ring
    calc ‖∫ y : V, φ y • iteratedFDeriv ℝ k (calderonDilate calderonTheta M) (x - y)‖
        ≤ ∫ y : V, ‖φ y • iteratedFDeriv ℝ k (calderonDilate calderonTheta M) (x - y)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : V, ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * ‖φ y‖ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hL1_int.const_mul _) (.of_forall hbd_y)
      _ = ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * L1 := integral_const_mul _ _
      _ ≤ ((max B₀ 0 + 1) * (L1 + 1)) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ)) := by
          have : L1 ≤ L1 + 1 := by linarith
          calc ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * L1
              ≤ ((max B₀ 0 + 1) * (M ^ finrank ℝ V)⁻¹ * M ^ (-(k : ℝ))) * (L1 + 1) :=
                mul_le_mul_of_nonneg_left this (by positivity)
            _ = _ := by ring
  choose B hB0 hB using hsingle
  refine ⟨(Finset.range (N + 1)).sup' ⟨0, by simp⟩ B, ?_, fun k hk {M} hM x ↦ ?_⟩
  · exact lt_of_lt_of_le (hB0 0) (Finset.le_sup' B (by simp))
  · exact (hB k hM x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Finset.le_sup' B (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
        (by positivity)) (by positivity))

omit [MeasurableSpace V] [BorelSpace V] in
private lemma tendsto_inv_pow_finrank_zero :
    Tendsto (fun m : ℕ ↦ (((m : ℝ) + 1) ^ finrank ℝ V)⁻¹) atTop (𝓝 0) := by
  have hn : 1 ≤ finrank ℝ V := Module.finrank_pos.nat_succ_le
  have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) h1
  refine inv_anti₀ (by positivity) ?_
  calc (m : ℝ) + 1 = ((m : ℝ) + 1) ^ 1 := (pow_one _).symm
    _ ≤ ((m : ℝ) + 1) ^ finrank ℝ V := pow_le_pow_right₀ (by linarith) hn

private lemma tendsto_rpow_neg_half_zero :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))

private lemma tendsto_zeroT1_calderonThetaConvTest_both
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    (hwbp₀ : HasWeakBoundednessProperty T₀) (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    Tendsto (fun m : ℕ ↦
      T₀ (calderonThetaConvTest ((m : ℝ) + 1) φ) (calderonThetaConvTest ((m : ℝ) + 1) ψ))
      atTop (𝓝 0) := by
  rcases (hasWeakBoundednessProperty_iff.mp hwbp₀).2 with ⟨Cw, N, hW⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_iteratedFDeriv_calderonThetaConvTest_le N φ
  obtain ⟨Cψ, hCψ0, hCψ⟩ := exists_norm_iteratedFDeriv_calderonThetaConvTest_le N ψ
  obtain ⟨R₁, hR₁⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨R₂, hR₂⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  set R₀ : ℝ := max (max R₁ R₂) 1
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge R₀
  set n : ℕ := finrank ℝ V
  set K : ℝ := (Cw : ℝ) * 2 ^ n * (Cφ * 2 ^ N) * (Cψ * 2 ^ N)
  have hlim : Tendsto (fun m : ℕ ↦ K * (((m : ℝ) + 1) ^ n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_inv_pow_finrank_zero (V := V))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop m₀] with m hm
  set M : ℝ := (m : ℝ) + 1
  have hM : 0 < M := by positivity
  have hRM : R₀ ≤ M := le_trans hm₀ (by dsimp only [M]; exact_mod_cast hm.trans (Nat.le_succ m))
  have hsupp : ∀ {g : 𝓓((⊤ : Opens V), ℝ)} {Rg : ℝ},
      tsupport (g : V → ℝ) ⊆ closedBall (0 : V) Rg → Rg ≤ M →
      tsupport (calderonThetaConvTest M g : V → ℝ) ⊆ closedBall (0 : V) (2 * M) :=
    fun {g Rg} hg hRg x hx ↦ by
      rcases tsupport_calderonThetaConvTest_subset hM g hx with ⟨u, hu, v, hv, rfl⟩
      rw [mem_closedBall_zero_iff] at hu ⊢
      have hv' : ‖v‖ ≤ Rg := mem_closedBall_zero_iff.mp (hg hv)
      calc ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
        _ ≤ M + Rg := add_le_add hu hv'
        _ ≤ 2 * M := by linarith
  have hsupp_φ := hsupp hR₁ ((le_max_left R₁ R₂).trans ((le_max_left _ 1).trans hRM))
  have hsupp_ψ := hsupp hR₂ ((le_max_right R₁ R₂).trans ((le_max_left _ 1).trans hRM))
  have hder : ∀ {g : 𝓓((⊤ : Opens V), ℝ)} {Cg : ℝ}, 0 < Cg →
      (∀ k ≤ N, ∀ {M : ℝ}, 0 < M → ∀ x : V,
        ‖iteratedFDeriv ℝ k (calderonThetaConvTest M g : V → ℝ) x‖ ≤
          Cg * (M ^ n)⁻¹ * M ^ (-(k : ℝ))) →
      ∀ k ≤ N, ∀ x : V,
        ‖iteratedFDeriv ℝ k (calderonThetaConvTest M g : V → ℝ) x‖ ≤
          (Cg * 2 ^ N * (M ^ n)⁻¹) * (2 * M) ^ (-(k : ℝ)) := fun {g Cg} hCg0 hCg k hk x ↦ by
    have hpow : (2 * M) ^ (-(k : ℝ)) = (2 : ℝ) ^ (-(k : ℝ)) * M ^ (-(k : ℝ)) :=
      Real.mul_rpow (by positivity) hM.le
    have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hk
    calc ‖iteratedFDeriv ℝ k (calderonThetaConvTest M g : V → ℝ) x‖
        ≤ Cg * (M ^ n)⁻¹ * M ^ (-(k : ℝ)) := hCg k hk hM x
      _ ≤ (Cg * (M ^ n)⁻¹ * M ^ (-(k : ℝ))) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(k : ℝ))) :=
          le_mul_of_one_le_right (by positivity) h2k
      _ = (Cg * 2 ^ N * (M ^ n)⁻¹) * ((2 : ℝ) ^ (-(k : ℝ)) * M ^ (-(k : ℝ))) := by ring
      _ = (Cg * 2 ^ N * (M ^ n)⁻¹) * (2 * M) ^ (-(k : ℝ)) := by rw [← hpow]
  have hwb := bilinear_wbp_rescaled (B := fun f g ↦ T₀ f g)
    (fun c f g ↦ by simp [Complex.real_smul])
    (fun c f g ↦ by simp [Complex.real_smul])
    hW (r := 2 * M) (A1 := Cφ * 2 ^ N * (M ^ n)⁻¹) (A2 := Cψ * 2 ^ N * (M ^ n)⁻¹)
    (by positivity) (by positivity) (by positivity) hsupp_φ hsupp_ψ
    (hder hCφ0 hCφ) (hder hCψ0 hCψ)
  refine hwb.trans (le_of_eq ?_)
  rw [mul_pow]
  dsimp only [K, n]
  have hMn : M ^ finrank ℝ V ≠ 0 := (pow_pos hM _).ne'
  field_simp [hMn]

private lemma tendsto_bilinear_calderonThetaConvTest_left
    {B : 𝓓((⊤ : Opens V), ℝ) → 𝓓((⊤ : Opens V), ℝ) → ℂ}
    (hB_add : ∀ φ₁ φ₂ ψ, B (φ₁ + φ₂) ψ = B φ₁ ψ + B φ₂ ψ)
    (hB_smul_left : ∀ (c : ℝ) φ ψ, B (c • φ) ψ = (c : ℂ) * B φ ψ)
    (hB_smul_right : ∀ (c : ℝ) φ ψ, B φ (c • ψ) = (c : ℂ) * B φ ψ)
    {K : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ} (hK : IsStandardCZKernel K C₀ C δ)
    (hrep : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (φ : V → ℝ)) (tsupport (ψ : V → ℝ)) →
      B φ ψ = ∫ u : V, ∫ v : V, K u v * (φ v : ℂ) * (ψ u : ℂ))
    {N : ℕ} {Cw : ℝ≥0}
    (hwbp : ∀ (x : V) (r : ℝ), 0 < r → ∀ (φ ψ : 𝓓((⊤ : Opens V), ℝ)),
      tsupport (φ : V → ℝ) ⊆ closedBall x r → tsupport (ψ : V → ℝ) ⊆ closedBall x r →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (φ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      (∀ k ≤ N, ∀ y : V, ‖iteratedFDeriv ℝ k (ψ : V → ℝ) y‖ ≤ r ^ (-(k : ℝ))) →
      ‖B φ ψ‖ ≤ Cw * r ^ finrank ℝ V)
    (φ ψ : 𝓓((⊤ : Opens V), ℝ)) :
    Tendsto (fun m : ℕ ↦ B (calderonThetaConvTest ((m : ℝ) + 1) φ) ψ) atTop (𝓝 0) := by
  set n : ℕ := finrank ℝ V
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_iteratedFDeriv_calderonThetaConvTest_le N φ
  obtain ⟨Dη, hDη0, hDη⟩ := exists_norm_iteratedFDeriv_scaledCutoffTest_le_range (V := V) N
  obtain ⟨R₁, hR₁⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  obtain ⟨R₂, hR₂⟩ := ψ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : V)
  set R₀ : ℝ := max (max R₁ R₂) 1 + 1
  have hR₀_pos : 0 < R₀ := by positivity
  have hφ_ball : tsupport (φ : V → ℝ) ⊆ ball (0 : V) R₀ :=
    hR₁.trans (closedBall_subset_ball (by
      dsimp only [R₀]; linarith [le_max_left R₁ R₂, le_max_left (max R₁ R₂) 1]))
  have hψ_ball : tsupport (ψ : V → ℝ) ⊆ ball (0 : V) R₀ :=
    hR₂.trans (closedBall_subset_ball (by
      dsimp only [R₀]; linarith [le_max_right R₁ R₂, le_max_left (max R₁ R₂) 1]))
  set η : 𝓓((⊤ : Opens V), ℝ) := scaledCutoffTest (2 * R₀) 0
  set r₀ : ℝ := 8 * R₀
  have hr₀ : 0 < r₀ := by positivity
  have hη_supp : tsupport (η : V → ℝ) ⊆ closedBall (0 : V) r₀ := by
    have h1 := tsupport_scaledCutoffTest_subset (by positivity : 0 < 2 * R₀) (0 : V)
    simpa only [show 4 * (2 * R₀) = r₀ by dsimp only [r₀]; ring] using h1
  have hη_one : ∀ v ∈ ball (0 : V) (4 * R₀), η v = 1 := fun v hv ↦
    scaledCutoffTest_eq_one_of_mem_ball (by positivity : 0 < 2 * R₀) 0
      (by simpa only [show 2 * (2 * R₀) = 4 * R₀ by ring] using hv)
  have hψ_der_ex : ∃ Aψ : ℝ, 0 < Aψ ∧ ∀ k ≤ N, ∀ x : V,
      ‖iteratedFDeriv ℝ k (ψ : V → ℝ) x‖ ≤ Aψ * r₀ ^ (-(k : ℝ)) := by
    have hsingle : ∀ k : ℕ, ∃ B : ℝ, 0 < B ∧ ∀ x : V,
        ‖iteratedFDeriv ℝ k (ψ : V → ℝ) x‖ ≤ B * r₀ ^ (-(k : ℝ)) := fun k ↦ by
      obtain ⟨B₀, hB₀⟩ := (ψ.hasCompactSupport.iteratedFDeriv k).exists_bound_of_continuous
        (ψ.contDiff.continuous_iteratedFDeriv (by simp))
      refine ⟨(max B₀ 0 + 1) * r₀ ^ (k : ℝ), by positivity, fun x ↦ ?_⟩
      rw [mul_assoc, ← Real.rpow_add hr₀, add_neg_cancel, Real.rpow_zero, mul_one]
      exact (hB₀ x).trans (by linarith [le_max_left B₀ 0])
    choose Bk hBk0 hBk using hsingle
    refine ⟨(Finset.range (N + 1)).sup' ⟨0, by simp⟩ Bk,
      lt_of_lt_of_le (hBk0 0) (Finset.le_sup' Bk (by simp)), fun k hk x ↦
        (hBk k x).trans (mul_le_mul_of_nonneg_right
          (Finset.le_sup' Bk (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))) (by positivity))⟩
  obtain ⟨Aψ, hAψ0, hAψ⟩ := hψ_der_ex
  have hL1ψ_int : Integrable (fun u : V ↦ ‖ψ u‖) volume :=
    ψ.continuous.norm.integrable_of_hasCompactSupport ψ.hasCompactSupport.norm
  set L1ψ : ℝ := ∫ u : V, ‖ψ u‖
  have hL1ψ_nn : 0 ≤ L1ψ := integral_nonneg fun _ ↦ norm_nonneg _
  set vol1 : ℝ := (volume (ball (0 : V) 1)).toReal
  set A1 : ℝ := (2 ^ N : ℝ) * Cφ * Dη * (max r₀ 1) ^ N * (max (2 * R₀)⁻¹ 1) ^ N
  have hA1_pos : 0 < A1 := by positivity
  set C₁ : ℝ := (Cw : ℝ) * r₀ ^ n * A1 * Aψ
  set C₂ : ℝ := (C₀ : ℝ) * ((4 / 3 : ℝ) ^ n) * (4 * R₀) ^ (-(1 / 2 : ℝ)) * Cφ *
    ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (3 : ℝ) ^ (1 / 2 : ℝ)) * L1ψ
  have hlim : Tendsto (fun m : ℕ ↦
      C₁ * (((m : ℝ) + 1) ^ n)⁻¹ + C₂ * ((m : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.mul (tendsto_inv_pow_finrank_zero (V := V))).add
        (tendsto_const_nhds.mul tendsto_rpow_neg_half_zero)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge R₀
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop m₀] with m hm
  set M : ℝ := (m : ℝ) + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; linarith
  have hM : 0 < M := by positivity
  have hRM : R₀ ≤ M := le_trans hm₀ (by dsimp only [M]; exact_mod_cast hm.trans (Nat.le_succ m))
  set fM : 𝓓((⊤ : Opens V), ℝ) := calderonThetaConvTest M φ
  let g₁ : 𝓓((⊤ : Opens V), ℝ) :=
    { toFun := fun v ↦ fM v * η v
      contDiff' := fM.contDiff.mul η.contDiff
      hasCompactSupport' := η.hasCompactSupport.mul_left
      tsupport_subset' := subset_univ _ }
  let g₂ : 𝓓((⊤ : Opens V), ℝ) :=
    { toFun := fun v ↦ fM v * (1 - η v)
      contDiff' := fM.contDiff.mul (contDiff_const.sub η.contDiff)
      hasCompactSupport' := fM.hasCompactSupport.mul_right
      tsupport_subset' := subset_univ _ }
  have hsplit : fM = g₁ + g₂ := by
    ext v; change fM v = fM v * η v + fM v * (1 - η v); ring
  rw [hsplit, hB_add]
  have hg1_bd : ‖B g₁ ψ‖ ≤ C₁ * (M ^ n)⁻¹ := by
    have hg1_supp : tsupport (g₁ : V → ℝ) ⊆ closedBall (0 : V) r₀ :=
      (tsupport_mul_subset_right (f := (fM : V → ℝ)) (g := (η : V → ℝ))).trans hη_supp
    have hψ_supp : tsupport (ψ : V → ℝ) ⊆ closedBall (0 : V) r₀ :=
      hψ_ball.trans (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by dsimp only [r₀]; linarith)))
    have hg1_der : ∀ k ≤ N, ∀ x : V,
        ‖iteratedFDeriv ℝ k (g₁ : V → ℝ) x‖ ≤ (A1 * (M ^ n)⁻¹) * r₀ ^ (-(k : ℝ)) :=
      fun k hk x ↦ by
        have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (N := (⊤ : ℕ∞))
          fM.contDiff η.contDiff x (n := k) (by simp)
        have hterm : ∀ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fM : V → ℝ) x‖ *
              ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) x‖ ≤
            (k.choose i : ℝ) * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹) := fun i hi ↦ by
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hki : k - i ≤ N := (Nat.sub_le k i).trans hk
          have h1 := hCφ i (hik.trans hk) hM x
          have hMi : M ^ (-(i : ℝ)) ≤ 1 := by
            rw [Real.rpow_neg hM.le, Real.rpow_natCast]
            exact inv_le_one_of_one_le₀ (one_le_pow₀ hM1)
          have h1' : ‖iteratedFDeriv ℝ i (fM : V → ℝ) x‖ ≤ Cφ * (M ^ n)⁻¹ :=
            h1.trans (mul_le_of_le_one_right (by positivity) hMi)
          have h2 := hDη (k - i) hki (by positivity : 0 < 2 * R₀) 0 x
          have hRki : (2 * R₀) ^ (-((k - i : ℕ) : ℝ)) ≤ (max (2 * R₀)⁻¹ 1) ^ N := by
            rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← inv_pow]
            calc ((2 * R₀)⁻¹) ^ (k - i)
                ≤ (max (2 * R₀)⁻¹ 1) ^ (k - i) :=
                  pow_le_pow_left₀ (by positivity) (le_max_left _ _) _
              _ ≤ (max (2 * R₀)⁻¹ 1) ^ N := pow_le_pow_right₀ (le_max_right _ _) hki
          have h2' : ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) x‖ ≤
              Dη * (max (2 * R₀)⁻¹ 1) ^ N :=
            h2.trans (mul_le_mul_of_nonneg_left hRki hDη0.le)
          calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fM : V → ℝ) x‖ *
                ‖iteratedFDeriv ℝ (k - i) (η : V → ℝ) x‖
              ≤ (k.choose i : ℝ) * (Cφ * (M ^ n)⁻¹) * (Dη * (max (2 * R₀)⁻¹ 1) ^ N) := by gcongr
            _ = (k.choose i : ℝ) * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹) := by ring
        have hsum : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = (2 : ℝ) ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        have hrk : (1 : ℝ) ≤ (max r₀ 1) ^ N * r₀ ^ (-(k : ℝ)) := by
          rw [Real.rpow_neg hr₀.le, Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (by positivity)]
          calc r₀ ^ k ≤ (max r₀ 1) ^ k := pow_le_pow_left₀ hr₀.le (le_max_left _ _) _
            _ ≤ (max r₀ 1) ^ N := pow_le_pow_right₀ (le_max_right _ _) hk
        calc ‖iteratedFDeriv ℝ k (g₁ : V → ℝ) x‖
            ≤ ∑ i ∈ Finset.range (k + 1),
                (k.choose i : ℝ) * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹) :=
              hmul.trans (Finset.sum_le_sum hterm)
          _ = (2 : ℝ) ^ k * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹) := by
              rw [← Finset.sum_mul, hsum]
          _ ≤ (2 : ℝ) ^ N * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
          _ ≤ ((2 : ℝ) ^ N * (Cφ * Dη * (max (2 * R₀)⁻¹ 1) ^ N * (M ^ n)⁻¹)) *
                ((max r₀ 1) ^ N * r₀ ^ (-(k : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hrk
          _ = (A1 * (M ^ n)⁻¹) * r₀ ^ (-(k : ℝ)) := by dsimp only [A1]; ring
    have hwb := bilinear_wbp_rescaled hB_smul_left hB_smul_right hwbp
      hr₀ (by positivity : 0 < A1 * (M ^ n)⁻¹) hAψ0 hg1_supp hψ_supp hg1_der hAψ
    refine hwb.trans (le_of_eq ?_)
    dsimp only [C₁]; ring
  have hg2_bd : ‖B g₂ ψ‖ ≤ C₂ * M ^ (-(1 / 2 : ℝ)) := by
    have hg2_zero : ∀ v ∈ ball (0 : V) (4 * R₀), g₂ v = 0 := fun v hv ↦ by
      change fM v * (1 - η v) = 0
      rw [hη_one v hv, sub_self, mul_zero]
    have hdisj : Disjoint (tsupport (g₂ : V → ℝ)) (tsupport (ψ : V → ℝ)) := by
      refine disjoint_left.mpr fun v hv2 hvψ ↦ ?_
      have hvb : v ∈ ball (0 : V) (4 * R₀) := ball_subset_ball (by linarith) (hψ_ball hvψ)
      have hnot : v ∉ tsupport (g₂ : V → ℝ) := fun hm ↦
        (notMem_tsupport_iff_eventuallyEq.mpr
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hvb) hg2_zero)) hm
      exact hnot hv2
    rw [hrep g₂ ψ hdisj]
    have hg2_supp : tsupport (g₂ : V → ℝ) ⊆ ball (0 : V) (2 * M + 1) := by
      refine (tsupport_mul_subset_left (f := (fM : V → ℝ))
        (g := fun v ↦ 1 - η v)).trans ?_
      refine (tsupport_calderonThetaConvTest_subset hM φ).trans fun v hv ↦ ?_
      rcases hv with ⟨u, hu, w, hw, rfl⟩
      rw [mem_ball_zero_iff]
      have hu' : ‖u‖ ≤ M := mem_closedBall_zero_iff.mp hu
      have hw' : ‖w‖ < R₀ := mem_ball_zero_iff.mp (hφ_ball hw)
      calc ‖u + w‖ ≤ ‖u‖ + ‖w‖ := norm_add_le u w
        _ < M + R₀ := add_lt_add_of_le_of_lt hu' hw'
        _ ≤ 2 * M + 1 := by linarith
    have hα_lt : (n : ℝ) - 1 / 2 < (n : ℝ) := by linarith
    have hi_ball := integrableOn_dist_rpow_neg_ball (0 : V) (2 * M + 1) hα_lt
    set K_bd : ℝ := (C₀ : ℝ) * ((4 / 3 : ℝ) ^ n) * (4 * R₀) ^ (-(1 / 2 : ℝ)) * (Cφ * (M ^ n)⁻¹)
    have hinner : ∀ u : V,
        ‖∫ v : V, K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖ ≤
          (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (2 * M + 1) ^ (1 / 2 : ℝ))) * ‖ψ u‖ := fun u ↦ by
      by_cases hu : u ∈ tsupport (ψ : V → ℝ)
      · have hu_norm : ‖u‖ < R₀ := mem_ball_zero_iff.mp (hψ_ball hu)
        have hset : (∫ v : V, K u v * (g₂ v : ℂ) * (ψ u : ℂ)) =
            ∫ v in ball (0 : V) (2 * M + 1), K u v * (g₂ v : ℂ) * (ψ u : ℂ) :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ by
            have hg0 : g₂ v = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hv (hg2_supp hm)
            simp [hg0]).symm
        rw [hset]
        have hpt : ∀ v : V, ‖K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖ ≤
            (K_bd * ‖ψ u‖) * dist v 0 ^ (-((n : ℝ) - 1 / 2)) := fun v ↦ by
          by_cases hv4 : v ∈ ball (0 : V) (4 * R₀)
          · rw [hg2_zero v hv4, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
            exact mul_nonneg (by positivity) (Real.rpow_nonneg dist_nonneg _)
          · have hv_norm : 4 * R₀ ≤ ‖v‖ := by
              simpa only [mem_ball_zero_iff, not_lt] using hv4
            have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_norm
            have hduv : (3 / 4 : ℝ) * ‖v‖ ≤ dist u v := by
              rw [dist_eq_norm, norm_sub_rev]
              have htri := norm_sub_norm_le v u
              linarith
            have hduv_pos : 0 < dist u v := lt_of_lt_of_le (by positivity) hduv
            have hKbd : ‖K u v‖ ≤ (C₀ : ℝ) * dist u v ^ (-(n : ℝ)) :=
              hK.2.2.2.1 u v (dist_pos.mp hduv_pos)
            have hdist_rpow : dist u v ^ (-(n : ℝ)) ≤
                (4 / 3 : ℝ) ^ n * (4 * R₀) ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((n : ℝ) - 1 / 2)) := by
              have h1 : dist u v ^ (-(n : ℝ)) ≤ ((3 / 4 : ℝ) * ‖v‖) ^ (-(n : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hduv
                  (neg_nonpos.mpr (Nat.cast_nonneg n))
              have h2 : ((3 / 4 : ℝ) * ‖v‖) ^ (-(n : ℝ)) =
                  (4 / 3 : ℝ) ^ n * ‖v‖ ^ (-(n : ℝ)) := by
                rw [Real.mul_rpow (by positivity) hv_pos.le, Real.rpow_neg (by positivity),
                  Real.rpow_natCast, ← inv_pow]
                norm_num
              have h3 : ‖v‖ ^ (-(n : ℝ)) =
                  ‖v‖ ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((n : ℝ) - 1 / 2)) := by
                rw [← Real.rpow_add hv_pos]; congr 1; ring
              have h4 : ‖v‖ ^ (-(1 / 2 : ℝ)) ≤ (4 * R₀) ^ (-(1 / 2 : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) hv_norm (by norm_num)
              calc dist u v ^ (-(n : ℝ))
                  ≤ (4 / 3 : ℝ) ^ n * (‖v‖ ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((n : ℝ) - 1 / 2))) := by
                    rw [← h3, ← h2]; exact h1
                _ ≤ (4 / 3 : ℝ) ^ n * ((4 * R₀) ^ (-(1 / 2 : ℝ)) * ‖v‖ ^ (-((n : ℝ) - 1 / 2))) := by
                    gcongr
                _ = _ := by ring
            have hg2_norm : ‖g₂ v‖ ≤ Cφ * (M ^ n)⁻¹ := by
              have hfM0 := hCφ 0 (Nat.zero_le N) hM v
              simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, Real.rpow_zero,
                mul_one] at hfM0
              have h1η : ‖1 - η v‖ ≤ 1 := by
                rw [Real.norm_of_nonneg (sub_nonneg.mpr (scaledCutoffTest_le_one _ _ _))]
                linarith [scaledCutoffTest_nonneg (2 * R₀) 0 v]
              change ‖fM v * (1 - η v)‖ ≤ _
              rw [norm_mul]
              exact (mul_le_mul hfM0 h1η (norm_nonneg _) (by positivity)).trans (by linarith)
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, dist_zero_right]
            calc ‖K u v‖ * ‖g₂ v‖ * ‖ψ u‖
                ≤ ((C₀ : ℝ) * ((4 / 3 : ℝ) ^ n * (4 * R₀) ^ (-(1 / 2 : ℝ)) *
                      ‖v‖ ^ (-((n : ℝ) - 1 / 2)))) * (Cφ * (M ^ n)⁻¹) * ‖ψ u‖ := by
                  gcongr
                  exact hKbd.trans (mul_le_mul_of_nonneg_left hdist_rpow (NNReal.coe_nonneg C₀))
              _ = (K_bd * ‖ψ u‖) * ‖v‖ ^ (-((n : ℝ) - 1 / 2)) := by dsimp only [K_bd]; ring
        have hmeas_u : AEStronglyMeasurable (fun v : V ↦ K u v * (g₂ v : ℂ) * (ψ u : ℂ))
            (volume.restrict (ball (0 : V) (2 * M + 1))) :=
          (((hK.2.1.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (Complex.continuous_ofReal.comp g₂.continuous).stronglyMeasurable).mul
            stronglyMeasurable_const).aestronglyMeasurable
        have hi_u : IntegrableOn (fun v : V ↦ K u v * (g₂ v : ℂ) * (ψ u : ℂ))
            (ball (0 : V) (2 * M + 1)) volume :=
          (hi_ball.const_mul (K_bd * ‖ψ u‖)).mono' hmeas_u (.of_forall hpt)
        calc ‖∫ v in ball (0 : V) (2 * M + 1), K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖
            ≤ ∫ v in ball (0 : V) (2 * M + 1), ‖K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ v in ball (0 : V) (2 * M + 1),
                (K_bd * ‖ψ u‖) * dist v 0 ^ (-((n : ℝ) - 1 / 2)) :=
              setIntegral_mono_on hi_u.norm (hi_ball.const_mul _) measurableSet_ball
                fun v _ ↦ hpt v
          _ = (K_bd * ‖ψ u‖) * ∫ v in ball (0 : V) (2 * M + 1),
                dist v 0 ^ (-((n : ℝ) - 1 / 2)) :=
              integral_const_mul _ _
          _ = (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (2 * M + 1) ^ (1 / 2 : ℝ))) * ‖ψ u‖ := by
              rw [integral_dist_rpow_neg_ball (0 : V) (by positivity) hα_lt]
              have hsub : (n : ℝ) - ((n : ℝ) - 1 / 2) = 1 / 2 := by ring
              rw [hsub]; dsimp only [vol1]; ring
      · rw [image_eq_zero_of_notMem_tsupport hu]
        simp only [Complex.ofReal_zero, mul_zero, integral_zero, norm_zero, mul_zero, le_refl]
    calc ‖∫ u : V, ∫ v : V, K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖
        ≤ ∫ u : V, ‖∫ v : V, K u v * (g₂ v : ℂ) * (ψ u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : V, (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (2 * M + 1) ^ (1 / 2 : ℝ))) * ‖ψ u‖ :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hL1ψ_int.const_mul _) (.of_forall hinner)
      _ = (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (2 * M + 1) ^ (1 / 2 : ℝ))) * L1ψ :=
          integral_const_mul _ _
      _ ≤ C₂ * M ^ (-(1 / 2 : ℝ)) := by
          have h2M1 : (2 * M + 1) ^ (1 / 2 : ℝ) ≤ (3 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ) := by
            rw [← Real.mul_rpow (by positivity) hM.le]
            exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
          have hMn_le : (M ^ n)⁻¹ * M ^ (1 / 2 : ℝ) ≤ M ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]
            have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
              exact_mod_cast Module.finrank_pos (R := ℝ) (M := V)
            exact Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
          calc (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) * (2 * M + 1) ^ (1 / 2 : ℝ))) * L1ψ
              ≤ (K_bd * ((n : ℝ) * vol1 / (1 / 2 : ℝ) *
                    ((3 : ℝ) ^ (1 / 2 : ℝ) * M ^ (1 / 2 : ℝ)))) * L1ψ := by gcongr
            _ = C₂ * ((M ^ n)⁻¹ * M ^ (1 / 2 : ℝ)) := by dsimp only [C₂, K_bd]; ring
            _ ≤ C₂ * M ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hMn_le (by positivity)
  exact (norm_add_le _ _).trans (add_le_add hg1_bd hg2_bd)

private lemma norm_zeroT1_pairing_le
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {K₀ : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK₀ : IsStandardCZKernel K₀ C₀ C δ) (hδ_half : δ ≤ (1 / 2 : ℝ))
    (hrep₀ : HasOffDiagonalKernelRep T₀ K₀)
    (hwbp₀ : HasWeakBoundednessProperty T₀)
    (hT0_1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ η ψ + ∫ u : V, ∫ v : V, (K₀ u v - K₀ x₀ v) * (1 - (η v : ℂ)) * (ψ u : ℂ) = 0)
    (hT0_1t : ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, φ x = 0 → tsupport (φ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ φ η + ∫ u : V, ∫ v : V, (K₀ v u - K₀ v x₀) * (1 - (η v : ℂ)) * (φ u : ℂ) = 0) :
    ∃ C_op : ℝ, 0 ≤ C_op ∧ ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      ‖T₀ φ ψ‖ ≤ C_op * ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖ := by
  have hδ : 0 < δ := hK₀.2.2.1
  obtain ⟨A, hA0, hdec⟩ := zeroT1_wavelet_matrix_decay T₀ hK₀ hδ_half hrep₀ hwbp₀ hT0_1 hT0_1t
  set C_op : ℝ := (calderonConst V)⁻¹ * A *
    ((volume (ball (0 : V) 1)).toReal * (1 + (finrank ℝ V : ℝ) / δ)) * (2 / δ)
  have hCop0 : 0 ≤ C_op := mul_nonneg (mul_nonneg (mul_nonneg
    (inv_nonneg.mpr calderonConst_pos.le) hA0) (by positivity)) (by positivity)
  refine ⟨C_op, hCop0, fun φ ψ ↦ ?_⟩
  have hM_bd : ∀ m : ℕ,
      ‖T₀ (φ - calderonThetaConvTest ((m : ℝ) + 1) φ)
        (ψ - calderonThetaConvTest ((m : ℝ) + 1) ψ)‖ ≤
        C_op * ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖ := fun m ↦ by
    set M : ℝ := (m : ℝ) + 1
    have hM1 : 1 ≤ M := by dsimp only [M]; linarith
    have hstep_eps2 : ∀ k₁ : ℕ,
        ‖T₀ (truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ)
          (ψ - calderonThetaConvTest M ψ)‖ ≤
          C_op * ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖ := fun k₁ ↦ by
      have hk1_pos : (0 : ℝ) < (k₁ + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      have hk1_le : (k₁ + 1 : ℝ)⁻¹ ≤ M := (inv_le_one_of_one_le₀ (by linarith)).trans hM1
      have htend2 : Tendsto (fun k₂ : ℕ ↦
          ‖T₀ (truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ)
            (truncCalderonTest ((k₂ + 1 : ℝ)⁻¹) M ψ)‖)
          atTop (𝓝 ‖T₀ (truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ)
            (ψ - calderonThetaConvTest M ψ)‖) := by
        have hsub : Tendsto (fun k₂ : ℕ ↦ truncCalderonTest ((k₂ + 1 : ℝ)⁻¹) M ψ)
            atTop (𝓝 (ψ - calderonThetaConvTest M ψ)) := by
          simp_rw [truncCalderonTest_def]
          exact (tendsto_calderonThetaConvTest ψ).sub tendsto_const_nhds
        exact (((T₀ (truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ)).continuous.tendsto _).comp hsub).norm
      exact le_of_tendsto htend2 (.of_forall fun k₂ ↦
        norm_truncCalderonTest_le T₀ hA0 hδ hdec hk1_pos hk1_le (inv_pos.mpr (by positivity))
          ((inv_le_one_of_one_le₀ (by linarith)).trans hM1) φ ψ)
    have htend1 : Tendsto (fun k₁ : ℕ ↦
        ‖T₀ (truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ) (ψ - calderonThetaConvTest M ψ)‖)
        atTop (𝓝 ‖T₀ (φ - calderonThetaConvTest M φ) (ψ - calderonThetaConvTest M ψ)‖) := by
      have hsub : Tendsto (fun k₁ : ℕ ↦ truncCalderonTest ((k₁ + 1 : ℝ)⁻¹) M φ)
          atTop (𝓝 (φ - calderonThetaConvTest M φ)) := by
        simp_rw [truncCalderonTest_def]
        exact (tendsto_calderonThetaConvTest φ).sub tendsto_const_nhds
      have hcont : Continuous (fun f : 𝓓((⊤ : Opens V), ℝ) ↦
          T₀ f (ψ - calderonThetaConvTest M ψ)) :=
        (continuous_eval_const (ψ - calderonThetaConvTest M ψ)).comp T₀.continuous
      exact ((hcont.tendsto _).comp hsub).norm
    exact le_of_tendsto htend1 (.of_forall hstep_eps2)
  rcases (hasWeakBoundednessProperty_iff.mp hwbp₀).2 with ⟨Cw, N, hW⟩
  have hlim_left : Tendsto (fun m : ℕ ↦ T₀ (calderonThetaConvTest ((m : ℝ) + 1) φ) ψ)
      atTop (𝓝 0) :=
    tendsto_bilinear_calderonThetaConvTest_left (B := fun f g ↦ T₀ f g)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
      (fun _ _ _ ↦ by simp [Complex.real_smul]) hK₀ hrep₀ hW φ ψ
  have hrep_swap : ∀ f g : 𝓓((⊤ : Opens V), ℝ),
      Disjoint (tsupport (f : V → ℝ)) (tsupport (g : V → ℝ)) →
      T₀ g f = ∫ u : V, ∫ v : V, (fun u v ↦ K₀ v u) u v * (f v : ℂ) * (g u : ℂ) := fun f g hd ↦ by
    rw [hrep₀ g f hd.symm, integral_integral_swap (czKernel_offDiagonal_integrable hK₀ hd.symm)]
    refine integral_congr_ae (.of_forall fun u ↦ integral_congr_ae (.of_forall fun v ↦ ?_))
    dsimp only; ring
  have hlim_right : Tendsto (fun m : ℕ ↦ T₀ φ (calderonThetaConvTest ((m : ℝ) + 1) ψ))
      atTop (𝓝 0) :=
    tendsto_bilinear_calderonThetaConvTest_left (B := fun f g ↦ T₀ g f)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp [Complex.real_smul])
      (fun _ _ _ ↦ by simp [Complex.real_smul]) hK₀.swap hrep_swap
      (fun x r hr f g hf hg hdf hdg ↦ hW x r hr g f hg hf hdg hdf) ψ φ
  have hlim_both := tendsto_zeroT1_calderonThetaConvTest_both T₀ hwbp₀ φ ψ
  have htendM : Tendsto (fun m : ℕ ↦
      ‖T₀ (φ - calderonThetaConvTest ((m : ℝ) + 1) φ)
        (ψ - calderonThetaConvTest ((m : ℝ) + 1) ψ)‖)
      atTop (𝓝 ‖T₀ φ ψ‖) := by
    have hval : ∀ m : ℕ,
        T₀ (φ - calderonThetaConvTest ((m : ℝ) + 1) φ)
          (ψ - calderonThetaConvTest ((m : ℝ) + 1) ψ) =
        T₀ φ ψ - T₀ φ (calderonThetaConvTest ((m : ℝ) + 1) ψ) -
          T₀ (calderonThetaConvTest ((m : ℝ) + 1) φ) ψ +
          T₀ (calderonThetaConvTest ((m : ℝ) + 1) φ)
            (calderonThetaConvTest ((m : ℝ) + 1) ψ) := fun m ↦ by
      simp only [map_sub, sub_apply]; ring
    have hlim_val : Tendsto (fun m : ℕ ↦
        T₀ (φ - calderonThetaConvTest ((m : ℝ) + 1) φ)
          (ψ - calderonThetaConvTest ((m : ℝ) + 1) ψ))
        atTop (𝓝 (T₀ φ ψ)) := by
      simp_rw [hval]
      simpa only [sub_zero, add_zero] using
        ((tendsto_const_nhds.sub hlim_right).sub hlim_left).add hlim_both
    exact hlim_val.norm
  exact le_of_tendsto htendM (.of_forall hM_bd)

/-! ### 2. Complexification, Riesz Representation, and Dense $L^2$ Extension -/

omit [Nontrivial V] in
private lemma exists_L2_extension_of_bilinear_bound
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {C_op : ℝ} (hCop0 : 0 ≤ C_op)
    (hbd : ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
      ‖T₀ φ ψ‖ ≤ C_op * ‖testFunctionToLpComplex φ‖ * ‖testFunctionToLpComplex ψ‖) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T₀ φ ψ := by
  let reTest : 𝓓((⊤ : Opens V), ℂ) →ₗ[ℝ] 𝓓((⊤ : Opens V), ℝ) :=
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.reCLM).toLinearMap
  let imTest : 𝓓((⊤ : Opens V), ℂ) →ₗ[ℝ] 𝓓((⊤ : Opens V), ℝ) :=
    (TestFunction.postcompCLM (𝕜 := ℝ) Complex.imCLM).toLinearMap
  let e : 𝓓((⊤ : Opens V), ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure V) :=
    (TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V)).toLinearMap
  have hre_smul : ∀ (c : ℂ) (Φ : 𝓓((⊤ : Opens V), ℂ)),
      reTest (c • Φ) = c.re • reTest Φ - c.im • imTest Φ := fun c Φ ↦ by
    ext x
    change (c * Φ x).re = c.re * (Φ x).re - c.im * (Φ x).im
    exact Complex.mul_re c (Φ x)
  have him_smul : ∀ (c : ℂ) (Φ : 𝓓((⊤ : Opens V), ℂ)),
      imTest (c • Φ) = c.im • reTest Φ + c.re • imTest Φ := fun c Φ ↦ by
    ext x
    change (c * Φ x).im = c.im * (Φ x).re + c.re * (Φ x).im
    rw [Complex.mul_im]; ring
  have hnorm_re : ∀ Φ : 𝓓((⊤ : Opens V), ℂ),
      ‖testFunctionToLpComplex (reTest Φ)‖ ≤ ‖e Φ‖ := fun Φ ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_testFunctionToLpComplex_sq]
    change _ ≤ ‖TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V) Φ‖ ^ 2
    rw [TestFunction.norm_ambientToLp_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((Φ.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))) (.of_forall fun x ↦ ?_)
    dsimp only
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm (Φ x)) 2
  have hnorm_im : ∀ Φ : 𝓓((⊤ : Opens V), ℂ),
      ‖testFunctionToLpComplex (imTest Φ)‖ ≤ ‖e Φ‖ := fun Φ ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_testFunctionToLpComplex_sq]
    change _ ≤ ‖TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V) Φ‖ ^ 2
    rw [TestFunction.norm_ambientToLp_sq]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      ((Φ.continuous.norm.pow 2).integrable_of_hasCompactSupport
        (Φ.hasCompactSupport.norm.comp_left (zero_pow two_ne_zero))) (.of_forall fun x ↦ ?_)
    dsimp only
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_im_le_norm (Φ x)) 2
  let B : 𝓓((⊤ : Opens V), ℂ) → 𝓓((⊤ : Opens V), ℂ) → ℂ := fun Φ Ψ ↦
    (T₀ (reTest Φ) (reTest Ψ) + Complex.I * T₀ (imTest Φ) (reTest Ψ)) -
      Complex.I * (T₀ (reTest Φ) (imTest Ψ) + Complex.I * T₀ (imTest Φ) (imTest Ψ))
  have hB_add_left : ∀ Φ₁ Φ₂ Ψ, B (Φ₁ + Φ₂) Ψ = B Φ₁ Ψ + B Φ₂ Ψ := fun Φ₁ Φ₂ Ψ ↦ by
    dsimp only [B]; simp only [map_add, add_apply]; ring
  have hB_add_right : ∀ Φ Ψ₁ Ψ₂, B Φ (Ψ₁ + Ψ₂) = B Φ Ψ₁ + B Φ Ψ₂ := fun Φ Ψ₁ Ψ₂ ↦ by
    dsimp only [B]; simp only [map_add]; ring
  have hB_smul_left : ∀ (c : ℂ) Φ Ψ, B (c • Φ) Ψ = c * B Φ Ψ := fun c Φ Ψ ↦ by
    dsimp only [B]
    rw [hre_smul, him_smul]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, Complex.real_smul]
    set a : ℝ := c.re
    set b : ℝ := c.im
    have hc : c = (a : ℂ) + Complex.I * (b : ℂ) := by
      rw [mul_comm Complex.I]; exact (Complex.re_add_im c).symm
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [hc]
    linear_combination (-(b : ℂ) * T₀ (imTest Φ) (reTest Ψ) +
      Complex.I * (b : ℂ) * T₀ (imTest Φ) (imTest Ψ)) * hI2
  have hB_smul_right : ∀ (c : ℂ) Φ Ψ, B Φ (c • Ψ) = starRingEnd ℂ c * B Φ Ψ := fun c Φ Ψ ↦ by
    dsimp only [B]
    rw [hre_smul, him_smul]
    simp only [map_sub, map_add, map_smul, Complex.real_smul]
    have hc : (c.re : ℂ) - Complex.I * (c.im : ℂ) = starRingEnd ℂ c := by
      apply Complex.ext <;> simp
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [← hc]
    linear_combination (-(c.im : ℂ) * T₀ (reTest Φ) (imTest Ψ) -
      Complex.I * (c.im : ℂ) * T₀ (imTest Φ) (imTest Ψ)) * hI2
  have hB_bd : ∀ Φ Ψ : 𝓓((⊤ : Opens V), ℂ),
      ‖B Φ Ψ‖ ≤ (4 * C_op * ‖e Φ‖) * ‖e Ψ‖ := by
    intro Φ Ψ
    have h1 : ‖T₀ (reTest Φ) (reTest Ψ)‖ ≤ C_op * ‖e Φ‖ * ‖e Ψ‖ :=
      (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_re Φ) hCop0)
        (hnorm_re Ψ) (norm_nonneg _) (by positivity))
    have h2 : ‖T₀ (imTest Φ) (reTest Ψ)‖ ≤ C_op * ‖e Φ‖ * ‖e Ψ‖ :=
      (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_im Φ) hCop0)
        (hnorm_re Ψ) (norm_nonneg _) (by positivity))
    have h3 : ‖T₀ (reTest Φ) (imTest Ψ)‖ ≤ C_op * ‖e Φ‖ * ‖e Ψ‖ :=
      (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_re Φ) hCop0)
        (hnorm_im Ψ) (norm_nonneg _) (by positivity))
    have h4 : ‖T₀ (imTest Φ) (imTest Ψ)‖ ≤ C_op * ‖e Φ‖ * ‖e Ψ‖ :=
      (hbd _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hnorm_im Φ) hCop0)
        (hnorm_im Ψ) (norm_nonneg _) (by positivity))
    have hI : ‖Complex.I‖ = 1 := Complex.norm_I
    dsimp only [B]
    calc ‖(T₀ (reTest Φ) (reTest Ψ) + Complex.I * T₀ (imTest Φ) (reTest Ψ)) -
            Complex.I * (T₀ (reTest Φ) (imTest Ψ) + Complex.I * T₀ (imTest Φ) (imTest Ψ))‖
        ≤ ‖T₀ (reTest Φ) (reTest Ψ) + Complex.I * T₀ (imTest Φ) (reTest Ψ)‖ +
            ‖Complex.I * (T₀ (reTest Φ) (imTest Ψ) + Complex.I * T₀ (imTest Φ) (imTest Ψ))‖ :=
          norm_sub_le _ _
      _ ≤ (‖T₀ (reTest Φ) (reTest Ψ)‖ + ‖Complex.I * T₀ (imTest Φ) (reTest Ψ)‖) +
            1 * (‖T₀ (reTest Φ) (imTest Ψ)‖ + ‖Complex.I * T₀ (imTest Φ) (imTest Ψ)‖) := by
          rw [norm_mul, hI]
          exact add_le_add (norm_add_le _ _)
            (mul_le_mul_of_nonneg_left (norm_add_le _ _) zero_le_one)
      _ = ‖T₀ (reTest Φ) (reTest Ψ)‖ + ‖T₀ (imTest Φ) (reTest Ψ)‖ +
            ‖T₀ (reTest Φ) (imTest Ψ)‖ + ‖T₀ (imTest Φ) (imTest Ψ)‖ := by
          simp only [norm_mul, hI, one_mul]; ring
      _ ≤ (4 * C_op * ‖e Φ‖) * ‖e Ψ‖ := by linarith
  have hdense : DenseRange e := by
    have h := TestFunction.denseRange_ambientToLp_restrict (E := V) (Ω := (⊤ : Opens V))
      (F := ℂ) (n := ⊤) (p := 2) (μ := (volume : Measure V)) (by norm_num)
    have h1 : ∀ (ν : Measure V) [IsFiniteMeasureOnCompacts ν],
        ν = (volume : Measure V).restrict ((⊤ : Opens V) : Set V) →
        DenseRange (TestFunction.ambientToLp ℝ (p := 2) ν :
          𝓓((⊤ : Opens V), ℂ) →L[ℝ] Lp ℂ 2 ν) := by
      rintro _ _ rfl; exact h
    have heq : (e : 𝓓((⊤ : Opens V), ℂ) → Lp ℂ 2 (volume : Measure V)) =
        (TestFunction.ambientToLp ℝ (p := 2) (volume : Measure V) :
          𝓓((⊤ : Opens V), ℂ) →L[ℝ] Lp ℂ 2 (volume : Measure V)) :=
      funext fun Φ ↦ by
        change TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V) Φ = _
        rw [TestFunction.ambientToLp_apply, TestFunction.ambientToLp_apply]
    rw [heq]
    exact h1 volume Measure.restrict_univ.symm
  let ℓ : 𝓓((⊤ : Opens V), ℂ) → (𝓓((⊤ : Opens V), ℂ) →ₗ[ℂ] ℂ) := fun Φ ↦
    { toFun Ψ := starRingEnd ℂ (B Φ Ψ)
      map_add' Ψ₁ Ψ₂ := by rw [hB_add_right, map_add]
      map_smul' c Ψ := by simp [hB_smul_right] }
  let L : 𝓓((⊤ : Opens V), ℂ) → StrongDual ℂ (Lp ℂ 2 (volume : Measure V)) :=
    fun Φ ↦ (ℓ Φ).extendOfNorm e
  have hL_eq : ∀ Φ Ψ, L Φ (e Ψ) = starRingEnd ℂ (B Φ Ψ) := fun Φ Ψ ↦
    LinearMap.extendOfNorm_eq hdense
      ⟨4 * C_op * ‖e Φ‖, fun Ψ' ↦ by simpa only [ℓ, LinearMap.coe_mk, AddHom.coe_mk,
        Complex.norm_conj] using hB_bd Φ Ψ'⟩ Ψ
  have hL_norm : ∀ Φ, ‖L Φ‖ ≤ 4 * C_op * ‖e Φ‖ := fun Φ ↦
    LinearMap.opNorm_extendOfNorm_le hdense (by positivity) fun Ψ' ↦ by
      simpa only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, Complex.norm_conj] using hB_bd Φ Ψ'
  have hL_add : ∀ Φ₁ Φ₂, L (Φ₁ + Φ₂) = L Φ₁ + L Φ₂ := fun Φ₁ Φ₂ ↦ by
    refine ContinuousLinearMap.ext fun v ↦
      congrFun (hdense.equalizer (L (Φ₁ + Φ₂)).continuous (L Φ₁ + L Φ₂).continuous
        (funext fun Ψ ↦ ?_)) v
    simp only [Function.comp_apply, add_apply, hL_eq, hB_add_left, map_add]
  have hL_smul : ∀ (c : ℂ) Φ, L (c • Φ) = starRingEnd ℂ c • L Φ := fun c Φ ↦ by
    refine ContinuousLinearMap.ext fun v ↦
      congrFun (hdense.equalizer (L (c • Φ)).continuous (starRingEnd ℂ c • L Φ).continuous
        (funext fun Ψ ↦ ?_)) v
    simp only [Function.comp_apply, smul_apply, smul_eq_mul, hL_eq, hB_smul_left, map_mul]
  let toDual := InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure V))
  let u : 𝓓((⊤ : Opens V), ℂ) →ₗ[ℂ] Lp ℂ 2 (volume : Measure V) :=
    { toFun Φ := toDual.symm (L Φ)
      map_add' Φ₁ Φ₂ := by rw [hL_add, map_add]
      map_smul' c Φ := by
        rw [hL_smul, map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
  have hu_norm : ∀ Φ, ‖u Φ‖ ≤ (4 * C_op) * ‖e Φ‖ := fun Φ ↦ by
    change ‖toDual.symm (L Φ)‖ ≤ _
    rw [toDual.symm.norm_map]
    exact hL_norm Φ
  let T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V) := u.extendOfNorm e
  refine ⟨T₂, fun φ ψ ↦ ?_⟩
  let Φ : 𝓓((⊤ : Opens V), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM φ
  let Ψ : 𝓓((⊤ : Opens V), ℂ) := TestFunction.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM ψ
  have heΦ : e Φ = testFunctionToLpComplex φ := by
    change TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V) Φ = _
    rw [testFunctionToLpComplex_def, ContinuousLinearMap.comp_apply,
      TestFunction.ambientToLp_apply, TestFunction.ambientToLp_apply]
  have heΨ : e Ψ = testFunctionToLpComplex ψ := by
    change TestFunction.ambientToLp ℂ (p := 2) (volume : Measure V) Ψ = _
    rw [testFunctionToLpComplex_def, ContinuousLinearMap.comp_apply,
      TestFunction.ambientToLp_apply, TestFunction.ambientToLp_apply]
  have hT₂Φ : T₂ (e Φ) = u Φ := LinearMap.extendOfNorm_eq hdense ⟨4 * C_op, hu_norm⟩ Φ
  have hreΦ : reTest Φ = φ := by ext x; simp [reTest, Φ]
  have himΦ : imTest Φ = 0 := by ext x; simp [imTest, Φ]
  have hreΨ : reTest Ψ = ψ := by ext x; simp [reTest, Ψ]
  have himΨ : imTest Ψ = 0 := by ext x; simp [imTest, Ψ]
  have hB_real : B Φ Ψ = T₀ φ ψ := by
    simp only [B, hreΦ, himΦ, hreΨ, himΨ, map_zero, zero_apply, mul_zero, add_zero, sub_zero]
  rw [← inner_testFunctionToLpComplex ψ, ← heΦ, ← heΨ, hT₂Φ, ← inner_conj_symm]
  change starRingEnd ℂ (inner ℂ (toDual.symm (L Φ)) (e Ψ)) = T₀ φ ψ
  rw [InnerProductSpace.toDual_symm_apply, hL_eq, starRingEnd_self_apply, hB_real]

/-- **Reduced David–Journé $T(1)$ Theorem** (`T₀(1) = 0` and `T₀^t(1) = 0`): a continuous operator
`T₀ : 𝓓(⊤, ℝ) →L[ℝ] 𝓓'(⊤, ℂ)` associated off the diagonal with a standard Calderón–Zygmund kernel
`K₀` of exponent `0 < δ ≤ 1 / 2`, satisfying WBP and vanishing on constants (`T₀(1) = T₀^t(1) = 0`),
admits a bounded complex-linear extension `T₂ : Lp ℂ 2 volume →L[ℂ] Lp ℂ 2 volume`. -/
theorem david_journe_zero_T1_exists_L2_extension
    (T₀ : 𝓓((⊤ : Opens V), ℝ) →L[ℝ] 𝓓'((⊤ : Opens V), ℂ))
    {K₀ : V → V → ℂ} {C₀ C : ℝ≥0} {δ : ℝ}
    (hK₀ : IsStandardCZKernel K₀ C₀ C δ) (hδ_half : δ ≤ (1 / 2 : ℝ))
    (hrep₀ : HasOffDiagonalKernelRep T₀ K₀)
    (hwbp₀ : HasWeakBoundednessProperty T₀)
    (hT0_1 : ∀ (ψ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, ψ x = 0 → tsupport (ψ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ η ψ + ∫ u : V, ∫ v : V, (K₀ u v - K₀ x₀ v) * (1 - (η v : ℂ)) * (ψ u : ℂ) = 0)
    (hT0_1t : ∀ (φ η : 𝓓((⊤ : Opens V), ℝ)) (x₀ : V) (R : ℝ), 0 < R →
      ∫ x : V, φ x = 0 → tsupport (φ : V → ℝ) ⊆ ball x₀ R →
      (∀ x ∈ ball x₀ (2 * R), η x = 1) →
      T₀ φ η + ∫ u : V, ∫ v : V, (K₀ v u - K₀ v x₀) * (1 - (η v : ℂ)) * (φ u : ℂ) = 0) :
    ∃ T₂ : Lp ℂ 2 (volume : Measure V) →L[ℂ] Lp ℂ 2 (volume : Measure V),
      ∀ φ ψ : 𝓓((⊤ : Opens V), ℝ),
        ∫ x : V, T₂ (testFunctionToLpComplex φ) x * (ψ x : ℂ) = T₀ φ ψ := by
  obtain ⟨C_op, hCop0, hbd⟩ := norm_zeroT1_pairing_le T₀ hK₀ hδ_half hrep₀ hwbp₀ hT0_1 hT0_1t
  exact exists_L2_extension_of_bilinear_bound T₀ hCop0 hbd

end ZeroT1Proof

end MeasureTheory

end
