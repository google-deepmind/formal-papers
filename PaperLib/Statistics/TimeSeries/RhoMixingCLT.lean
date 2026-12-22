module

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Statistics.TimeSeries.RhoMixingVariance
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Characteristic-Function Coupling and Central Limit Theorem under $\rho$-Mixing

This module proves characteristic-function factorization for separated blocks under $\rho$-mixing
and Peligrad's uniform-integrability central limit theorem for stationary $\rho$-mixing sequences:

- `ProbabilityTheory.norm_charFun_separated_blocks_sub_prod_le`: for $k$ blocks of length $m$
  separated by gaps $p$,
  $\|\varphi_{B_{k,m,p}}(t) - (\varphi_{S_m}(t))^k\| \le 4 \max(k - 1, 0) \rho_X(p + 1)$.
- `ProbabilityTheory.tendstoInDistribution_div_partialSumStd_of_uniformIntegrable_sq`: if
  $X = (X_t)_{t \in \mathbb{Z}}$ is measurable, strictly stationary, centered in $L^2(\mu)$,
  $\rho$-mixing ($\rho_X(k) \to 0$), $\mathrm{Var}_\mu(S_n) \to \infty$, and
  $\bigl((S_n / \sigma_n)^2\bigr)_{n \ge 1}$ is uniformly integrable in $L^1(\mu)$, then
  $S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$ as $n \to \infty$.

## Main declarations

- `ProbabilityTheory.norm_charFun_separated_blocks_sub_prod_le`: characteristic-function coupling
  for separated blocks.
- `ProbabilityTheory.tendstoInDistribution_div_partialSumStd_of_uniformIntegrable_sq`: Peligrad's
  uniform-integrability CLT under $\rho$-mixing.

## References

* Muneya Matsui, *Can we further improve the central limit theorem for stationary $ρ$-mixing
  sequences $?$*, arXiv:2609.04638 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Real
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

section BlockCharFun

open TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private lemma charFun_map_real_eq {Y : Ω → ℝ} (hY : Measurable Y) (t : ℝ) :
    charFun (μ.map Y) t = ∫ ω, Complex.exp (↑(t * Y ω) * Complex.I) ∂μ := by
  rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  push_cast; ring_nf

/-- Characteristic-function factorization for separated blocks: for $k$ blocks of length $m$
separated by gaps $p$,
$\|\varphi_{B_{k,m,p}}(t) - (\varphi_{S_m}(t))^k\| \le 4 \max(k - 1, 0) \rho_X(p + 1)$. -/
theorem norm_charFun_separated_blocks_sub_prod_le {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (k m p : ℕ) (t : ℝ) :
    ‖charFun (μ.map fun ω ↦ ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) t -
      (charFun (μ.map (partialSum X m)) t) ^ k‖ ≤
      4 * ((k - 1 : ℕ) : ℝ) * processRhoMixing X μ (p + 1) := by
  have hL_char : ∀ s : ℤ,
      charFun (μ.map (shiftedPartialSum X s m)) t = charFun (μ.map (partialSum X m)) t := by
    intro s
    have hsm : Measurable (shiftedPartialSum X s m) := measurable_shiftedPartialSum hX s m
    have h0m : Measurable (partialSum X m) := measurable_shiftedPartialSum hX 0 m
    rw [charFun_map_real_eq hsm, charFun_map_real_eq h0m]
    have hid : IdentDistrib (shiftedPartialSum X s m) (partialSum X m) μ μ := by
      let Φ : Ω → (ℤ → ℝ) := fun ω u ↦ X u ω
      let sum0 : (ℤ → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.Icc (1 : ℤ) (m : ℤ), x i
      have hΦ : Measurable Φ := Measurable.of_eval hX
      have hsum0 : Measurable sum0 := Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
      refine ⟨hsm.aemeasurable, h0m.aemeasurable, ?_⟩
      have h1 : shiftedPartialSum X s m = sum0 ∘ (intCoordShift s ∘ Φ) := by
        ext ω
        simp only [shiftedPartialSum_apply, sum0, Function.comp_apply, intCoordShift_apply, Φ]
        refine Finset.sum_bij (fun i _ ↦ i - s) ?_ ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        · intro i₁ _ i₂ _ h; omega
        · intro j hj; refine ⟨j + s, ?_, by omega⟩; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro i _; congr 1; omega
      have h0 : partialSum X m = sum0 ∘ Φ := by
        ext ω; simp only [partialSum_apply, shiftedPartialSum_apply, sum0, Function.comp_apply, Φ,
          zero_add]
      rw [h1, h0, ← Measure.map_map hsum0 ((measurable_intCoordShift s).comp hΦ),
        ← Measure.map_map hsum0 hΦ, ← Measure.map_map (measurable_intCoordShift s) hΦ,
        hstat.map_intShift s]
    have hid_c : IdentDistrib (fun ω ↦ Complex.exp (↑(t * shiftedPartialSum X s m ω) * Complex.I))
        (fun ω ↦ Complex.exp (↑(t * partialSum X m ω) * Complex.I)) μ μ := by
      simpa [Function.comp_def] using
        hid.comp (u := fun y : ℝ ↦ Complex.exp (↑(t * y) * Complex.I)) (by fun_prop)
    exact hid_c.integral_eq
  induction k with
  | zero =>
    have h0 : (fun ω : Ω ↦ ∑ j ∈ Finset.range 0,
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) = fun _ ↦ (0 : ℝ) := by
      ext ω; simp
    rw [h0, pow_zero]
    simp
  | succ k ih =>
    cases k with
    | zero =>
      have h1 : (fun ω : Ω ↦ ∑ j ∈ Finset.range 1,
          shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) = partialSum X m := by
        ext ω; simp
      rw [h1, pow_one, sub_self, norm_zero]
      simp
    | succ k' =>
      let B : Ω → ℝ := fun ω ↦
        ∑ j ∈ Finset.range (k' + 1), shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω
      let L : Ω → ℝ := shiftedPartialSum X (((k' + 1) * (m + p) : ℕ) : ℤ) m
      have hB_meas : Measurable B :=
        Finset.measurable_sum _ fun j _ ↦ measurable_shiftedPartialSum hX _ m
      have hL_meas : Measurable L := measurable_shiftedPartialSum hX _ m
      have hsplit : (fun ω : Ω ↦
          ∑ j ∈ Finset.range (k' + 2), shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) =
          fun ω ↦ B ω + L ω := by
        ext ω; dsimp only [B, L]; rw [Finset.sum_range_succ]
      rw [hsplit]
      let t₁ : ℤ := ((k' * (m + p) : ℕ) : ℤ) + (m : ℤ)
      have hmU : Measurable[pastSigma X t₁] (fun ω ↦ t * B ω) := by
        refine measurable_const.mul (Finset.measurable_sum _ fun j hj ↦ ?_)
        have hj_le : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hle : ((j * (m + p) : ℕ) : ℤ) + (m : ℤ) ≤ t₁ := by
          dsimp only [t₁]; push_cast
          nlinarith [Nat.cast_le (α := ℤ).mpr hj_le]
        exact (measurable_pastSigma_shiftedPartialSum ((j * (m + p) : ℕ) : ℤ) m).mono
          (pastSigma_mono X hle) le_rfl
      have hmV : Measurable[futureSigma X (t₁ + ((p + 1 : ℕ) : ℤ))] (fun ω ↦ t * L ω) := by
        have heq : t₁ + ((p + 1 : ℕ) : ℤ) = (((k' + 1) * (m + p) : ℕ) : ℤ) + 1 := by
          dsimp only [t₁]; push_cast; ring
        rw [heq]
        exact measurable_const.mul (measurable_futureSigma_shiftedPartialSum _ m)
      have hstep := norm_integral_cexp_mul_sub_le_four_mul_rhoMixing (μ := μ)
        (pastSigma_le hX t₁) (futureSigma_le hX _) hmU hmV
      have hev1 : (∫ ω, Complex.exp (↑(t * B ω) * Complex.I) *
          Complex.exp (↑(t * L ω) * Complex.I) ∂μ) = charFun (μ.map fun ω ↦ B ω + L ω) t := by
        have hcf : charFun (μ.map fun ω ↦ B ω + L ω) t =
            ∫ ω, Complex.exp (↑(t * (B ω + L ω)) * Complex.I) ∂μ :=
          charFun_map_real_eq (μ := μ) (hB_meas.add hL_meas) t
        rw [hcf]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        dsimp only
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      have hevB : (∫ ω, Complex.exp (↑(t * B ω) * Complex.I) ∂μ) = charFun (μ.map B) t :=
        (charFun_map_real_eq hB_meas t).symm
      have hevL : (∫ ω, Complex.exp (↑(t * L ω) * Complex.I) ∂μ) =
          charFun (μ.map (partialSum X m)) t := by
        rw [← charFun_map_real_eq hL_meas t, hL_char]
      rw [hev1, hevB, hevL] at hstep
      have hrho := rhoMixing_pastSigma_futureSigma_le X μ t₁ (p + 1)
      have hstep' : ‖charFun (μ.map fun ω ↦ B ω + L ω) t -
          charFun (μ.map B) t * charFun (μ.map (partialSum X m)) t‖ ≤
          4 * processRhoMixing X μ (p + 1) :=
        hstep.trans (by gcongr)
      have htri : ‖charFun (μ.map fun ω ↦ B ω + L ω) t -
          (charFun (μ.map (partialSum X m)) t) ^ (k' + 2)‖ ≤
          ‖charFun (μ.map fun ω ↦ B ω + L ω) t -
            charFun (μ.map B) t * charFun (μ.map (partialSum X m)) t‖ +
          ‖charFun (μ.map B) t - (charFun (μ.map (partialSum X m)) t) ^ (k' + 1)‖ *
            ‖charFun (μ.map (partialSum X m)) t‖ := by
        have hid : charFun (μ.map fun ω ↦ B ω + L ω) t -
            (charFun (μ.map (partialSum X m)) t) ^ (k' + 2) =
            (charFun (μ.map fun ω ↦ B ω + L ω) t -
              charFun (μ.map B) t * charFun (μ.map (partialSum X m)) t) +
            (charFun (μ.map B) t - (charFun (μ.map (partialSum X m)) t) ^ (k' + 1)) *
              charFun (μ.map (partialSum X m)) t := by
          rw [pow_succ]; ring
        rw [hid]
        exact (norm_add_le _ _).trans (by rw [norm_mul])
      have hcf1 : ‖charFun (μ.map (partialSum X m)) t‖ ≤ 1 := norm_charFun_le_one t
      have hnn_ih : 0 ≤ 4 * (((k' + 1 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1) := by
        have := processRhoMixing_nonneg X μ (p + 1); positivity
      have hmul_ih : ‖charFun (μ.map B) t - (charFun (μ.map (partialSum X m)) t) ^ (k' + 1)‖ *
          ‖charFun (μ.map (partialSum X m)) t‖ ≤
          4 * (((k' + 1 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1) := by
        calc
          ‖charFun (μ.map B) t - (charFun (μ.map (partialSum X m)) t) ^ (k' + 1)‖ *
              ‖charFun (μ.map (partialSum X m)) t‖
              ≤ (4 * (((k' + 1 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1)) * 1 := by
                gcongr
          _ = 4 * (((k' + 1 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1) := by ring
      have hcast_k : (((k' + 2 - 1 : ℕ) : ℝ)) = 1 + (((k' + 1 - 1 : ℕ) : ℝ)) := by
        simp only [Nat.add_sub_cancel]; push_cast; ring
      calc
        ‖charFun (μ.map fun ω ↦ B ω + L ω) t -
            (charFun (μ.map (partialSum X m)) t) ^ (k' + 2)‖
            ≤ 4 * processRhoMixing X μ (p + 1) +
                4 * (((k' + 1 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1) := by linarith
        _ = 4 * (((k' + 2 - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p + 1) := by
              rw [hcast_k]; ring

private lemma norm_pow_sub_pow_le {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z ^ k - w ^ k‖ ≤ (k : ℝ) * ‖z - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hid : z ^ (k + 1) - w ^ (k + 1) = (z - w) * z ^ k + w * (z ^ k - w ^ k) := by
      rw [pow_succ, pow_succ]; ring
    rw [hid]
    have h1 : ‖(z - w) * z ^ k‖ ≤ ‖z - w‖ := by
      rw [norm_mul, norm_pow]
      have hzk : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) hz
      nlinarith [norm_nonneg (z - w)]
    have h2 : ‖w * (z ^ k - w ^ k)‖ ≤ (k : ℝ) * ‖z - w‖ := by
      rw [norm_mul]
      calc
        ‖w‖ * ‖z ^ k - w ^ k‖ ≤ 1 * ((k : ℝ) * ‖z - w‖) := by gcongr
        _ = (k : ℝ) * ‖z - w‖ := one_mul _
    push_cast
    linarith [norm_add_le ((z - w) * z ^ k) (w * (z ^ k - w ^ k))]

private lemma integral_abs_le_sqrt_integral_sq {W : Ω → ℝ} (hW : MemLp W 2 μ) :
    ∫ ω, |W ω| ∂μ ≤ Real.sqrt (∫ ω, W ω ^ 2 ∂μ) := by
  have hW1 : Integrable (fun ω ↦ |W ω|) μ := (hW.integrable one_le_two).norm
  have hW2 : Integrable (fun ω ↦ W ω ^ 2) μ :=
    (memLp_two_iff_integrable_sq hW.aestronglyMeasurable).mp hW
  set u : ℝ := Real.sqrt (∫ ω, W ω ^ 2 ∂μ)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  rcases eq_or_lt_of_le hu_nn with hu0 | hu_pos
  · have hsq_int0 : ∫ ω, W ω ^ 2 ∂μ = 0 := by
      have hnonneg : 0 ≤ ∫ ω, W ω ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hsq : u ^ 2 = ∫ ω, W ω ^ 2 ∂μ := Real.sq_sqrt hnonneg
      rw [← hu0] at hsq
      linarith
    have hae0 : (fun ω ↦ W ω ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hW2).mp hsq_int0
    have habs0 : (fun ω ↦ |W ω|) =ᵐ[μ] 0 := by
      filter_upwards [hae0] with ω hω
      have hWω : W ω = 0 := sq_eq_zero_iff.mp hω
      simp [hWω]
    simp [integral_congr_ae habs0, hu0]
  · have hpt : ∀ ω, |W ω| ≤ u / 2 + W ω ^ 2 / (2 * u) := by
      intro ω
      have hsq_nn : 0 ≤ (|W ω| - u) ^ 2 := sq_nonneg _
      have husq : u ^ 2 = ∫ ω, W ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
      rw [sub_sq, sq_abs, husq] at hsq_nn
      have hmul : 2 * u * |W ω| ≤ u ^ 2 + W ω ^ 2 := by
        rw [husq]; linarith
      calc
        |W ω| = (2 * u * |W ω|) / (2 * u) := by field_simp [hu_pos.ne']
        _ ≤ (u ^ 2 + W ω ^ 2) / (2 * u) := div_le_div_of_nonneg_right hmul (by positivity)
        _ = u / 2 + W ω ^ 2 / (2 * u) := by field_simp [hu_pos.ne']
    refine (integral_mono hW1 ((integrable_const _).add (hW2.div_const _)) hpt).trans_eq ?_
    change ∫ ω, (u / 2 + W ω ^ 2 / (2 * u)) ∂μ = u
    rw [integral_add (integrable_const _) (hW2.div_const _), integral_const, probReal_univ,
      one_smul, integral_div]
    have husq : u ^ 2 = ∫ ω, W ω ^ 2 ∂μ := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← husq]
    field_simp [hu_pos.ne']
    ring

private lemma norm_charFun_map_add_sub_le {Y W : Ω → ℝ} (hY : Measurable Y) (hW : MemLp W 2 μ)
    (t : ℝ) :
    ‖charFun (μ.map fun ω ↦ Y ω + W ω) t - charFun (μ.map Y) t‖ ≤
      |t| * Real.sqrt (∫ ω, W ω ^ 2 ∂μ) := by
  have hYm : AEMeasurable Y μ := hY.aemeasurable
  have hWm : AEMeasurable W μ := hW.aemeasurable
  have hint1 : Integrable (fun ω ↦ Complex.exp (↑(t * (Y ω + W ω)) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hint2 : Integrable (fun ω ↦ Complex.exp (↑(t * Y ω) * Complex.I)) μ :=
    Integrable.of_bound (by fun_prop) 1 (.of_forall fun ω ↦ by
      rw [Complex.norm_exp_ofReal_mul_I])
  have hi1 : ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂μ.map (fun ω ↦ Y ω + W ω) =
      ∫ ω, Complex.exp (↑t * ↑(Y ω + W ω) * Complex.I) ∂μ :=
    integral_map (hYm.add hWm) (by fun_prop)
  have hi2 : ∫ x : ℝ, Complex.exp (↑t * ↑x * Complex.I) ∂μ.map Y =
      ∫ ω, Complex.exp (↑t * ↑(Y ω) * Complex.I) ∂μ :=
    integral_map hYm (by fun_prop)
  rw [charFun_apply_real, charFun_apply_real, hi1, hi2, ← integral_sub]
  · calc
      ‖∫ ω, (Complex.exp (↑t * ↑(Y ω + W ω) * Complex.I) -
          Complex.exp (↑t * ↑(Y ω) * Complex.I)) ∂μ‖
          ≤ ∫ ω, ‖Complex.exp (↑t * ↑(Y ω + W ω) * Complex.I) -
              Complex.exp (↑t * ↑(Y ω) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t| * |W ω| ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            ((hW.integrable one_le_two).norm.const_mul |t|) (.of_forall fun ω ↦ ?_)
          dsimp only
          have hfac : Complex.exp (↑t * ↑(Y ω + W ω) * Complex.I) -
              Complex.exp (↑t * ↑(Y ω) * Complex.I) =
              Complex.exp (↑t * ↑(Y ω) * Complex.I) *
                (Complex.exp (↑(t * W ω) * Complex.I) - 1) := by
            rw [mul_sub, mul_one, ← Complex.exp_add]
            congr 1; push_cast; ring_nf
          rw [hfac, norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
            mul_comm (↑(t * W ω)) Complex.I]
          exact (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * W ω)).trans_eq (abs_mul t (W ω))
      _ = |t| * ∫ ω, |W ω| ∂μ := integral_const_mul _ _
      _ ≤ |t| * Real.sqrt (∫ ω, W ω ^ 2 ∂μ) := by
          gcongr; exact integral_abs_le_sqrt_integral_sq hW
  · refine hint1.congr (.of_forall fun ω ↦ ?_)
    push_cast; ring_nf
  · refine hint2.congr (.of_forall fun ω ↦ ?_)
    push_cast; ring_nf

private lemma std_add_le_clt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Real.sqrt Var[fun ω ↦ f ω + g ω; μ] ≤ Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ] := by
  change Real.sqrt Var[f + g; μ] ≤ _
  have hcov : cov[f, g; μ] ≤ Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by
    have h1 := (le_abs_self _).trans (abs_cov_le_rhoMixing_mul_sqrt_var (mA := ⊤) (mB := ⊤)
      (fun _ _ ↦ trivial) (fun _ _ ↦ trivial) hf hg)
    have hrho := rhoMixing_le_one (⊤ : MeasurableSpace Ω) ⊤ μ
    calc
      cov[f, g; μ] ≤ rhoMixing (⊤ : MeasurableSpace Ω) ⊤ μ *
          Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := h1
      _ ≤ 1 * Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by gcongr
      _ = Real.sqrt Var[f; μ] * Real.sqrt Var[g; μ] := by ring
  have hsq : Var[f + g; μ] ≤ (Real.sqrt Var[f; μ] + Real.sqrt Var[g; μ]) ^ 2 := by
    rw [variance_add hf hg, add_sq, Real.sq_sqrt (variance_nonneg _ μ),
      Real.sq_sqrt (variance_nonneg _ μ)]
    linarith
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

omit [MeasurableSpace Ω] in
private lemma shiftedPartialSum_sub_separated_blocks (X : ℤ → Ω → ℝ) (k m p n : ℕ)
    (hk : 1 ≤ k) (hkn : k * (m + p) ≤ n) (ω : Ω) :
    partialSum X n ω - ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω =
      (∑ j ∈ Finset.range (k - 1),
        shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) +
      shiftedPartialSum X ((k * (m + p) - p : ℕ) : ℤ) (n - (k * (m + p) - p)) ω := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      have hn_eq : m + (n - m) = n := by omega
      have hs := shiftedPartialSum_add X 0 m (n - m) ω
      rw [hn_eq, zero_add] at hs
      have hrem_eq : 1 * (m + p) - p = m := by omega
      simp only [Nat.sub_self, Finset.range_one, Finset.sum_singleton, zero_mul,
        Nat.cast_zero, Finset.range_zero, Finset.sum_empty, zero_add, hrem_eq, partialSum_apply]
      linarith
    | succ k' =>
      have hmul1 : (k' + 1) * (m + p) = k' * (m + p) + m + p := by ring
      have hmul2 : (k' + 1 + 1) * (m + p) = (k' + 1) * (m + p) + m + p := by ring
      have hk'_le : (k' + 1) * (m + p) ≤ n := by nlinarith
      have hprev := ih (by omega) hk'_le
      rw [Finset.sum_range_succ, Nat.add_sub_cancel] at hprev ⊢
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      let pe : ℕ := (k' + 1) * (m + p) - p
      have hpe_add : pe + p = (k' + 1) * (m + p) := by dsimp only [pe]; omega
      have hpe2 : (k' + 1 + 1) * (m + p) - p = pe + p + m := by
        rw [hmul2, ← hpe_add]; omega
      have hrem_split : n - pe = p + (m + (n - ((k' + 1 + 1) * (m + p) - p))) := by
        rw [hpe2]; omega
      have hs1 := shiftedPartialSum_add X (pe : ℤ) p
        (m + (n - ((k' + 1 + 1) * (m + p) - p))) ω
      have hs2 := shiftedPartialSum_add X ((pe : ℤ) + (p : ℤ)) m
        (n - ((k' + 1 + 1) * (m + p) - p)) ω
      have hc1 : ((pe : ℤ) + (p : ℤ)) = (((k' + 1) * (m + p) : ℕ) : ℤ) := by
        exact_mod_cast hpe_add
      have hc2 : ((pe : ℤ) + (p : ℤ)) + (m : ℤ) =
          (((k' + 1 + 1) * (m + p) - p : ℕ) : ℤ) := by
        rw [hpe2]; push_cast; ring
      have hc3 : (((k' * (m + p) + m : ℕ) : ℤ)) = (pe : ℤ) := by
        have : k' * (m + p) + m = pe := by dsimp only [pe]; rw [hmul1]; omega
        exact_mod_cast this
      rw [hrem_split, hs1, hs2, hc2, hc1] at hprev
      rw [hc3]
      linarith

private lemma std_sub_separated_blocks_le {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    {k m p n : ℕ} (hk : 1 ≤ k) (hkn : k * (m + p) ≤ n) :
    Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω; μ] ≤
      ((k - 1 : ℕ) : ℝ) * partialSumStd X μ p +
        partialSumStd X μ (n - (k * (m + p) - p)) := by
  have hdecomp : (fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range k,
        shiftedPartialSum X ((j * (m + p) : ℕ) : ℤ) m ω) =
      fun ω ↦ (∑ j ∈ Finset.range (k - 1),
        shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) +
      shiftedPartialSum X ((k * (m + p) - p : ℕ) : ℤ) (n - (k * (m + p) - p)) ω := by
    ext ω; exact shiftedPartialSum_sub_separated_blocks X k m p n hk hkn ω
  have hsum_std : ∀ r : ℕ,
      Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range r,
        shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω; μ] ≤
        (r : ℝ) * partialSumStd X μ p := by
    intro r
    induction r with
    | zero =>
      have h0 : (fun _ : Ω ↦ (0 : ℝ)) = 0 := rfl
      simp [h0]
    | succ r ihr =>
      have hsp : (fun ω ↦ ∑ j ∈ Finset.range (r + 1),
          shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) =
          fun ω ↦ (∑ j ∈ Finset.range r,
            shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) +
            shiftedPartialSum X ((r * (m + p) + m : ℕ) : ℤ) p ω := by
        ext ω; rw [Finset.sum_range_succ]
      rw [hsp]
      have hm1 : MemLp (fun ω ↦ ∑ j ∈ Finset.range r,
          shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) 2 μ :=
        memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ p
      have hm2 := memLp_shiftedPartialSum hX hstat hX2 ((r * (m + p) + m : ℕ) : ℤ) p
      have hstep := std_add_le_clt hm1 hm2
      rw [variance_shiftedPartialSum_eq hX hstat _ p] at hstep
      have hr1 : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
      rw [hr1]
      simp only [partialSumStd_def] at ihr ⊢
      linarith
  rw [hdecomp]
  have hm1 : MemLp (fun ω ↦ ∑ j ∈ Finset.range (k - 1),
      shiftedPartialSum X ((j * (m + p) + m : ℕ) : ℤ) p ω) 2 μ :=
    memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ p
  have hm2 := memLp_shiftedPartialSum hX hstat hX2
    ((k * (m + p) - p : ℕ) : ℤ) (n - (k * (m + p) - p))
  have hstep := std_add_le_clt hm1 hm2
  rw [variance_shiftedPartialSum_eq hX hstat _ (n - (k * (m + p) - p))] at hstep
  have h1 := hsum_std (k - 1)
  simp only [partialSumStd_def] at h1 ⊢
  linarith

private lemma exists_block_schedule {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop) :
    ∃ (k m p : ℕ → ℕ),
      Tendsto k atTop atTop ∧
      Tendsto m atTop atTop ∧
      Tendsto p atTop atTop ∧
      (∀ᶠ n in atTop, 1 ≤ k n ∧ 1 ≤ m n ∧ 1 ≤ p n ∧ k n * (m n + p n) ≤ n) ∧
      Tendsto (fun n ↦ (k n : ℝ) * processRhoMixing X μ (p n + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (k n : ℝ) * (partialSumStd X μ (m n) / partialSumStd X μ n) ^ 2)
        atTop (𝓝 1) ∧
      Tendsto (fun n ↦ Var[fun ω ↦ partialSum X n ω / partialSumStd X μ n -
        (∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
          partialSumStd X μ n; μ]) atTop (𝓝 0) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hrpow⟩ :=
    exists_rpow_bounds_partialSumStd hX hstat hX2 hmix hvar_inf
  let u : ℕ → ℕ := fun n ↦ Nat.floor ((n : ℝ) ^ (1 / 40 : ℝ))
  let ε : ℕ → ℝ := fun n ↦ processRhoMixing X μ (u n) + (n : ℝ) ^ (-(1 / 40 : ℝ))
  let k : ℕ → ℕ := fun n ↦ max 1 (min (u n) (Nat.floor ((ε n) ^ (-(1 / 2 : ℝ)))))
  let p : ℕ → ℕ := fun n ↦ Nat.floor (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ))
  let m : ℕ → ℕ := fun n ↦ n / k n - p n
  have hu_atTop : Tendsto u atTop atTop :=
    (Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨(b : ℝ), by simp⟩).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop)
  have hε_pos : ∀ n : ℕ, 1 ≤ n → 0 < ε n := by
    intro n hn
    have hnn := processRhoMixing_nonneg X μ (u n)
    have hpos : 0 < (n : ℝ) ^ (-(1 / 40 : ℝ)) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
    dsimp only [ε]; linarith
  have hε_tendsto : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ processRhoMixing X μ (u n)) atTop (𝓝 0) := hmix.comp hu_atTop
    have h2 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 40 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 40)).comp tendsto_natCast_atTop_atTop
    simpa [ε] using h1.add h2
  have hk_atTop : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hu_atTop b
    have hε_inv : Tendsto (fun n ↦ (ε n) ^ (-(1 / 2 : ℝ))) atTop atTop := by
      have h1 : Tendsto (fun n ↦ (ε n)⁻¹ ^ (1 / 2 : ℝ)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
          (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
            ⟨hε_tendsto, (eventually_ge_atTop 1).mono fun n hn ↦ hε_pos n hn⟩))
      refine h1.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.rpow_neg (hε_pos n hn).le, Real.inv_rpow (hε_pos n hn).le]
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp hε_inv (b : ℝ)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have h1 : b ≤ u n := hN₁ n ((le_max_left _ _).trans hn)
    have h2 : b ≤ Nat.floor ((ε n) ^ (-(1 / 2 : ℝ))) :=
      Nat.le_floor (hN₂ n ((le_max_right _ _).trans hn))
    exact (le_min h1 h2).trans (le_max_right _ _)
  have hk_le_rpow : ∀ n : ℕ, 1 ≤ n → (k n : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := by
    intro n hn
    have h1 : k n ≤ max 1 (u n) := by
      dsimp only [k]
      exact max_le_max_left 1 (min_le_left _ _)
    have h2 : (u n : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
    have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    have h4 : (k n : ℝ) ≤ max 1 (u n : ℝ) := by exact_mod_cast h1
    exact h4.trans (max_le h3 h2)
  have hdiv_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (19 / 20 : ℝ) ≤ ((n / k n : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 ^ 45)] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hk_pos : (0 : ℝ) < (k n : ℝ) := Nat.cast_pos.mpr (le_max_left 1 _)
    have hk_ub := hk_le_rpow n hn1
    have hfl : (n : ℝ) / (k n : ℝ) - 1 ≤ ((n / k n : ℕ) : ℝ) := by
      have hlt : (n : ℝ) / (k n : ℝ) < ((n / k n : ℕ) : ℝ) + 1 := by
        have hk1 : 1 ≤ k n := le_max_left 1 _
        have hmod : n < (n / k n + 1) * k n := by
          have := Nat.lt_mul_div_succ n (by omega : 0 < k n)
          nlinarith
        have hmod_r : (n : ℝ) < (((n / k n : ℕ) : ℝ) + 1) * (k n : ℝ) := by exact_mod_cast hmod
        exact (div_lt_iff₀ hk_pos).mpr hmod_r
      linarith
    have h1 : (n : ℝ) ^ (19 / 20 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (19 / 20 : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (n : ℝ) ^ (19 / 20 : ℝ) :=
        Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
      linarith
    have h2 : 2 * (n : ℝ) ^ (19 / 20 : ℝ) ≤ (n : ℝ) ^ (39 / 40 : ℝ) := by
      have hpow : (2 * (n : ℝ) ^ (19 / 20 : ℝ)) ^ (40 : ℝ) ≤
          ((n : ℝ) ^ (39 / 40 : ℝ)) ^ (40 : ℝ) := by
        rw [mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
          ← Real.rpow_mul hn_pos.le]
        norm_num
        have hsplit : (n : ℝ) ^ (39 : ℕ) = (n : ℝ) ^ (38 : ℕ) * (n : ℝ) := by ring
        rw [hsplit, mul_comm ((n : ℝ) ^ (38 : ℕ))]
        have hn_ge2 : (1099511627776 : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show 1099511627776 ≤ n by omega)
        gcongr
      exact (Real.rpow_le_rpow_iff (by positivity) (by positivity)
        (by norm_num : (0 : ℝ) < 40)).mp hpow
    have h3 : (n : ℝ) ^ (39 / 40 : ℝ) ≤ (n : ℝ) / (k n : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      calc
        (n : ℝ) ^ (39 / 40 : ℝ) * (k n : ℝ)
            ≤ (n : ℝ) ^ (39 / 40 : ℝ) * (n : ℝ) ^ (1 / 40 : ℝ) := by gcongr
        _ = (n : ℝ) ^ (39 / 40 + 1 / 40 : ℝ) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) := by norm_num
    linarith
  have hp_atTop : Tendsto p atTop atTop := by
    have hdiv_atTop : Tendsto (fun n ↦ n / k n) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop)
        (b : ℝ)
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hdiv_ge
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      have h1 : (b : ℝ) ≤ ((n / k n : ℕ) : ℝ) :=
        (hN₁ n ((le_max_left _ _).trans hn)).trans (hN₂ n ((le_max_right _ _).trans hn))
      exact_mod_cast h1
    exact (Nat.floor_mono.tendsto_atTop_atTop fun b ↦ ⟨(b : ℝ), by simp⟩).comp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp
        (tendsto_natCast_atTop_atTop.comp hdiv_atTop))
  have hm_atTop : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hdiv_ge
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19 / 20)).comp tendsto_natCast_atTop_atTop)
      (2 * ((b : ℝ) + 4))
    refine ⟨max (max N₁ N₂) (2 ^ 45), fun n hn ↦ ?_⟩
    have hn45 : 2 ^ 45 ≤ n := (le_max_right _ _).trans hn
    have hq_ge : (n : ℝ) ^ (19 / 20 : ℝ) ≤ ((n / k n : ℕ) : ℝ) :=
      hN₁ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    have hq_pos : 0 < ((n / k n : ℕ) : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity) _) hq_ge
    have hp_le : (p n : ℝ) ≤ ((n / k n : ℕ) : ℝ) / 2 := by
      have hp1 : (p n : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) := Nat.floor_le (by positivity)
      have hq_ge4 : (4 : ℝ) ≤ ((n / k n : ℕ) : ℝ) := by
        have hb := hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
        dsimp only [Function.comp_apply] at hb
        linarith [Nat.cast_nonneg (α := ℝ) b]
      have hp3 : ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ ((n / k n : ℕ) : ℝ) / 2 := by
        have hpow : (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (20 : ℝ) ≤
            (((n / k n : ℕ) : ℝ) / 2) ^ (20 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]
          norm_num
          rw [div_pow, le_div_iff₀ (by positivity)]
          have h2_20 : (2 : ℝ) ^ (20 : ℕ) ≤ ((n / k n : ℕ) : ℝ) ^ (19 : ℕ) := by
            have hr : (2 : ℝ) ^ (20 : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (19 : ℝ) :=
              (show (2 : ℝ) ^ (20 : ℝ) ≤ (4 : ℝ) ^ (19 : ℝ) by norm_num).trans
                (Real.rpow_le_rpow (by positivity) hq_ge4 (by norm_num))
            simpa only [Real.rpow_ofNat] using hr
          calc
            ((n / k n : ℕ) : ℝ) * (2 : ℝ) ^ (20 : ℕ)
                ≤ ((n / k n : ℕ) : ℝ) * ((n / k n : ℕ) : ℝ) ^ (19 : ℕ) := by gcongr
            _ = ((n / k n : ℕ) : ℝ) ^ (20 : ℕ) := by ring
        exact (Real.rpow_le_rpow_iff (by positivity) (by positivity)
          (by norm_num : (0 : ℝ) < 20)).mp hpow
      exact hp1.trans hp3
    have hm_r : (b : ℝ) ≤ (m n : ℝ) := by
      have hp_le_div : p n ≤ n / k n := by
        exact_mod_cast hp_le.trans (div_le_self (Nat.cast_nonneg _) (by norm_num))
      have hsub : ((n / k n : ℕ) : ℝ) - (p n : ℝ) = (m n : ℝ) := by
        dsimp only [m]; rw [Nat.cast_sub hp_le_div]
      have hb4 : 2 * ((b : ℝ) + 4) ≤ (n : ℝ) ^ ((19 : ℝ) / 20) :=
        hN₂ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have hq_ge' : 2 * ((b : ℝ) + 4) ≤ ((n / k n : ℕ) : ℝ) := hb4.trans hq_ge
      linarith [Nat.cast_nonneg (α := ℝ) b]
    exact_mod_cast hm_r
  have hev_valid : ∀ᶠ n in atTop, 1 ≤ k n ∧ 1 ≤ m n ∧ 1 ≤ p n ∧ k n * (m n + p n) ≤ n := by
    filter_upwards [eventually_ge_atTop (2 ^ 45), tendsto_atTop.mp hm_atTop 1,
      tendsto_atTop.mp hp_atTop 1] with n _ hm1 hp1
    refine ⟨le_max_left 1 _, hm1, hp1, ?_⟩
    have hmp : m n + p n ≤ n / k n := by dsimp only [m] at hm1 ⊢; omega
    exact (Nat.mul_le_mul_left (k n) hmp).trans (Nat.mul_div_le n (k n))
  have hkrho : Tendsto (fun n ↦ (k n : ℝ) * processRhoMixing X μ (p n + 1)) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n ↦ (ε n) ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      have hcont : Continuous fun x : ℝ ↦ x ^ (1 / 2 : ℝ) :=
        Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by norm_num)
      simpa [Function.comp_def] using (hcont.tendsto 0).comp hε_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg _) (processRhoMixing_nonneg X μ _)) ?_
    have hε_lt1 : ∀ᶠ n in atTop, ε n ≤ 1 :=
      ((tendsto_order.mp hε_tendsto).2 1 one_pos).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (2 ^ 45), hdiv_ge, hε_lt1] with n hn hdiv hε1
    have hn1 : 1 ≤ n := by omega
    have hεp := hε_pos n hn1
    have hu_le_p1 : u n ≤ p n + 1 := by
      rw [← Nat.cast_le (α := ℝ)]
      have hu_r : (u n : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) := Nat.floor_le (by positivity)
      have hp_r : ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ (p n : ℝ) + 1 :=
        (Nat.lt_floor_add_one _).le
      have hpow_cmp : (n : ℝ) ^ (1 / 40 : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) := by
        calc
          (n : ℝ) ^ (1 / 40 : ℝ) ≤ (n : ℝ) ^ (19 / 400 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by norm_num)
          _ = ((n : ℝ) ^ (19 / 20 : ℝ)) ^ (1 / 20 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hdiv (by norm_num)
      push_cast; linarith
    have hrho_le : processRhoMixing X μ (p n + 1) ≤ ε n :=
      (processRhoMixing_anti X μ hu_le_p1).trans (le_add_of_nonneg_right (by positivity))
    have hk_le_ε : (k n : ℝ) ≤ (ε n) ^ (-(1 / 2 : ℝ)) := by
      have h1_le : (1 : ℝ) ≤ (ε n) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hεp.le, one_le_inv₀ (Real.rpow_pos_of_pos hεp _)]
        exact Real.rpow_le_one hεp.le hε1 (by norm_num)
      have hk_le_fl : (k n : ℝ) ≤ max 1 ((Nat.floor ((ε n) ^ (-(1 / 2 : ℝ))) : ℕ) : ℝ) := by
        have : k n ≤ max 1 (Nat.floor ((ε n) ^ (-(1 / 2 : ℝ)))) :=
          max_le_max_left 1 (min_le_right _ _)
        exact_mod_cast this
      exact hk_le_fl.trans (max_le h1_le (Nat.floor_le (by positivity)))
    have hnn_rho := processRhoMixing_nonneg X μ (p n + 1)
    calc
      (k n : ℝ) * processRhoMixing X μ (p n + 1)
          ≤ (ε n) ^ (-(1 / 2 : ℝ)) * ε n := by gcongr
      _ = (ε n) ^ (-(1 / 2 : ℝ)) * (ε n) ^ (1 : ℝ) := by rw [rpow_one]
      _ = (ε n) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hεp]; norm_num
  have hrem_ratio : Tendsto (fun n ↦
      Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
        (Real.sqrt (k n) * partialSumStd X μ (m n))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (8 * C₂ / C₁) * (n : ℝ) ^ (-(9 / 800 : ℝ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9 / 800)).comp
        tendsto_natCast_atTop_atTop).const_mul (8 * C₂ / C₁)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun n ↦ div_nonneg (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) (partialSumStd_nonneg X μ _))) ?_
    filter_upwards [eventually_ge_atTop (2 ^ 45), hdiv_ge, hev_valid] with n hn hdiv hval
    obtain ⟨hk1, hm1, hp1, hkn⟩ := hval
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hq_ge := hdiv
    have hq_pos : 0 < ((n / k n : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hq_ge
    have hrem_le_2p : n - (k n * (m n + p n) - p n) ≤ 2 * p n := by
      set q := n / k n
      have hp_le_div : p n ≤ q := (Nat.mul_le_mul_left (k n) (Nat.le_add_left _ _)).trans
        hkn |> fun h ↦ (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [mul_comm] using h)
      have hm_eq : m n + p n = q := by dsimp only [m, q]; omega
      have hdiv_lt : n - k n * q < k n := by
        have hlt := Nat.lt_mul_div_succ n (by omega : 0 < k n)
        rw [Nat.mul_add, Nat.mul_one] at hlt
        dsimp only [q]; omega
      have hk_le_p : k n ≤ p n := by
        have hlt_nat : k n < p n + 1 := by
          rw [← Nat.cast_lt (α := ℝ)]
          have hk_r := hk_le_rpow n hn1
          have hp_r : ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) ≤ (p n : ℝ) + 1 :=
            (Nat.lt_floor_add_one _).le
          have hpow_cmp : (n : ℝ) ^ (1 / 40 : ℝ) + 1 ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) := by
            have hn_ge2 : (2 : ℝ) ^ (400 : ℕ) ≤ (n : ℝ) ^ (9 : ℕ) := by
              have h45 : (2 : ℝ) ^ (400 : ℕ) ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ (9 : ℕ) := by
                calc
                  (2 : ℝ) ^ (400 : ℕ) ≤ (2 : ℝ) ^ (405 : ℕ) :=
                    pow_le_pow_right₀ (by norm_num) (by norm_num)
                  _ = ((2 : ℝ) ^ (45 : ℕ)) ^ (9 : ℕ) := by rw [← pow_mul]
              have hn45_r : (2 : ℝ) ^ (45 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
              exact h45.trans (pow_le_pow_left₀ (by positivity) hn45_r 9)
            have hstep1 : (n : ℝ) ^ (1 / 40 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (1 / 40 : ℝ) := by
              have : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
                Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num)
              linarith
            have hstep2 : 2 * (n : ℝ) ^ (1 / 40 : ℝ) ≤ (n : ℝ) ^ (19 / 400 : ℝ) := by
              have hpow : (2 * (n : ℝ) ^ (1 / 40 : ℝ)) ^ (400 : ℝ) ≤
                  ((n : ℝ) ^ (19 / 400 : ℝ)) ^ (400 : ℝ) := by
                rw [mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le,
                  ← Real.rpow_mul hn_pos.le]
                norm_num
                have hsplit : (n : ℝ) ^ (19 : ℕ) = (n : ℝ) ^ (10 : ℕ) * (n : ℝ) ^ (9 : ℕ) := by ring
                rw [hsplit, mul_comm ((n : ℝ) ^ (10 : ℕ))]
                gcongr
              exact (Real.rpow_le_rpow_iff (by positivity) (by positivity)
                (by norm_num : (0 : ℝ) < 400)).mp hpow
            have hstep3 : (n : ℝ) ^ (19 / 400 : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) := by
              calc
                (n : ℝ) ^ (19 / 400 : ℝ) = ((n : ℝ) ^ (19 / 20 : ℝ)) ^ (1 / 20 : ℝ) := by
                  rw [← Real.rpow_mul hn_pos.le]; norm_num
                _ ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) :=
                  Real.rpow_le_rpow (by positivity) hq_ge (by norm_num)
            linarith
          push_cast; linarith
        exact Nat.lt_succ_iff.mp hlt_nat
      have hp_le_km : p n ≤ k n * (m n + p n) :=
        le_trans (Nat.le_mul_of_pos_left (p n) hk1)
          (Nat.mul_le_mul_left (k n) (Nat.le_add_left _ _))
      have hmul_le : k n * q ≤ n := Nat.mul_div_le n (k n)
      rw [hm_eq] at hp_le_km ⊢
      set kq := k n * q
      omega
    have hrem_std_le : partialSumStd X μ (n - (k n * (m n + p n) - p n)) ≤
        2 * (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ)) := by
      set r := n - (k n * (m n + p n) - p n)
      rcases Nat.eq_zero_or_pos r with hr0 | hr1
      · rw [hr0, partialSumStd_zero]; positivity
      · have hr_le : (r : ℝ) ≤ 2 * (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) := by
          have hr_nat : (r : ℝ) ≤ 2 * (p n : ℝ) := by exact_mod_cast hrem_le_2p
          have hp_fl : (p n : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) :=
            Nat.floor_le (by positivity)
          linarith
        have h2_rpow : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
          calc
            (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
        calc
          partialSumStd X μ r ≤ C₂ * (r : ℝ) ^ (3 / 4 : ℝ) := (hrpow r hr1).2
          _ ≤ C₂ * (2 * ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (3 / 4 : ℝ) := by gcongr
          _ = C₂ * ((2 : ℝ) ^ (3 / 4 : ℝ) *
                (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (3 / 4 : ℝ)) := by
                rw [mul_rpow (by positivity) (by positivity)]
          _ ≤ C₂ * (2 * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ)) := by
                have hrpow_eq : (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (3 / 4 : ℝ) =
                    ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ) := by
                  rw [← Real.rpow_mul hq_pos.le]; norm_num
                rw [hrpow_eq]; gcongr
          _ = 2 * (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ)) := by ring
    have hsub_std := std_sub_separated_blocks_le hX hstat hX2 hk1 hkn
    have hp_up : partialSumStd X μ (p n) ≤ C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ) := by
      calc
        partialSumStd X μ (p n) ≤ C₂ * (p n : ℝ) ^ (3 / 4 : ℝ) := (hrpow (p n) hp1).2
        _ ≤ C₂ * (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (3 / 4 : ℝ) := by
          gcongr; exact Nat.floor_le (by positivity)
        _ = C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]; norm_num
    have hm_ge_half : ((n / k n : ℕ) : ℝ) / 2 ≤ (m n : ℝ) := by
      have hp_le : (p n : ℝ) ≤ ((n / k n : ℕ) : ℝ) / 2 := by
        have hp1_r : (p n : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ) :=
          Nat.floor_le (by positivity)
        have hq_ge4 : (4 : ℝ) ≤ ((n / k n : ℕ) : ℝ) := by
          have h45_4 : (4 : ℝ) ≤ ((2 : ℝ) ^ (45 : ℕ)) ^ (19 / 20 : ℝ) := by
            rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity)
              (by norm_num : (0 : ℝ) < 20), ← Real.rpow_mul (by positivity)]
            norm_num
          have hn45_r : (2 : ℝ) ^ (45 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
          exact h45_4.trans ((Real.rpow_le_rpow (by positivity) hn45_r (by norm_num)).trans hq_ge)
        have hpow : (((n / k n : ℕ) : ℝ) ^ (1 / 20 : ℝ)) ^ (20 : ℝ) ≤
            (((n / k n : ℕ) : ℝ) / 2) ^ (20 : ℝ) := by
          rw [← Real.rpow_mul hq_pos.le]
          norm_num
          rw [div_pow, le_div_iff₀ (by positivity)]
          have h2_20 : (2 : ℝ) ^ (20 : ℕ) ≤ ((n / k n : ℕ) : ℝ) ^ (19 : ℕ) := by
            have hr : (2 : ℝ) ^ (20 : ℝ) ≤ ((n / k n : ℕ) : ℝ) ^ (19 : ℝ) :=
              (show (2 : ℝ) ^ (20 : ℝ) ≤ (4 : ℝ) ^ (19 : ℝ) by norm_num).trans
                (Real.rpow_le_rpow (by positivity) hq_ge4 (by norm_num))
            simpa only [Real.rpow_ofNat] using hr
          calc
            ((n / k n : ℕ) : ℝ) * (2 : ℝ) ^ (20 : ℕ)
                ≤ ((n / k n : ℕ) : ℝ) * ((n / k n : ℕ) : ℝ) ^ (19 : ℕ) := by gcongr
            _ = ((n / k n : ℕ) : ℝ) ^ (20 : ℕ) := by ring
        exact hp1_r.trans ((Real.rpow_le_rpow_iff (by positivity) (by positivity)
          (by norm_num : (0 : ℝ) < 20)).mp hpow)
      have hp_le_div : p n ≤ n / k n := by
        exact_mod_cast hp_le.trans (div_le_self (Nat.cast_nonneg _) (by norm_num))
      have hm_sub : ((n / k n : ℕ) : ℝ) - (p n : ℝ) = (m n : ℝ) := by
        dsimp only [m]; rw [Nat.cast_sub hp_le_div]
      linarith
    have hm_lo : (C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ) ≤ partialSumStd X μ (m n) := by
      have hhalf_ge : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0 : ℝ) < 16),
          ← Real.rpow_mul (by positivity)]
        norm_num
      calc
        (C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)
            = C₁ * ((1 / 2 : ℝ) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)) := by ring
        _ ≤ C₁ * ((1 / 2 : ℝ) ^ (1 / 16 : ℝ) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)) := by gcongr
        _ = C₁ * (((n / k n : ℕ) : ℝ) / 2) ^ (1 / 16 : ℝ) := by
              rw [← Real.mul_rpow (by positivity) hq_pos.le, one_div_mul_eq_div]
        _ ≤ C₁ * (m n : ℝ) ^ (1 / 16 : ℝ) := by gcongr
        _ ≤ partialSumStd X μ (m n) := (hrpow (m n) hm1).1
    have hnum_le : Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] ≤
        4 * (k n : ℝ) * (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ)) := by
      have hk_cast : (((k n - 1 : ℕ) : ℝ)) + 2 ≤ 4 * (k n : ℝ) := by
        rw [Nat.cast_sub hk1]; push_cast
        linarith [show (1 : ℝ) ≤ (k n : ℝ) by exact_mod_cast hk1]
      have := partialSumStd_nonneg X μ (p n)
      nlinarith
    have hden_pos : 0 < Real.sqrt (k n) * ((C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)) := by
      positivity
    have hden_le : Real.sqrt (k n) * ((C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)) ≤
        Real.sqrt (k n) * partialSumStd X μ (m n) := by gcongr
    have hsqrt_k : Real.sqrt (k n) ≤ (n : ℝ) ^ (1 / 80 : ℝ) := by
      calc
        Real.sqrt (k n) ≤ Real.sqrt ((n : ℝ) ^ (1 / 40 : ℝ)) :=
          Real.sqrt_le_sqrt (hk_le_rpow n hn1)
        _ = ((n : ℝ) ^ (1 / 40 : ℝ)) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
        _ = (n : ℝ) ^ (1 / 80 : ℝ) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hq_rpow : ((n / k n : ℕ) : ℝ) ^ (-(1 / 40 : ℝ)) ≤ (n : ℝ) ^ (-(19 / 800 : ℝ)) := by
      calc
        ((n / k n : ℕ) : ℝ) ^ (-(1 / 40 : ℝ))
            ≤ ((n : ℝ) ^ (19 / 20 : ℝ)) ^ (-(1 / 40 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hq_ge (by norm_num)
        _ = (n : ℝ) ^ (-(19 / 800 : ℝ)) := by rw [← Real.rpow_mul hn_pos.le]; norm_num
    calc
      Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
          (Real.sqrt (k n) * partialSumStd X μ (m n))
          ≤ (4 * (k n : ℝ) * (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ))) /
              (Real.sqrt (k n) * ((C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ))) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_le
      _ = (8 * C₂ / C₁) * (Real.sqrt (k n) * ((n / k n : ℕ) : ℝ) ^ (-(1 / 40 : ℝ))) := by
            have hksq : Real.sqrt (k n) * Real.sqrt (k n) = (k n : ℝ) :=
              Real.mul_self_sqrt (Nat.cast_nonneg _)
            have hqsub : ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ) / ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ) =
                ((n / k n : ℕ) : ℝ) ^ (-(1 / 40 : ℝ)) := by
              rw [← Real.rpow_sub hq_pos]; congr 2; norm_num
            calc
              (4 * (k n : ℝ) * (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ))) /
                  (Real.sqrt (k n) * ((C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)))
                  = (4 * (Real.sqrt (k n) * Real.sqrt (k n)) *
                      (C₂ * ((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ))) /
                      (Real.sqrt (k n) * ((C₁ / 2) * ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ))) := by
                    rw [hksq]
              _ = (8 * C₂ / C₁) * Real.sqrt (k n) *
                      (((n / k n : ℕ) : ℝ) ^ (3 / 80 : ℝ) /
                        ((n / k n : ℕ) : ℝ) ^ (1 / 16 : ℝ)) := by
                    field_simp [hC₁.ne', (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)).ne',
                      (Real.rpow_pos_of_pos hq_pos (1 / 16 : ℝ)).ne']
                    ring
              _ = (8 * C₂ / C₁) * (Real.sqrt (k n) * ((n / k n : ℕ) : ℝ) ^ (-(1 / 40 : ℝ))) := by
                    rw [hqsub]; ring
      _ ≤ (8 * C₂ / C₁) * ((n : ℝ) ^ (1 / 80 : ℝ) * (n : ℝ) ^ (-(19 / 800 : ℝ))) := by gcongr
      _ = (8 * C₂ / C₁) * (n : ℝ) ^ (-(9 / 800 : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; congr 2; norm_num
  have hB_var_ratio : Tendsto (fun n ↦
      Var[fun ω ↦ ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
        ((k n : ℝ) * partialSumStd X μ (m n) ^ 2)) atTop (𝓝 1) := by
    let err : ℕ → ℝ := fun n ↦
      (Var[fun ω ↦ ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] -
        (k n : ℝ) * partialSumStd X μ (m n) ^ 2) /
        ((k n : ℝ) * partialSumStd X μ (m n) ^ 2)
    have herr0 : Tendsto err atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hkrho
        (.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hev_valid] with n hval
      obtain ⟨hk1, hm1, _, _⟩ := hval
      have hm_pos : 0 < partialSumStd X μ (m n) ^ 2 := by
        rw [sq_partialSumStd]; exact ibragimov_variance_pos hX hstat hX2 hvar_inf hm1
      have hden_pos : 0 < (k n : ℝ) * partialSumStd X μ (m n) ^ 2 := by positivity
      have hsep := variance_separated_blocks_sub_le hX hstat hX2 (k n) (m n) (p n)
      have hk_sub : (k n : ℝ) - 1 ≤ (k n : ℝ) := by linarith
      have hk_sub_nn : 0 ≤ (k n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hk1
        linarith
      dsimp only [err]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
      calc
        |Var[fun ω ↦ ∑ j ∈ Finset.range (k n),
            shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] -
          (k n : ℝ) * partialSumStd X μ (m n) ^ 2|
            ≤ (k n : ℝ) * ((k n : ℝ) - 1) * processRhoMixing X μ (p n + 1) *
                partialSumStd X μ (m n) ^ 2 := hsep
        _ ≤ (k n : ℝ) * (k n : ℝ) * processRhoMixing X μ (p n + 1) *
              partialSumStd X μ (m n) ^ 2 := by
            have := processRhoMixing_nonneg X μ (p n + 1)
            gcongr
        _ = (k n : ℝ) * processRhoMixing X μ (p n + 1) *
              ((k n : ℝ) * partialSumStd X μ (m n) ^ 2) := by ring
    refine ((herr0.const_add 1).congr' ?_).trans_eq (by simp)
    filter_upwards [hev_valid] with n hval
    obtain ⟨hk1, hm1, _, _⟩ := hval
    have hm_ne : partialSumStd X μ (m n) ^ 2 ≠ 0 := by
      rw [sq_partialSumStd]; exact (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1).ne'
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hstd_ne : partialSumStd X μ (m n) ≠ 0 :=
      (Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1)).ne'
    dsimp only [err]
    set v : ℝ := Var[fun ω ↦ ∑ j ∈ Finset.range (k n),
      shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ]
    field_simp [hk_ne, hm_ne]
    ring
  have hstd_ratio : Tendsto (fun n ↦
      partialSumStd X μ n / (Real.sqrt (k n) * partialSumStd X μ (m n))) atTop (𝓝 1) := by
    have hB_std : Tendsto (fun n ↦
        Real.sqrt Var[fun ω ↦ ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
          (Real.sqrt (k n) * partialSumStd X μ (m n))) atTop (𝓝 1) := by
      have h1 := (Real.continuous_sqrt.tendsto 1).comp hB_var_ratio
      refine (h1.congr' ?_).trans_eq (by simp [Real.sqrt_one])
      filter_upwards [hev_valid] with n _
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_div (variance_nonneg _ μ), Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (partialSumStd_nonneg X μ _)]
    have h1 := hB_std.add hrem_ratio
    have h2 := hB_std.sub hrem_ratio
    rw [add_zero] at h1; rw [sub_zero] at h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h1 ?_ ?_
    · filter_upwards [hev_valid] with n hval
      obtain ⟨hk1, hm1, _, _⟩ := hval
      have hden_pos : 0 < Real.sqrt (k n) * partialSumStd X μ (m n) :=
        mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1))
          (Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1))
      rw [← sub_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      let B : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω
      have hB_mem : MemLp B 2 μ :=
        memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ (m n)
      have hS_mem : MemLp (partialSum X n) 2 μ := memLp_shiftedPartialSum hX hstat hX2 0 n
      have hsub := std_add_le_clt hS_mem (hB_mem.sub hS_mem)
      have heq : (fun ω ↦ partialSum X n ω + (B - partialSum X n) ω) = B := by ext ω; simp
      have hneg : Var[B - partialSum X n; μ] =
          Var[fun ω ↦ partialSum X n ω - B ω; μ] := by
        have hfn : B - partialSum X n = -(fun ω ↦ partialSum X n ω - B ω) := by
          ext ω; simp
        rw [hfn, variance_neg]
      rw [heq, hneg] at hsub
      change Real.sqrt Var[B; μ] ≤ partialSumStd X μ n +
        Real.sqrt Var[fun ω ↦ partialSum X n ω - B ω; μ] at hsub
      linarith
    · filter_upwards [hev_valid] with n hval
      obtain ⟨hk1, hm1, _, _⟩ := hval
      have hden_pos : 0 < Real.sqrt (k n) * partialSumStd X μ (m n) :=
        mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1))
          (Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1))
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hden_pos.le
      let B : Ω → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω
      have hB_mem : MemLp B 2 μ :=
        memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ (m n)
      have hS_mem : MemLp (partialSum X n) 2 μ := memLp_shiftedPartialSum hX hstat hX2 0 n
      have hsub := std_add_le_clt hB_mem (hS_mem.sub hB_mem)
      have heq : (fun ω ↦ B ω + (partialSum X n - B) ω) = partialSum X n := by ext ω; simp
      rw [heq] at hsub
      change partialSumStd X μ n ≤ Real.sqrt Var[B; μ] +
        Real.sqrt Var[fun ω ↦ partialSum X n ω - B ω; μ] at hsub
      linarith
  have hvar_k_m : Tendsto (fun n ↦
      (k n : ℝ) * (partialSumStd X μ (m n) / partialSumStd X μ n) ^ 2) atTop (𝓝 1) := by
    have hinv : Tendsto (fun n ↦
        (Real.sqrt (k n) * partialSumStd X μ (m n)) / partialSumStd X μ n) atTop (𝓝 1) := by
      simpa using hstd_ratio.inv₀ one_ne_zero
    refine ((hinv.mul hinv).congr' ?_).trans_eq (by simp)
    filter_upwards [hev_valid] with n _
    rw [← sq, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  have hrem_norm : Tendsto (fun n ↦ Var[fun ω ↦ partialSum X n ω / partialSumStd X μ n -
      (∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
        partialSumStd X μ n; μ]) atTop (𝓝 0) := by
    have hquot : Tendsto (fun n ↦
        (Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
          (Real.sqrt (k n) * partialSumStd X μ (m n))) /
        (partialSumStd X μ n / (Real.sqrt (k n) * partialSumStd X μ (m n)))) atTop (𝓝 0) := by
      have hdiv := hrem_ratio.div hstd_ratio one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    refine ((hquot.mul hquot).congr' ?_).trans_eq (by simp)
    filter_upwards [hev_valid, eventually_ge_atTop 1] with n hval hn1
    obtain ⟨hk1, hm1, _, _⟩ := hval
    have hn_pos : 0 < partialSumStd X μ n :=
      Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hn1)
    have hm_pos : 0 < partialSumStd X μ (m n) :=
      Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1)
    have hk_pos : 0 < Real.sqrt (k n) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk1)
    have hcancel : (Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
          (Real.sqrt (k n) * partialSumStd X μ (m n))) /
        (partialSumStd X μ n / (Real.sqrt (k n) * partialSumStd X μ (m n))) =
        Real.sqrt Var[fun ω ↦ partialSum X n ω - ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω; μ] /
          partialSumStd X μ n := by
      field_simp [hn_pos.ne', hm_pos.ne', hk_pos.ne']
    rw [hcancel, ← sq, div_pow, Real.sq_sqrt (variance_nonneg _ μ)]
    have hsmul : (fun ω ↦ partialSum X n ω / partialSumStd X μ n -
        (∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
          partialSumStd X μ n) =
        (partialSumStd X μ n)⁻¹ • (fun ω ↦ partialSum X n ω -
          ∑ j ∈ Finset.range (k n),
            shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) := by
      ext ω; simp [div_eq_inv_mul]; ring
    rw [hsmul, variance_smul]
    simp only [inv_pow, div_eq_inv_mul]
  exact ⟨k, m, p, hk_atTop, hm_atTop, hp_atTop, hev_valid, hkrho, hvar_k_m, hrem_norm⟩

/-- Peligrad's uniform-integrability central limit theorem under $\rho$-mixing: if
$X = (X_t)_{t \in \mathbb{Z}}$ is measurable, strictly stationary, centered in $L^2(\mu)$,
$\rho$-mixing ($\rho_X(k) \to 0$), $\mathrm{Var}_\mu(S_n) \to \infty$, and
$\bigl((S_n / \sigma_n)^2\bigr)_{n \ge 1}$ is uniformly integrable in $L^1(\mu)$, then
$S_n / \sigma_n \xrightarrow{d} \mathcal{N}(0, 1)$ as $n \to \infty$. -/
theorem tendstoInDistribution_div_partialSumStd_of_uniformIntegrable_sq
    {X : ℤ → Ω → ℝ} (hX : ∀ t : ℤ, Measurable (X t))
    (hstat : IsStationaryIntLaw (μ.map fun ω t ↦ X t ω)) (hX2 : MemLp (X 0) 2 μ)
    (hmean : ∫ ω, X 0 ω ∂μ = 0) (hmix : IsRhoMixing X μ)
    (hvar_inf : Tendsto (fun n ↦ Var[partialSum X n; μ]) atTop atTop)
    (hui : UniformIntegrable (fun n : ℕ ↦ fun ω ↦
      (partialSum X (n + 1) ω / partialSumStd X μ (n + 1)) ^ 2) 1 μ)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n : ℕ ↦ fun ω ↦ partialSum X n ω / partialSumStd X μ n) atTop Z (fun _ ↦ μ) P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ ((measurable_shiftedPartialSum hX 0 n).div_const _).aemeasurable)
    hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, NNReal.coe_one, one_mul]
  obtain ⟨k, m, p, hk_atTop, hm_atTop, hp_atTop, hev_valid, hkrho, hvar_k_m, hrem_norm⟩ :=
    exists_block_schedule hX hstat hX2 hmix hvar_inf
  have hexp_tendsto : Tendsto (fun n ↦
      Complex.exp (-((t ^ 2 * ((k n : ℝ) *
        (partialSumStd X μ (m n) / partialSumStd X μ n) ^ 2) / 2 : ℝ) : ℂ)))
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    have hcont : Continuous fun x : ℝ ↦ Complex.exp (-((t ^ 2 * x / 2 : ℝ) : ℂ)) := by fun_prop
    have h1 := (hcont.tendsto 1).comp hvar_k_m
    refine h1.trans_eq ?_
    congr 2; push_cast; ring
  suffices hdiff : Tendsto (fun n ↦
      charFun (μ.map fun ω ↦ partialSum X n ω / partialSumStd X μ n) t -
        Complex.exp (-((t ^ 2 * ((k n : ℝ) *
          (partialSumStd X μ (m n) / partialSumStd X μ n) ^ 2) / 2 : ℝ) : ℂ)))
      atTop (𝓝 0) by
    have hsum := hdiff.add hexp_tendsto
    rw [zero_add, neg_div] at hsum
    simpa using hsum
  rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
  intro δ hδ
  let ε : ℝ := δ / (4 * (|t| ^ 3 + 1))
  have hε_pos : 0 < ε := by positivity
  let η : ℝ := δ / (8 * (t ^ 2 + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨C, hC⟩ := hui.spec one_ne_zero ENNReal.one_ne_top (ENNReal.ofReal_pos.mpr hη_pos)
  obtain ⟨N_k, hN_k⟩ := tendsto_atTop_atTop.mp hk_atTop
    (max 1 (Nat.ceil (2 * (C : ℝ) / ε ^ 2) + 1))
  have hrem_int : Tendsto (fun n ↦ |t| * Real.sqrt (∫ ω,
      (partialSum X n ω / partialSumStd X μ n -
        (∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
          partialSumStd X μ n) ^ 2 ∂μ)) atTop (𝓝 0) := by
    have h1 := ((Real.continuous_sqrt.tendsto 0).comp hrem_norm).const_mul |t|
    rw [Real.sqrt_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hev_valid, eventually_ge_atTop 1] with n _ _
    dsimp only [Function.comp_apply]
    let R : Ω → ℝ := fun ω ↦ partialSum X n ω / partialSumStd X μ n -
      (∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
        partialSumStd X μ n
    have hR_mem : MemLp R 2 μ := by
      have h1 : R = (partialSumStd X μ n)⁻¹ • (fun ω ↦ partialSum X n ω -
          ∑ j ∈ Finset.range (k n),
            shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) := by
        ext ω; simp [R, div_eq_inv_mul]; ring
      rw [h1]
      exact ((memLp_shiftedPartialSum hX hstat hX2 0 n).sub
        (memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ (m n))).const_smul _
    have hR_mean : ∫ ω, R ω ∂μ = 0 := by
      have hS_int : Integrable (fun ω ↦ partialSum X n ω / partialSumStd X μ n) μ :=
        ((memLp_shiftedPartialSum hX hstat hX2 0 n).integrable one_le_two).div_const _
      have hB_int : Integrable (fun ω ↦ (∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) /
          partialSumStd X μ n) μ :=
        ((memLp_finsetSum _ fun j _ ↦
          memLp_shiftedPartialSum hX hstat hX2 _ (m n)).integrable one_le_two).div_const _
      dsimp only [R]
      rw [integral_sub hS_int hB_int, integral_div, integral_div]
      change (∫ ω, shiftedPartialSum X 0 n ω ∂μ) / partialSumStd X μ n -
        (∫ ω, ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω ∂μ) /
          partialSumStd X μ n = 0
      rw [integral_shiftedPartialSum_eq_zero hX hstat hX2 hmean 0 n, zero_div, zero_sub,
        neg_eq_zero]
      have hB_zero : ∫ ω, ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω ∂μ = 0 := by
        rw [integral_finsetSum _ fun j _ ↦
          (memLp_shiftedPartialSum hX hstat hX2 _ (m n)).integrable one_le_two]
        exact Finset.sum_eq_zero fun j _ ↦
          integral_shiftedPartialSum_eq_zero hX hstat hX2 hmean _ (m n)
      rw [hB_zero, zero_div]
    rw [variance_eq_sub hR_mem]
    change |t| * Real.sqrt ((∫ ω, R ω ^ 2 ∂μ) - (∫ ω, R ω ∂μ) ^ 2) =
      |t| * Real.sqrt (∫ ω, R ω ^ 2 ∂μ)
    rw [hR_mean]
    simp
  filter_upwards [hev_valid, eventually_ge_atTop 1, eventually_ge_atTop N_k,
    (tendsto_order.mp hrem_int).2 (δ / 8) (by positivity),
    (tendsto_order.mp hkrho).2 (δ / 16) (by positivity),
    (tendsto_order.mp hvar_k_m).2 2 (by norm_num),
    tendsto_atTop.mp hk_atTop (Nat.ceil (6 * t ^ 4 / δ) + 1)] with n hval hn1 hn_Nk
      hrem_small hkrho_small hvar_le2 hk_big
  obtain ⟨hk1, hm1, hp1, _⟩ := hval
  have hn_pos : 0 < partialSumStd X μ n :=
    Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hn1)
  have hm_pos : 0 < partialSumStd X μ (m n) :=
    Real.sqrt_pos.mpr (ibragimov_variance_pos hX hstat hX2 hvar_inf hm1)
  let B : Ω → ℝ := fun ω ↦ (∑ j ∈ Finset.range (k n),
    shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) / partialSumStd X μ n
  let R : Ω → ℝ := fun ω ↦ partialSum X n ω / partialSumStd X μ n - B ω
  have hB_meas : Measurable B :=
    (Finset.measurable_sum _ fun j _ ↦ measurable_shiftedPartialSum hX _ (m n)).div_const _
  have hR_mem : MemLp R 2 μ := by
    have h1 : R = (partialSumStd X μ n)⁻¹ • (fun ω ↦ partialSum X n ω -
        ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) := by
      ext ω
      dsimp only [R]
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
      ring
    rw [h1]
    exact ((memLp_shiftedPartialSum hX hstat hX2 0 n).sub
      (memLp_finsetSum _ fun j _ ↦ memLp_shiftedPartialSum hX hstat hX2 _ (m n))).const_smul _
  have hsplit : (fun ω ↦ partialSum X n ω / partialSumStd X μ n) = fun ω ↦ B ω + R ω := by
    ext ω; dsimp only [B, R]; ring
  have h1_err : ‖charFun (μ.map fun ω ↦ partialSum X n ω / partialSumStd X μ n) t -
      charFun (μ.map B) t‖ ≤ δ / 8 := by
    rw [hsplit]
    exact (norm_charFun_map_add_sub_le hB_meas hR_mem t).trans hrem_small.le
  have hcf_B : charFun (μ.map B) t =
      charFun (μ.map fun ω ↦ ∑ j ∈ Finset.range (k n),
        shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) (t / partialSumStd X μ n) := by
    rw [charFun_map_real_eq hB_meas, charFun_map_real_eq
      (Finset.measurable_sum _ fun j _ ↦ measurable_shiftedPartialSum hX _ (m n))]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [B]
    congr 3; ring
  have hcf_Sm : charFun (μ.map (partialSum X (m n))) (t / partialSumStd X μ n) =
      charFun (μ.map fun ω ↦ partialSum X (m n) ω / partialSumStd X μ n) t := by
    change charFun (μ.map (shiftedPartialSum X 0 (m n))) (t / partialSumStd X μ n) =
      charFun (μ.map fun ω ↦ shiftedPartialSum X 0 (m n) ω / partialSumStd X μ n) t
    rw [charFun_map_real_eq (measurable_shiftedPartialSum hX 0 (m n)),
      charFun_map_real_eq ((measurable_shiftedPartialSum hX 0 (m n)).div_const _)]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    congr 3; ring
  have h2_err : ‖charFun (μ.map B) t -
      (charFun (μ.map fun ω ↦ partialSum X (m n) ω / partialSumStd X μ n) t) ^ (k n)‖ ≤ δ / 4 := by
    rw [hcf_B, ← hcf_Sm]
    have hblk := norm_charFun_separated_blocks_sub_prod_le hX hstat (k n) (m n) (p n)
      (t / partialSumStd X μ n)
    have hk_sub : (((k n - 1 : ℕ) : ℝ)) ≤ (k n : ℝ) := by exact_mod_cast Nat.sub_le (k n) 1
    have hnn_rho := processRhoMixing_nonneg X μ (p n + 1)
    calc
      ‖charFun (μ.map fun ω ↦ ∑ j ∈ Finset.range (k n),
          shiftedPartialSum X ((j * (m n + p n) : ℕ) : ℤ) (m n) ω) (t / partialSumStd X μ n) -
        (charFun (μ.map (partialSum X (m n))) (t / partialSumStd X μ n)) ^ (k n)‖
          ≤ 4 * (((k n - 1 : ℕ) : ℝ)) * processRhoMixing X μ (p n + 1) := hblk
      _ ≤ 4 * ((k n : ℝ) * processRhoMixing X μ (p n + 1)) := by nlinarith
      _ ≤ 4 * (δ / 16) := by gcongr
      _ = δ / 4 := by ring
  let Y_m : Ω → ℝ := fun ω ↦ partialSum X (m n) ω / partialSumStd X μ n
  have hYm_mem : MemLp Y_m 2 μ := by
    have h1 : Y_m = (partialSumStd X μ n)⁻¹ • partialSum X (m n) := by
      ext ω; simp [Y_m, div_eq_inv_mul]
    rw [h1]
    exact (memLp_shiftedPartialSum hX hstat hX2 0 (m n)).const_smul _
  have hYm_mean : ∫ ω, Y_m ω ∂μ = 0 := by
    dsimp only [Y_m]
    rw [integral_div]
    change (∫ ω, shiftedPartialSum X 0 (m n) ω ∂μ) / partialSumStd X μ n = 0
    rw [integral_shiftedPartialSum_eq_zero hX hstat hX2 hmean 0 (m n), zero_div]
  let τ : ℝ := (partialSumStd X μ (m n) / partialSumStd X μ n) ^ 2
  have hYm_sq : ∫ ω, Y_m ω ^ 2 ∂μ = τ := by
    have hsq_Sm : ∫ ω, partialSum X (m n) ω ^ 2 ∂μ = partialSumStd X μ (m n) ^ 2 := by
      rw [sq_partialSumStd]
      change ∫ ω, shiftedPartialSum X 0 (m n) ω ^ 2 ∂μ = Var[shiftedPartialSum X 0 (m n); μ]
      rw [variance_eq_sub (memLp_shiftedPartialSum hX hstat hX2 0 (m n)),
        integral_shiftedPartialSum_eq_zero hX hstat hX2 hmean 0 (m n)]
      simp
    have h1 : (fun ω ↦ Y_m ω ^ 2) =
        fun ω ↦ partialSum X (m n) ω ^ 2 / partialSumStd X μ n ^ 2 := by
      ext ω; dsimp only [Y_m]; rw [div_pow]
    rw [h1, integral_div, hsq_Sm, ← div_pow]
  have hτ_nn : 0 ≤ τ := sq_nonneg _
  have hkτ_le2 : (k n : ℝ) * τ ≤ 2 := hvar_le2.le
  have hsingle := norm_charFun_map_sub_exp_le hYm_mem hYm_mean t hε_pos
  rw [hYm_sq] at hsingle
  have hcast_exp : (-((t : ℂ) ^ 2 * (τ : ℂ) / 2)) = -((t ^ 2 * τ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast_exp] at hsingle
  have hui_tail : ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ ≤ 2 * η / (k n : ℝ) := by
    have hk_ge := hN_k n hn_Nk
    have hk_ge_ceil : (2 * (C : ℝ) / ε ^ 2) ≤ (k n : ℝ) := by
      have h1 : Nat.ceil (2 * (C : ℝ) / ε ^ 2) ≤ k n := by
        have := (le_max_right 1 _).trans hk_ge; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hC_le : (C : ℝ) ≤ ε ^ 2 * (k n : ℝ) / 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hε_pos)] at hk_ge_ceil
      linarith
    have hsub_set : {ω | ε < |Y_m ω|} ⊆
        {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have hYm_rel : Y_m ω ^ 2 = τ * (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 := by
        dsimp only [Y_m, τ]; field_simp [hn_pos.ne', hm_pos.ne']
      have hτ_le : τ ≤ 2 / (k n : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [mul_comm (k n : ℝ) τ]
      have hε2_lt : ε ^ 2 ≤ τ * (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 := by
        rw [← hYm_rel]
        exact sq_le_sq.mpr (by rw [abs_of_pos hε_pos]; exact hω.le)
      have h1 : ε ^ 2 ≤
          (2 / (k n : ℝ)) * (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 :=
        hε2_lt.trans (mul_le_mul_of_nonneg_right hτ_le (sq_nonneg _))
      have h2 : ε ^ 2 * (k n : ℝ) / 2 ≤
          (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 := by
        rw [div_le_iff₀ two_pos]
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
        linarith
      exact hC_le.trans h2
    have hidx : ∃ j : ℕ, j + 1 = m n := ⟨m n - 1, Nat.sub_add_cancel hm1⟩
    obtain ⟨j, hj⟩ := hidx
    have hCj := hC j
    rw [hj] at hCj
    have hYm_meas : Measurable Y_m :=
      (measurable_shiftedPartialSum hX 0 (m n)).div_const _
    have hmeas_Ym : MeasurableSet {ω | ε < |Y_m ω|} :=
      measurableSet_lt measurable_const hYm_meas.norm
    have hmeas_big : MeasurableSet
        {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2} :=
      measurableSet_le measurable_const
        (((measurable_shiftedPartialSum hX 0 (m n)).div_const _).pow_const 2)
    have hint_norm : Integrable (fun ω ↦
        (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2) μ := by
      have hsq : Integrable (fun ω ↦ partialSum X (m n) ω ^ 2) μ :=
        (memLp_two_iff_integrable_sq
          (measurable_shiftedPartialSum hX 0 (m n)).aestronglyMeasurable).mp
          (memLp_shiftedPartialSum hX hstat hX2 0 (m n))
      simpa [div_pow] using hsq.div_const (partialSumStd X μ (m n) ^ 2)
    have hCj_int : ∫ ω in {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2},
        (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 ∂μ ≤ η := by
      have hset_eq : {x : Ω | C ≤
          ‖(partialSum X (m n) x / partialSumStd X μ (m n)) ^ 2‖₊} =
          {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2} := by
        ext ω; simp [← NNReal.coe_le_coe, div_pow, sq_abs]
      rw [hset_eq] at hCj
      rw [eLpNorm_one_eq_lintegral_eNorm (hint_norm.indicator hmeas_big).aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (hint_norm.indicator hmeas_big)] at hCj
      have hle_real := (ENNReal.ofReal_le_ofReal_iff hη_pos.le).mp hCj
      have hnorm_ind : (fun x ↦
          ‖{ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2}.indicator
            (fun ω ↦ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2) x‖) =
          {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2}.indicator
            (fun ω ↦ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2) := by
        ext ω
        by_cases hω : ω ∈ {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2}
        · simp only [hω, Set.indicator_of_mem, Real.norm_of_nonneg (sq_nonneg _)]
        · simp only [hω, not_false_eq_true, Set.indicator_of_notMem, norm_zero]
      rw [hnorm_ind, integral_indicator hmeas_big] at hle_real
      exact hle_real
    calc
      ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ
          = τ * ∫ ω in {ω | ε < |Y_m ω|},
              (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 ∂μ := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun hmeas_Ym fun ω _ ↦ ?_
            dsimp only [Y_m, τ]; field_simp [hn_pos.ne', hm_pos.ne']
      _ ≤ (2 / (k n : ℝ)) * ∫ ω in {ω | ε < |Y_m ω|},
            (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 ∂μ := by
          refine mul_le_mul_of_nonneg_right ?_ (setIntegral_nonneg hmeas_Ym fun _ _ ↦ sq_nonneg _)
          rw [le_div_iff₀ (by positivity)]; linarith [mul_comm (k n : ℝ) τ]
      _ ≤ (2 / (k n : ℝ)) *
            ∫ ω in {ω | (C : ℝ) ≤ (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2},
              (partialSum X (m n) ω / partialSumStd X μ (m n)) ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_norm.integrableOn (.of_forall fun _ ↦ sq_nonneg _)
              hsub_set.eventuallySubset)
            (by positivity)
      _ ≤ (2 / (k n : ℝ)) * η := mul_le_mul_of_nonneg_left hCj_int (by positivity)
      _ = 2 * η / (k n : ℝ) := by ring
  have hk_single : (k n : ℝ) *
      ‖charFun (μ.map Y_m) t - Complex.exp (-((t ^ 2 * τ / 2 : ℝ) : ℂ))‖ ≤ δ / 2 := by
    have hk_pos : (0 : ℝ) < k n := Nat.cast_pos.mpr hk1
    have hterm1 : (k n : ℝ) * (|t| ^ 3 * ε * τ / 6) ≤ δ / 6 := by
      have : (k n : ℝ) * (|t| ^ 3 * ε * τ / 6) = (|t| ^ 3 * ε / 6) * ((k n : ℝ) * τ) := by ring
      rw [this]
      calc
        (|t| ^ 3 * ε / 6) * ((k n : ℝ) * τ)
            ≤ (|t| ^ 3 * ε / 6) * 2 := by gcongr
        _ = (|t| ^ 3 * δ) / (12 * (|t| ^ 3 + 1)) := by dsimp only [ε]; field_simp; ring
        _ ≤ δ / 6 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hpos_δ : 0 ≤ δ := hδ.le
            have hpos_t : 0 ≤ |t| ^ 3 := by positivity
            nlinarith
    have hterm2 : (k n : ℝ) * (t ^ 2 * ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ) ≤ δ / 4 := by
      calc
        (k n : ℝ) * (t ^ 2 * ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ)
            ≤ (k n : ℝ) * (t ^ 2 * (2 * η / (k n : ℝ))) := by gcongr
        _ = 2 * t ^ 2 * η := by field_simp [hk_pos.ne']
        _ = (2 * t ^ 2 * δ) / (8 * (t ^ 2 + 1)) := by dsimp only [η]; ring
        _ ≤ δ / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : t ^ 2 * δ ≤ (t ^ 2 + 1) * δ := by nlinarith
            linarith
    have hterm3 : (k n : ℝ) * (t ^ 4 * τ ^ 2 / 8) ≤ δ / 12 := by
      have h1 : (k n : ℝ) * (t ^ 4 * τ ^ 2 / 8) =
          (t ^ 4 / (8 * (k n : ℝ))) * ((k n : ℝ) * τ) ^ 2 := by
        field_simp [hk_pos.ne']
      have hk_ceil : 6 * t ^ 4 / δ ≤ (k n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_trans (Nat.le_add_right _ 1) hk_big))
      rw [h1]
      calc
        (t ^ 4 / (8 * (k n : ℝ))) * ((k n : ℝ) * τ) ^ 2
            ≤ (t ^ 4 / (8 * (k n : ℝ))) * 2 ^ 2 := by gcongr
        _ = t ^ 4 / (2 * (k n : ℝ)) := by ring
        _ ≤ δ / 12 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            rw [div_le_iff₀ hδ] at hk_ceil
            calc
              t ^ 4 * 12 = 2 * (6 * t ^ 4) := by ring
              _ ≤ 2 * ((k n : ℝ) * δ) := by gcongr
              _ = δ * (2 * (k n : ℝ)) := by ring
    calc
      (k n : ℝ) * ‖charFun (μ.map Y_m) t - Complex.exp (-((t ^ 2 * τ / 2 : ℝ) : ℂ))‖
          ≤ (k n : ℝ) * (|t| ^ 3 * ε * τ / 6 +
              t ^ 2 * ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ + t ^ 4 * τ ^ 2 / 8) := by
            gcongr
      _ = (k n : ℝ) * (|t| ^ 3 * ε * τ / 6) +
            (k n : ℝ) * (t ^ 2 * ∫ ω in {ω | ε < |Y_m ω|}, Y_m ω ^ 2 ∂μ) +
            (k n : ℝ) * (t ^ 4 * τ ^ 2 / 8) := by ring
      _ ≤ δ / 6 + δ / 4 + δ / 12 := by linarith
      _ = δ / 2 := by ring
  have h3_err : ‖(charFun (μ.map Y_m) t) ^ (k n) -
      Complex.exp (-((t ^ 2 * ((k n : ℝ) * τ) / 2 : ℝ) : ℂ))‖ ≤ δ / 2 := by
    have hexp_pow : Complex.exp (-((t ^ 2 * ((k n : ℝ) * τ) / 2 : ℝ) : ℂ)) =
        (Complex.exp (-((t ^ 2 * τ / 2 : ℝ) : ℂ))) ^ (k n) := by
      rw [← Complex.exp_natCast_mul]
      congr 1; push_cast; ring
    have hexp_norm : ‖Complex.exp (-((t ^ 2 * τ / 2 : ℝ) : ℂ))‖ ≤ 1 := by
      have hcast : Complex.exp (-((t ^ 2 * τ / 2 : ℝ) : ℂ)) =
          ((Real.exp (-(t ^ 2 * τ / 2)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      nlinarith [sq_nonneg t]
    rw [hexp_pow]
    exact (norm_pow_sub_pow_le (norm_charFun_le_one t) hexp_norm (k n)).trans hk_single
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (charFun (μ.map fun ω ↦ partialSum X n ω / partialSumStd X μ n) t)
    (charFun (μ.map B) t)
    (Complex.exp (-((t ^ 2 * ((k n : ℝ) * τ) / 2 : ℝ) : ℂ)))
  have htri2 := norm_sub_le_norm_sub_add_norm_sub
    (charFun (μ.map B) t)
    ((charFun (μ.map Y_m) t) ^ (k n))
    (Complex.exp (-((t ^ 2 * ((k n : ℝ) * τ) / 2 : ℝ) : ℂ)))
  dsimp only [Y_m, τ] at htri htri2 h1_err h2_err h3_err
  linarith

end BlockCharFun

end ProbabilityTheory
