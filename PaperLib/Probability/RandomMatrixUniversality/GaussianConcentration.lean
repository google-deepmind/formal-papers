module

public import PaperLib.Probability.RandomMatrixUniversality.GaussianSemicircleMean
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exterior Concentration for Generalized Gaussian Wigner Ensembles

This file establishes quantitative exterior resolvent concentration for complex Hermitian Gaussian
matrices `gaussianProfileMatrix (a N) g` with symmetric variance profile `a N : Fin N → Fin N → ℝ`
satisfying `0 ≤ a N u v ≤ c₂ / N` and `|∑ j, a N i j - ρ| ≤ c₃ / N`.

Building on the `C¹` trace-moment cutoff (`GaussianCutoff`), cutoff Poincaré variance bounds,
sign-flip vanishing, and individual-row Stein identity (`GaussianCutoffBounds`), and the `O(N⁻¹)`
exterior semicircle mean approximation (`GaussianSemicircleMean`), we combine Cauchy's integral
formula for derivatives, Fubini's theorem, and Markov's inequality into a master uniform exterior
derivative concentration lemma (`measure_exists_mem_compact_norm_iteratedDeriv_gt_le`) and deduce:

* `tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTrace_sub_semicircle_gt` and
  `tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTransform_sub_semicircle_gt`:
  uniform `N^{-(1 - α)}` convergence in probability of `iteratedDeriv m` of the empirical
  Stieltjes transform to `iteratedDeriv m (resolventTransform (semicircleReal 0 ρ))` on every
  compact `K ⊆ ℂ \ [-2√ρ, 2√ρ]`;
* `tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolvent_apply_sub_gt`:
  uniform `N^{-(1/2 - α)}` entrywise concentration of `iteratedDeriv m` of `(A_N - z • 1)⁻¹ u v`
  around `δ_{uv} m_{sc,ρ}(z)` on every compact `K ⊆ ℂ \ [-2√ρ, 2√ρ]`;
* `tendsto_measure_exists_mem_compact_norm_iteratedDeriv_trace_resolvent_sq_mul_gt`:
  uniform `N^{-(1 - α)}` concentration of `iteratedDeriv m` of `N⁻¹ Tr((A_N - z • 1)⁻² B_N)`
  around `0` for bounded zero-diagonal deterministic matrices `B_N`;
* `tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTrace_add_sub_mean_gt`:
  uniform `N^{-(1 - α)}` concentration of `iteratedDeriv m` of the perturbed trace resolvent
  `N⁻¹ Tr((A_N + B_N - z • 1)⁻¹)` around its cutoff expectation for bounded Hermitian `B_N`.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator Topology NNReal ComplexConjugate
open Filter MeasureTheory Metric Set TauCeti.Probability

namespace ProbabilityTheory

section ComplexResolventHelpers

/-- Complex derivative of `w ↦ (H - w • 1)⁻¹` wherever `H - z • 1` is invertible. -/
theorem hasDerivAt_resolvent_matrix {N : ℕ} (H : Matrix (Fin N) (Fin N) ℂ) {z : ℂ}
    (hu : IsUnit (H - z • 1)) :
    HasDerivAt (fun w : ℂ ↦ (H - w • 1)⁻¹) ((H - z • 1)⁻¹ * (H - z • 1)⁻¹) z := by
  obtain ⟨u, hux⟩ := hu
  have h1 : HasDerivAt (fun w : ℂ ↦ H - w • (1 : Matrix (Fin N) (Fin N) ℂ))
      (-(1 : Matrix (Fin N) (Fin N) ℂ)) z := by
    have hsub := (hasDerivAt_const z H).sub
      ((hasDerivAt_id' z).smul_const (1 : Matrix (Fin N) (Fin N) ℂ))
    convert hsub using 1
    simp only [zero_sub, one_smul]
  have hinv := (hasFDerivAt_ringInverse (𝕜 := ℂ) u).comp_hasDerivAt_of_eq z h1 hux
  have huinv : (u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) = (H - z • 1)⁻¹ := by
    rw [Matrix.nonsing_inv_eq_ringInverse, ← hux, Ring.inverse_unit]
  have hval : -((u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) * (-(1 : Matrix (Fin N) (Fin N) ℂ)) *
      (u⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = (H - z • 1)⁻¹ * (H - z • 1)⁻¹ := by
    rw [huinv]; simp
  simpa only [Function.comp_def, neg_apply,
    ContinuousLinearMap.mulLeftRight_apply, Matrix.nonsing_inv_eq_ringInverse, hval] using hinv

/-- Elementary `L¹ ≤ √L²` bound on a probability space via `0 ≤ ∫ (‖X‖ - √V)^2`. -/
theorem integral_norm_le_sqrt_of_integral_norm_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℂ} {V : ℝ}
    (hX : Integrable (fun g ↦ ‖X g‖) μ) (hX2 : Integrable (fun g ↦ ‖X g‖ ^ 2) μ)
    (hV0 : 0 ≤ V) (hV : ∫ g, ‖X g‖ ^ 2 ∂μ ≤ V) :
    ∫ g, ‖X g‖ ∂μ ≤ Real.sqrt V := by
  set c : ℝ := Real.sqrt V
  have hc0 : 0 ≤ c := Real.sqrt_nonneg V
  have hrew : (fun g ↦ (‖X g‖ - c) ^ 2) = fun g ↦ (‖X g‖ ^ 2 - (2 * c) * ‖X g‖) + c ^ 2 := by
    ext g; ring
  have hnn : 0 ≤ ∫ g, (‖X g‖ - c) ^ 2 ∂μ := integral_nonneg fun g ↦ sq_nonneg _
  have hsub_int : Integrable (fun g ↦ ‖X g‖ ^ 2 - (2 * c) * ‖X g‖) μ :=
    hX2.sub (hX.const_mul (2 * c))
  have hexp : ∫ g, (‖X g‖ - c) ^ 2 ∂μ =
      (∫ g, ‖X g‖ ^ 2 ∂μ) - (2 * c) * (∫ g, ‖X g‖ ∂μ) + c ^ 2 := by
    rw [hrew, integral_add hsub_int (integrable_const (c ^ 2)),
      integral_sub hX2 (hX.const_mul (2 * c)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
  have hcsq : c ^ 2 = V := Real.sq_sqrt hV0
  by_cases hVzero : V = 0
  · subst hVzero
    have hX2_eq : ∫ g, ‖X g‖ ^ 2 ∂μ = 0 :=
      le_antisymm hV (integral_nonneg fun g ↦ sq_nonneg _)
    have hae : (fun g ↦ ‖X g‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hX2).mp hX2_eq
    have hae1 : (fun g ↦ ‖X g‖) =ᵐ[μ] (fun _ ↦ (0 : ℝ)) :=
      hae.mono fun g hg ↦ sq_eq_zero_iff.mp hg
    rw [integral_congr_ae hae1, integral_zero]
    exact hc0
  · have hc_pos : 0 < c := Real.sqrt_pos.mpr (lt_of_le_of_ne hV0 (Ne.symm hVzero))
    nlinarith

/-- `L¹` error bound for a bounded continuous complex random variable from its variance and bias. -/
private lemma integral_norm_sub_le_sqrt_var_add_bias {Ω : Type*} [TopologicalSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℂ} {c : ℂ} {M V b : ℝ} (hX_cont : Continuous X) (hX_bd : ∀ g, ‖X g‖ ≤ M)
    (hV0 : 0 ≤ V) (hvar : ∫ g, ‖X g - ∫ h, X h ∂μ‖ ^ 2 ∂μ ≤ V)
    (hbias : ‖(∫ h, X h ∂μ) - c‖ ≤ b) :
    ∫ g, ‖X g - c‖ ∂μ ≤ Real.sqrt V + b := by
  have hX_int : Integrable X μ :=
    Integrable.of_bound hX_cont.aestronglyMeasurable M (Eventually.of_forall hX_bd)
  have hXc_bd : ∀ g, ‖X g - ∫ h, X h ∂μ‖ ≤ 2 * M := fun g ↦ by
    have hmi : ‖∫ h, X h ∂μ‖ ≤ M :=
      (norm_integral_le_integral_norm X).trans
        ((integral_mono hX_int.norm (integrable_const _) hX_bd).trans_eq
          (by rw [integral_const, probReal_univ, one_smul]))
    exact (norm_sub_le _ _).trans (by linarith [hX_bd g])
  have hXc_int : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖) μ :=
    Integrable.of_bound (hX_cont.sub continuous_const).norm.aestronglyMeasurable (2 * M)
      (Eventually.of_forall fun g ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hXc_bd g)
  have hXc2_int : Integrable (fun g ↦ ‖X g - ∫ h, X h ∂μ‖ ^ 2) μ :=
    Integrable.of_bound
      ((hX_cont.sub continuous_const).norm.pow 2).aestronglyMeasurable ((2 * M) ^ 2)
      (Eventually.of_forall fun g ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hXc_bd g) 2)
  have hL1 := integral_norm_le_sqrt_of_integral_norm_sq_le hXc_int hXc2_int hV0 hvar
  calc ∫ g, ‖X g - c‖ ∂μ
      ≤ ∫ g, (‖X g - ∫ h, X h ∂μ‖ + ‖(∫ h, X h ∂μ) - c‖) ∂μ :=
        integral_mono (hX_int.sub (integrable_const c)).norm (hXc_int.add (integrable_const _))
          fun g ↦ by
            simpa only [sub_add_sub_cancel] using
              norm_add_le (X g - ∫ h, X h ∂μ) ((∫ h, X h ∂μ) - c)
    _ = (∫ g, ‖X g - ∫ h, X h ∂μ‖ ∂μ) + ‖(∫ h, X h ∂μ) - c‖ := by
        rw [integral_add hXc_int (integrable_const _), integral_const, probReal_univ, one_smul]
    _ ≤ Real.sqrt V + b := add_le_add hL1 hbias

/-- Cutoff degree `kN` helpers: linear upper bound and exponential cutoff inequality for `N ≥ 1`. -/
private lemma kN_properties {R₀ R₂ : ℝ} (hR₀ : 0 < R₀) (hR₂ : R₀ < R₂) {N : ℕ} (hN : 1 ≤ N) :
    let k : ℕ := Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
    (k : ℝ) ≤ (1 / Real.log (R₂ / R₀) + 2) * (N : ℝ) ∧
    (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2 := by
  intro k
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (R₂ / R₀) := Real.log_pos ((one_lt_div hR₀).mpr hR₂)
  have hcast : (k : ℝ) =
      (Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) : ℝ) + 1 := by
    dsimp only [k]; push_cast; rfl
  constructor
  · have hlog_nn : 0 ≤ Real.log (2 * (N : ℝ)) := Real.log_nonneg (by linarith)
    have hlog_le : Real.log (2 * (N : ℝ)) ≤ 2 * (N : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hceil_le : (Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) : ℝ) ≤
        Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlog_nn (by positivity))).le
    have hdiv_le : Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) ≤
        (1 / Real.log (R₂ / R₀)) * (N : ℝ) := by
      calc _ ≤ (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) := by gcongr
        _ = (1 / Real.log (R₂ / R₀)) * (N : ℝ) := by field_simp [hlog_pos.ne']
    rw [hcast]; nlinarith
  · have hlog_ge : Real.log (2 * (N : ℝ)) ≤ (2 * (k : ℝ)) * Real.log (R₂ / R₀) := by
      have h1 : Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)) ≤ (k : ℝ) := by
        have := Nat.le_ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀)))
        linarith
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 2 * Real.log (R₂ / R₀) by positivity)
      rw [div_mul_cancel₀ _ (mul_pos two_pos hlog_pos).ne'] at this; linarith
    have hexp := Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity), show (2 * (k : ℝ)) * Real.log (R₂ / R₀) =
        ((2 * k : ℕ) : ℝ) * Real.log (R₂ / R₀) by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log (div_pos (hR₀.trans hR₂) hR₀), div_pow] at hexp
    have hmul := mul_le_mul_of_nonneg_right hexp (pow_nonneg hR₀.le (2 * k))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hR₀.ne')] at hmul; linarith

/-- Combines a `1/N²` Poincaré variance term with a `k² * p_tail` cutoff term (where `k ≤ C_k N`
and `p_tail ≤ N⁻⁴`) into a single `C / N²` bound. -/
private lemma add_k_sq_tail_le_div_sq {A B C_k k p N : ℝ} (hB : 0 ≤ B)
    (hk0 : 0 ≤ k) (hp0 : 0 ≤ p) (hN : 0 < N)
    (hk : k ≤ C_k * N) (hp : p ≤ N⁻¹ ^ 4) :
    A / N ^ 2 + B * k ^ 2 * p ≤ (A + B * C_k ^ 2) / N ^ 2 := by
  have hk2_p : k ^ 2 * p ≤ C_k ^ 2 / N ^ 2 := by
    calc k ^ 2 * p ≤ (C_k * N) ^ 2 * N⁻¹ ^ 4 :=
          mul_le_mul (pow_le_pow_left₀ hk0 hk 2) hp hp0 (by positivity)
      _ = C_k ^ 2 / N ^ 2 := by field_simp [hN.ne']
  have h1 : B * k ^ 2 * p = B * (k ^ 2 * p) := by ring
  rw [h1, add_div]
  have h2 : B * (k ^ 2 * p) ≤ B * (C_k ^ 2 / N ^ 2) := mul_le_mul_of_nonneg_left hk2_p hB
  have h3 : B * (C_k ^ 2 / N ^ 2) = B * C_k ^ 2 / N ^ 2 := by ring
  linarith only [h2, h3]

/-- Joint continuity of `(g, w) ↦ χ(g) • (A(g) + B - w • 1)⁻¹` on `univ ×ˢ S` whenever `S` stays
at distance `≥ r` from `[-(R₃ + M_B), R₃ + M_B]`. -/
private lemma continuousOn_specCutoff_mul_resolvent_add {N : ℕ}
    (a : Fin N → Fin N → ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) {M_B : ℝ}
    (hB_norm : ‖B‖ ≤ M_B) {k : ℕ} (hk : 0 < k) {R₂ R₃ r : ℝ}
    (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r) {S : Set ℂ}
    (hS : ∀ w ∈ S, ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B), r ≤ ‖(x : ℂ) - w‖) :
    ContinuousOn (fun p : (Fin N × Fin N → ℝ) × ℂ ↦
      (specCutoff a k (R₂ ^ (2 * k)) p.1 : ℂ) •
        (gaussianProfileMatrix a p.1 + B - p.2 • 1)⁻¹) (Set.univ ×ˢ S) := by
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
    (contDiff_re_trace_pow a (2 * k)).continuous
  intro p hp
  by_cases hgt : L < ((gaussianProfileMatrix a p.1 ^ (2 * k)).trace).re
  · have hopen : IsOpen ({g | L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re} ×ˢ
        (Set.univ : Set ℂ)) := (isOpen_lt continuous_const hT_cont).prod isOpen_univ
    refine (continuousAt_const (y := (0 : Matrix (Fin N) (Fin N) ℂ)))
      |>.continuousWithinAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem
        (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hgt, trivial⟩)) fun q hq ↦ ?_) ?_
    · have hz0 : χ q.1 = 0 := specCutoff_eq_zero_of_le a k hL hq.1.le
      simp [hz0]
    · have hz0 : χ p.1 = 0 := specCutoff_eq_zero_of_le a k hL hgt.le
      simp [hz0]
  · have hAlt : ‖gaussianProfileMatrix a p.1‖ < R₃ :=
      (le_of_pow_le_pow_left₀ (by omega) hR₂.le
        ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a p.1) hk).trans
          (not_lt.mp hgt))).trans_lt hR₂₃
    have hu := isUnit_sub_smul_one_of_forall_Icc
      ((isHermitian_gaussianProfileMatrix a p.1).add hB) hr
      ((norm_add_le _ _).trans (add_le_add hAlt.le hB_norm)) (hS p.2 hp.2)
    obtain ⟨u, hux⟩ := hu
    have haff : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
        gaussianProfileMatrix a q.1 + B - q.2 • (1 : Matrix (Fin N) (Fin N) ℂ)) p :=
      ((((contDiff_gaussianProfileMatrix a).continuous.comp continuous_fst).add
        continuous_const).sub (continuous_snd.smul continuous_const)).continuousAt
    have hinv_u : ContinuousAt (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
        (gaussianProfileMatrix a p.1 + B - p.2 • 1) := by
      rw [← hux]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u).continuousAt
    have hinv : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
        (gaussianProfileMatrix a q.1 + B - q.2 • 1)⁻¹) p := by
      have hc := ContinuousAt.comp
        (g := (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))
        (f := fun q : (Fin N × Fin N → ℝ) × ℂ ↦ gaussianProfileMatrix a q.1 + B - q.2 • 1)
        hinv_u haff
      simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hc
    have hχc : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦ (χ q.1 : ℂ)) p :=
      (Complex.ofRealCLM.continuous.comp
        ((contDiff_specCutoff a k L).continuous.comp continuous_fst)).continuousAt
    exact (hχc.smul hinv).continuousWithinAt

/-- Complex differentiability of the cutoff expected trace resolvent
`z ↦ E[χ(g) * N⁻¹ Tr((A(g) + B - z • 1)⁻¹)]` on `closedBall c r`. -/
private lemma differentiableOn_integral_specCutoff_resolventTrace_add {N : ℕ} (hN : 0 < N)
    (a : Fin N → Fin N → ℝ) {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) {M_B : ℝ}
    (hB_norm : ‖B‖ ≤ M_B) {k : ℕ} (hk : 0 < k) {R₂ R₃ r : ℝ}
    (hR₂ : 0 < R₂) (hR₂₃ : R₂ < R₃) (hr : 0 < r) {c : ℂ}
    (hc : ∀ w ∈ closedBall c r, ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B), r ≤ ‖(x : ℂ) - w‖) :
    DifferentiableOn ℂ (fun z : ℂ ↦
      ∫ g, (specCutoff a k (R₂ ^ (2 * k)) g : ℂ) *
        ((N : ℂ)⁻¹ * (gaussianProfileMatrix a g + B - z • 1)⁻¹.trace)
        ∂gaussianMatrixMeasure N) (closedBall c r) := by
  set χ := specCutoff a k (R₂ ^ (2 * k))
  set L : ℝ := R₂ ^ (2 * k)
  have hL : 0 < L := pow_pos hR₂ (2 * k)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro z hz
  have hball_dist : ∀ w ∈ ball z (r / 2), ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B),
      r / 2 ≤ ‖(x : ℂ) - w‖ := by
    intro w hw x hx
    have h1 := hc z hz x hx
    have h2 : ‖w - z‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖(x : ℂ) - z‖ ≤ ‖(x : ℂ) - w‖ + ‖w - z‖ := by
      simpa using norm_add_le ((x : ℂ) - w) (w - z)
    linarith
  let F : ℂ → (Fin N × Fin N → ℝ) → ℂ := fun w g ↦
    (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix a g + B - w • 1)⁻¹.trace)
  let F' : ℂ → (Fin N × Fin N → ℝ) → ℂ := fun w g ↦
    (χ g : ℂ) * ((N : ℂ)⁻¹ *
      ((gaussianProfileMatrix a g + B - w • 1)⁻¹ *
        (gaussianProfileMatrix a g + B - w • 1)⁻¹).trace)
  have hcont_ball := continuousOn_specCutoff_mul_resolvent_add a hB hB_norm hk hR₂ hR₂₃
    (half_pos hr) (S := ball z (r / 2)) hball_dist
  have hF_meas (w : ℂ) (hw : w ∈ ball z (r / 2)) :
      AEStronglyMeasurable (F w) (gaussianMatrixMeasure N) := by
    have hc1 : Continuous (fun g ↦ (χ g : ℂ) • (gaussianProfileMatrix a g + B - w • 1)⁻¹) :=
      hcont_ball.comp_continuous (continuous_id'.prodMk continuous_const) (fun _ ↦ ⟨trivial, hw⟩)
    have htr : Continuous (fun g ↦ ((χ g : ℂ) • (gaussianProfileMatrix a g + B - w • 1)⁻¹).trace) :=
      (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.comp hc1
    have heq : F w = fun g ↦ (N : ℂ)⁻¹ *
        ((χ g : ℂ) • (gaussianProfileMatrix a g + B - w • 1)⁻¹).trace := by
      ext g; simp [F, Matrix.trace_smul]; ring
    rw [heq]; exact (continuous_const.mul htr).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z) (gaussianMatrixMeasure N) := by
    have hz_mem : z ∈ ball z (r / 2) := mem_ball_self (half_pos hr)
    have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re) :=
      (contDiff_re_trace_pow a (2 * k)).continuous
    have hcF' : Continuous (F' z) := by
      rw [continuous_iff_continuousAt]
      intro g
      by_cases hgt : L < ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hopen : IsOpen {h | L < ((gaussianProfileMatrix a h ^ (2 * k)).trace).re} :=
          isOpen_lt continuous_const hT_cont
        exact (continuousAt_const (y := (0 : ℂ))).congr
          (Filter.eventually_of_mem (hopen.mem_nhds hgt) fun h hh ↦ by
            have hz0 : χ h = 0 := specCutoff_eq_zero_of_le a k hL hh.le
            simp [F', hz0])
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (not_lt.mp hgt))).trans_lt hR₂₃
        have hu := isUnit_sub_smul_one_of_forall_Icc
          ((isHermitian_gaussianProfileMatrix a g).add hB) (half_pos hr)
          ((norm_add_le _ _).trans (add_le_add hAlt.le hB_norm)) (hball_dist z hz_mem)
        have hRcd : ContinuousAt (fun h ↦ (gaussianProfileMatrix a h + B - z • 1)⁻¹) g :=
          (contDiffAt_resolvent_gaussianProfileMatrix a B z hu).continuousAt
        exact ((Complex.ofRealCLM.continuous.comp
          (contDiff_specCutoff a k L).continuous).continuousAt).mul
          (continuousAt_const.mul
            ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.comp
              (hRcd.mul hRcd)))
    exact hcF'.aestronglyMeasurable
  have hF_int : Integrable (F z) (gaussianMatrixMeasure N) := by
    refine Integrable.of_bound (hF_meas z (mem_ball_self (half_pos hr))) (r / 2)⁻¹
      (Eventually.of_forall fun g ↦ ?_)
    by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
    · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
      dsimp only [F]; rw [hz0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
    · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
        (le_of_pow_le_pow_left₀ (by omega) hR₂.le
          ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
            (le_of_not_ge hgt))).trans_lt hR₂₃
      have hRb : ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖ ≤ (r / 2)⁻¹ :=
        l2_opNorm_inv_sub_smul_one_le_of_forall_Icc ((isHermitian_gaussianProfileMatrix a g).add hB)
          (half_pos hr) ((norm_add_le _ _).trans (add_le_add hAlt.le hB_norm))
          (hball_dist z (mem_ball_self (half_pos hr)))
      have htr := Matrix.norm_trace_le_card_mul_l2_opNorm (gaussianProfileMatrix a g + B - z • 1)⁻¹
      rw [Fintype.card_fin] at htr
      dsimp only [F]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
      have h1 : (N : ℝ)⁻¹ * ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹.trace‖ ≤ (r / 2)⁻¹ := by
        calc _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖) := by gcongr
          _ = ‖(gaussianProfileMatrix a g + B - z • 1)⁻¹‖ := by field_simp [hNpos.ne']
          _ ≤ (r / 2)⁻¹ := hRb
      exact (mul_le_mul_of_nonneg_left h1 (specCutoff_nonneg _ _ _ _)).trans
        (mul_le_of_le_one_left (by positivity) (specCutoff_le_one _ _ _ _))
  have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := F) (F' := F') (bound := fun _ ↦ (r / 2)⁻¹ ^ 2)
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr)))
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr))) hF_meas)
    hF_int hF'_meas
    (Eventually.of_forall fun g w hw ↦ by
      by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
        dsimp only [F']; rw [hz0]; simp only [Complex.ofReal_zero, zero_mul, norm_zero]; positivity
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (le_of_not_ge hgt))).trans_lt hR₂₃
        have hRb : ‖(gaussianProfileMatrix a g + B - w • 1)⁻¹‖ ≤ (r / 2)⁻¹ :=
          l2_opNorm_inv_sub_smul_one_le_of_forall_Icc
            ((isHermitian_gaussianProfileMatrix a g).add hB) (half_pos hr)
            ((norm_add_le _ _).trans (add_le_add hAlt.le hB_norm)) (hball_dist w hw)
        have htr := Matrix.norm_trace_le_card_mul_l2_opNorm
          ((gaussianProfileMatrix a g + B - w • 1)⁻¹ * (gaussianProfileMatrix a g + B - w • 1)⁻¹)
        rw [Fintype.card_fin] at htr
        dsimp only [F']
        rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (specCutoff_nonneg _ _ _ _)]
        have h1 : (N : ℝ)⁻¹ * ‖((gaussianProfileMatrix a g + B - w • 1)⁻¹ *
            (gaussianProfileMatrix a g + B - w • 1)⁻¹).trace‖ ≤ (r / 2)⁻¹ ^ 2 := by
          calc _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖(gaussianProfileMatrix a g + B - w • 1)⁻¹ *
                (gaussianProfileMatrix a g + B - w • 1)⁻¹‖) := by gcongr
            _ = ‖(gaussianProfileMatrix a g + B - w • 1)⁻¹ *
                (gaussianProfileMatrix a g + B - w • 1)⁻¹‖ := by field_simp [hNpos.ne']
            _ ≤ ‖(gaussianProfileMatrix a g + B - w • 1)⁻¹‖ *
                ‖(gaussianProfileMatrix a g + B - w • 1)⁻¹‖ := norm_mul_le _ _
            _ ≤ (r / 2)⁻¹ * (r / 2)⁻¹ := mul_le_mul hRb hRb (norm_nonneg _) (by positivity)
            _ = (r / 2)⁻¹ ^ 2 := (sq _).symm
        exact (mul_le_mul_of_nonneg_left h1 (specCutoff_nonneg _ _ _ _)).trans
          (mul_le_of_le_one_left (by positivity) (specCutoff_le_one _ _ _ _)))
    (integrable_const _)
    (Eventually.of_forall fun g w hw ↦ by
      by_cases hgt : L ≤ ((gaussianProfileMatrix a g ^ (2 * k)).trace).re
      · have hz0 : χ g = 0 := specCutoff_eq_zero_of_le a k hL hgt
        simp only [F, F', hz0, Complex.ofReal_zero, zero_mul]
        exact hasDerivAt_const w (0 : ℂ)
      · have hAlt : ‖gaussianProfileMatrix a g‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix a g) hk).trans
              (le_of_not_ge hgt))).trans_lt hR₂₃
        have hu := isUnit_sub_smul_one_of_forall_Icc
          ((isHermitian_gaussianProfileMatrix a g).add hB) (half_pos hr)
          ((norm_add_le _ _).trans (add_le_add hAlt.le hB_norm)) (hball_dist w hw)
        have hR := hasDerivAt_resolvent_matrix (gaussianProfileMatrix a g + B) hu
        have htr :=
          (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w hR
        simpa only [F, F', Function.comp_def, LinearMap.coe_toContinuousLinearMap',
          Matrix.traceLinearMap_apply] using (htr.const_mul (N : ℂ)⁻¹).const_mul (χ g : ℂ))
  exact hderiv.2.differentiableAt.differentiableWithinAt

/-- Given `ρ > 0`, `M_B ≥ 0`, and a compact `K ⊆ ℂ \ [-(2√ρ + M_B), 2√ρ + M_B]`, constructs
exterior separation radii `2√ρ < R₀ < R₂ < R₃` and `r > 0` such that the `r`-closed neighborhood
of `K` stays at distance `≥ r` from `[-(R₃ + M_B), R₃ + M_B]`. -/
theorem exists_exterior_radii_of_isCompact {ρ M_B : ℝ} (hρ : 0 < ρ) (hMB : 0 ≤ M_B)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt ρ + M_B)) (2 * Real.sqrt ρ + M_B))ᶜ) :
    ∃ (R₀ R₂ R₃ r : ℝ), 2 * Real.sqrt ρ < R₀ ∧ R₀ < R₂ ∧ R₂ < R₃ ∧ 0 < r ∧
      ∀ z ∈ K, ∀ ζ ∈ closedBall z r, ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B), r ≤ ‖(x : ℂ) - ζ‖ := by
  by_cases hK_ne : K.Nonempty
  · let I : Set ℂ := ((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ + M_B)) (2 * Real.sqrt ρ + M_B)
    have hI_closed : IsClosed I := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    have ha0_nn : 0 ≤ 2 * Real.sqrt ρ + M_B := by positivity
    have hI_ne : I.Nonempty := ⟨0, ⟨0, ⟨by linarith, ha0_nn⟩, by simp⟩⟩
    obtain ⟨z₀, hz₀, hz₀_min⟩ :=
      hK_comp.exists_isMinOn hK_ne (Metric.continuous_infDist_pt I).continuousOn
    set d : ℝ := Metric.infDist z₀ I
    have hd_pos : 0 < d := by
      rw [← hI_closed.notMem_iff_infDist_pos hI_ne]
      exact hK_out hz₀
    refine ⟨2 * Real.sqrt ρ + d / 8, 2 * Real.sqrt ρ + d / 4, 2 * Real.sqrt ρ + 3 * d / 8, d / 4,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro z hz ζ hζ x hx
    have hzd : d ≤ Metric.infDist z I := hz₀_min hz
    let a0 : ℝ := 2 * Real.sqrt ρ + M_B
    let x' : ℝ := max (-a0) (min a0 x)
    have hx'_mem : (x' : ℂ) ∈ I :=
      ⟨x', ⟨le_max_left _ _, max_le (by dsimp only [a0]; linarith) (min_le_left _ _)⟩, rfl⟩
    have hx_diff : ‖(x : ℂ) - (x' : ℂ)‖ ≤ 3 * d / 8 := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
      have hx1 : -(a0 + 3 * d / 8) ≤ x := by dsimp only [a0]; linarith [hx.1]
      have hx2 : x ≤ a0 + 3 * d / 8 := by dsimp only [a0]; linarith [hx.2]
      dsimp only [x']
      constructor
      · rcases le_total x (-a0) with hle | hge
        · rw [min_eq_right (by linarith), max_eq_left hle]; linarith
        · rcases le_total x a0 with hle2 | hge2
          · rw [min_eq_right hle2, max_eq_right hge]; linarith
          · rw [min_eq_left hge2, max_eq_right (by linarith)]; linarith
      · rcases le_total x (-a0) with hle | hge
        · rw [min_eq_right (by linarith), max_eq_left hle]; linarith
        · rcases le_total x a0 with hle2 | hge2
          · rw [min_eq_right hle2, max_eq_right hge]; linarith
          · rw [min_eq_left hge2, max_eq_right (by linarith)]; linarith
    have hdist_x' : d ≤ ‖(x' : ℂ) - z‖ := by
      calc d ≤ Metric.infDist z I := hzd
        _ ≤ dist z (x' : ℂ) := Metric.infDist_le_dist_of_mem hx'_mem
        _ = ‖(x' : ℂ) - z‖ := by rw [dist_comm, dist_eq_norm]
    have hζz : ‖ζ - z‖ ≤ d / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hζ
    have htri : ‖(x' : ℂ) - z‖ ≤ ‖(x : ℂ) - ζ‖ + ‖(x : ℂ) - (x' : ℂ)‖ + ‖ζ - z‖ := by
      have heq : (x' : ℂ) - z = ((x : ℂ) - ζ) - ((x : ℂ) - (x' : ℂ)) + (ζ - z) := by ring
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hK_ne
    refine ⟨2 * Real.sqrt ρ + 1, 2 * Real.sqrt ρ + 2, 2 * Real.sqrt ρ + 3, 1,
      by linarith, by linarith, by linarith, one_pos, ?_⟩
    intro z hz; simp [hK_ne] at hz

/-- **Master Cauchy-Fubini uniform exterior derivative concentration lemma**:
if `f g` is holomorphic on each closed ball `closedBall c r` (`c ∈ s`) for `g ∈ G`, agrees on
those balls with a jointly continuous bounded cutoff function `F_cut` whose pointwise `L¹` norm is
at most `η`, then the probability that `sup_{z ∈ K} ‖iteratedDeriv m (f g) z‖ > ε` is bounded by
`P(Gᶜ) + s.card * (m! * 2^(m+1) / r^m) * η / ε`. -/
theorem measure_exists_mem_compact_norm_iteratedDeriv_gt_le {N : ℕ}
    {s : Finset ℂ} {K : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hK_cov : K ⊆ ⋃ c ∈ s, ball c (r / 2))
    (m : ℕ) {G : Set (Fin N × Fin N → ℝ)}
    {f F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ} {B η ε : ℝ} (hε : 0 < ε)
    (hf_diff : ∀ g ∈ G, ∀ c ∈ s, DifferentiableOn ℂ (f g) (closedBall c r))
    (hf_eq : ∀ g ∈ G, ∀ c ∈ s, ∀ ζ ∈ closedBall c r, f g ζ = F_cut g ζ)
    (hF_cont : ∀ c ∈ s, ContinuousOn (Function.uncurry F_cut) (Set.univ ×ˢ closedBall c r))
    (hF_bd : ∀ c ∈ s, ∀ g, ∀ ζ ∈ closedBall c r, ‖F_cut g ζ‖ ≤ B)
    (hF_L1 : ∀ c ∈ s, ∀ ζ ∈ closedBall c r, ∫ g, ‖F_cut g ζ‖ ∂gaussianMatrixMeasure N ≤ η) :
    gaussianMatrixMeasure N {g | ∃ z ∈ K, ε < ‖iteratedDeriv m (f g) z‖} ≤
      gaussianMatrixMeasure N Gᶜ +
        ENNReal.ofReal ((s.card : ℝ) * ((m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m) * η / ε) := by
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  have hCm_pos : 0 < C_m := by
    have : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    dsimp only [C_m]; positivity
  have hball (c : ℂ) (hc : c ∈ s) :
      gaussianMatrixMeasure N {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖} ≤
        ENNReal.ofReal (C_m * η / ε) := by
    let Y : (Fin N × Fin N → ℝ) → ℝ := fun g ↦
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F_cut g (circleMap c r θ)‖
    have hmap_mem (θ : ℝ) : circleMap c r θ ∈ closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero,
        abs_of_pos hr]
    have hcont_prod : Continuous (fun p : ℝ × (Fin N × Fin N → ℝ) ↦
        ‖F_cut p.2 (circleMap c r p.1)‖) := by
      have h1 : Continuous (fun p : ℝ × (Fin N × Fin N → ℝ) ↦ (p.2, circleMap c r p.1)) :=
        continuous_snd.prodMk ((continuous_circleMap c r).comp continuous_fst)
      have h2 := (hF_cont c hc).norm.comp_continuous h1 (fun p ↦ ⟨trivial, hmap_mem p.1⟩)
      simpa [Function.comp_def, Function.uncurry] using h2
    have hprod_int : Integrable
        (Function.uncurry fun θ g ↦ ‖F_cut g (circleMap c r θ)‖)
        ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod (gaussianMatrixMeasure N)) := by
      have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) :=
        isFiniteMeasure_restrict.mpr (by
          rw [Set.uIoc_of_le Real.two_pi_pos.le]; exact measure_Ioc_lt_top.ne)
      have hprod_fin : IsFiniteMeasure
          ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod (gaussianMatrixMeasure N)) :=
        @Measure.prod.instIsFiniteMeasure _ _ _ _ _ _ hfin inferInstance
      have hconst : Integrable (fun _ : ℝ × (Fin N × Fin N → ℝ) ↦ max B 0)
          ((volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))).prod (gaussianMatrixMeasure N)) :=
        @integrable_const _ _ _ _ _ hprod_fin (max B 0)
      exact hconst.mono' hcont_prod.aestronglyMeasurable (Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact (hF_bd c hc p.2 (circleMap c r p.1) (hmap_mem p.1)).trans (le_max_left _ _))
    have hY_nn : ∀ g, 0 ≤ Y g := fun g ↦
      intervalIntegral.integral_nonneg Real.two_pi_pos.le (fun θ _ ↦ norm_nonneg _)
    have hY_int : Integrable Y (gaussianMatrixMeasure N) := by
      have h1 : Integrable (fun g ↦ ∫ θ, ‖F_cut g (circleMap c r θ)‖
          ∂volume.restrict (Set.uIoc (0 : ℝ) (2 * Real.pi))) (gaussianMatrixMeasure N) :=
        hprod_int.integral_prod_right
      refine h1.congr (Eventually.of_forall fun g ↦ ?_)
      dsimp only [Y]
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
        Set.uIoc_of_le Real.two_pi_pos.le]
    have hY_expect : ∫ g, Y g ∂gaussianMatrixMeasure N ≤ 2 * Real.pi * η := by
      rw [← MeasureTheory.intervalIntegral_integral_swap hprod_int]
      have hint_θ : IntervalIntegrable
          (fun θ ↦ ∫ g, ‖F_cut g (circleMap c r θ)‖ ∂gaussianMatrixMeasure N) volume
          0 (2 * Real.pi) := by
        rw [intervalIntegrable_iff]
        exact hprod_int.integral_prod_left
      calc ∫ θ in (0 : ℝ)..(2 * Real.pi),
              ∫ g, ‖F_cut g (circleMap c r θ)‖ ∂gaussianMatrixMeasure N
          ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), η :=
            intervalIntegral.integral_mono_on Real.two_pi_pos.le hint_θ
              intervalIntegrable_const (fun θ _ ↦ hF_L1 c hc (circleMap c r θ) (hmap_mem θ))
        _ = 2 * Real.pi * η := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    let thresh : ℝ := 2 * Real.pi * ε / C_m
    have hthresh_pos : 0 < thresh := by
      have := Real.two_pi_pos; dsimp only [thresh]; positivity
    have hsub : {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖} ⊆
        {g | thresh ≤ Y g} := by
      intro g ⟨hg, w, hw, hlt⟩
      have hw_ball : w ∈ ball c r := Metric.ball_subset_ball (by linarith) hw
      have hcauchy := (hf_diff g hg c hc).circleIntegral_one_div_sub_pow_smul m hw_ball
      have hnorm_lhs : ‖(2 * Real.pi * Complex.I / (m.factorial : ℂ)) •
          iteratedDeriv m (f g) w‖ =
          (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m (f g) w‖ := by
        rw [smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
          Complex.norm_natCast]
      have hnorm_int : ‖∮ ζ in C(c, r), (1 / (ζ - w) ^ (m + 1)) • f g ζ‖ ≤
          (2 ^ (m + 1) / r ^ m) * Y g := by
        rw [circleIntegral]
        have hpt_bd (θ : ℝ) :
            ‖deriv (circleMap c r) θ • ((1 / (circleMap c r θ - w) ^ (m + 1)) •
              f g (circleMap c r θ))‖ ≤
              (2 ^ (m + 1) / r ^ m) * ‖F_cut g (circleMap c r θ)‖ := by
          have hdist : r / 2 ≤ ‖circleMap c r θ - w‖ := by
            have h1 : ‖circleMap c r θ - c‖ = r := by
              rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
            have h2 : ‖w - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
            have htri : ‖circleMap c r θ - c‖ ≤ ‖circleMap c r θ - w‖ + ‖w - c‖ := by
              simpa using norm_add_le (circleMap c r θ - w) (w - c)
            linarith
          have hd_norm : ‖deriv (circleMap c r) θ‖ = r := by
            rw [deriv_circleMap, norm_mul, norm_circleMap_zero, Complex.norm_I, mul_one,
              abs_of_pos hr]
          rw [hf_eq g hg c hc (circleMap c r θ) (hmap_mem θ), smul_eq_mul, smul_eq_mul,
            norm_mul, norm_mul, hd_norm, norm_div, norm_one, norm_pow]
          have hinv_le : 1 / ‖circleMap c r θ - w‖ ^ (m + 1) ≤ 1 / (r / 2) ^ (m + 1) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hdist _)
          have hcoeff : r * (1 / (r / 2) ^ (m + 1)) = 2 ^ (m + 1) / r ^ m := by
            rw [div_pow]; field_simp [hr.ne']; ring
          calc r * (1 / ‖circleMap c r θ - w‖ ^ (m + 1) * ‖F_cut g (circleMap c r θ)‖)
              = (r * (1 / ‖circleMap c r θ - w‖ ^ (m + 1))) * ‖F_cut g (circleMap c r θ)‖ := by
                ring
            _ ≤ (r * (1 / (r / 2) ^ (m + 1))) * ‖F_cut g (circleMap c r θ)‖ := by gcongr
            _ = (2 ^ (m + 1) / r ^ m) * ‖F_cut g (circleMap c r θ)‖ := by rw [hcoeff]
        have hY_cont_θ : Continuous (fun θ : ℝ ↦ ‖F_cut g (circleMap c r θ)‖) :=
          hcont_prod.comp (continuous_id'.prodMk continuous_const)
        calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
                deriv (circleMap c r) θ • ((1 / (circleMap c r θ - w) ^ (m + 1)) •
                  f g (circleMap c r θ))‖
            ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
                ‖deriv (circleMap c r) θ • ((1 / (circleMap c r θ - w) ^ (m + 1)) •
                  f g (circleMap c r θ))‖ :=
              intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
          _ ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
                (2 ^ (m + 1) / r ^ m) * ‖F_cut g (circleMap c r θ)‖ := by
              refine intervalIntegral.integral_mono_on Real.two_pi_pos.le ?_
                (hY_cont_θ.intervalIntegrable _ _ |>.const_mul _) (fun θ _ ↦ hpt_bd θ)
              have hcont_i : Continuous (fun θ : ℝ ↦
                  deriv (circleMap c r) θ • ((1 / (circleMap c r θ - w) ^ (m + 1)) •
                    F_cut g (circleMap c r θ))) := by
                have hne : ∀ θ : ℝ, circleMap c r θ - w ≠ 0 := fun θ h0 ↦ by
                  have h1 : ‖circleMap c r θ - c‖ = r := by
                    rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr]
                  have h2 : ‖w - c‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
                  rw [sub_eq_zero.mp h0] at h1; linarith
                have hF_θ : Continuous (fun θ : ℝ ↦ F_cut g (circleMap c r θ)) :=
                  (hF_cont c hc).comp_continuous
                    (continuous_const.prodMk (continuous_circleMap c r))
                    (fun θ ↦ ⟨trivial, hmap_mem θ⟩)
                have hd_c : Continuous (fun θ : ℝ ↦ deriv (circleMap c r) θ) := by
                  simp_rw [deriv_circleMap]; exact (continuous_circleMap 0 r).mul continuous_const
                exact hd_c.smul
                  ((continuous_const.div
                    (((continuous_circleMap c r).sub continuous_const).pow (m + 1))
                    (fun θ ↦ pow_ne_zero _ (hne θ))).smul hF_θ)
              have heq_i : (fun θ : ℝ ↦ ‖deriv (circleMap c r) θ •
                  ((1 / (circleMap c r θ - w) ^ (m + 1)) • f g (circleMap c r θ))‖) =
                  fun θ ↦ ‖deriv (circleMap c r) θ •
                    ((1 / (circleMap c r θ - w) ^ (m + 1)) • F_cut g (circleMap c r θ))‖ := by
                ext θ; rw [hf_eq g hg c hc (circleMap c r θ) (hmap_mem θ)]
              rw [heq_i]; exact hcont_i.norm.intervalIntegrable _ _
          _ = (2 ^ (m + 1) / r ^ m) * Y g := intervalIntegral.integral_const_mul _ _
      have hbound : (2 * Real.pi / (m.factorial : ℝ)) * ‖iteratedDeriv m (f g) w‖ ≤
          (2 ^ (m + 1) / r ^ m) * Y g := by rw [← hnorm_lhs, ← hcauchy]; exact hnorm_int
      have hfac_pos : 0 < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have h1 : (2 * Real.pi / (m.factorial : ℝ)) * ε < (2 ^ (m + 1) / r ^ m) * Y g :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt (by positivity)) hbound
      have h2 : thresh * (2 ^ (m + 1) / r ^ m) = (2 * Real.pi / (m.factorial : ℝ)) * ε := by
        dsimp only [thresh, C_m]; field_simp [hr.ne', hfac_pos.ne']
      exact le_of_mul_le_mul_right (by linarith : thresh * (2 ^ (m + 1) / r ^ m) ≤
        Y g * (2 ^ (m + 1) / r ^ m)) (by positivity)
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hY_nn) hY_int thresh
    have hreal_le : (gaussianMatrixMeasure N).real {g | thresh ≤ Y g} ≤ C_m * η / ε := by
      have h2 := div_le_div_of_nonneg_right (hmarkov.trans hY_expect) hthresh_pos.le
      rw [mul_div_cancel_left₀ _ hthresh_pos.ne'] at h2
      refine h2.trans_eq ?_; dsimp only [thresh]; field_simp [Real.pi_pos.ne', hCm_pos.ne', hε.ne']
    calc gaussianMatrixMeasure N {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2),
            ε < ‖iteratedDeriv m (f g) w‖}
        ≤ gaussianMatrixMeasure N {g | thresh ≤ Y g} := measure_mono hsub
      _ = ENNReal.ofReal ((gaussianMatrixMeasure N).real {g | thresh ≤ Y g}) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      _ ≤ ENNReal.ofReal (C_m * η / ε) := ENNReal.ofReal_le_ofReal hreal_le
  have hcover : {g | ∃ z ∈ K, ε < ‖iteratedDeriv m (f g) z‖} ⊆
      Gᶜ ∪ ⋃ c ∈ s, {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖} := by
    intro g ⟨z, hz, hlt⟩
    by_cases hg : g ∈ G
    · right
      have hz_cov := hK_cov hz
      simp only [Set.mem_iUnion] at hz_cov ⊢
      obtain ⟨c, hc, hzc⟩ := hz_cov
      exact ⟨c, hc, hg, z, hzc, hlt⟩
    · exact Or.inl hg
  calc gaussianMatrixMeasure N {g | ∃ z ∈ K, ε < ‖iteratedDeriv m (f g) z‖}
      ≤ gaussianMatrixMeasure N (Gᶜ ∪
          ⋃ c ∈ s, {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖}) :=
        measure_mono hcover
    _ ≤ gaussianMatrixMeasure N Gᶜ +
          gaussianMatrixMeasure N
            (⋃ c ∈ s, {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖}) :=
        measure_union_le _ _
    _ ≤ gaussianMatrixMeasure N Gᶜ +
          ∑ c ∈ s, gaussianMatrixMeasure N
            {g | g ∈ G ∧ ∃ w ∈ ball c (r / 2), ε < ‖iteratedDeriv m (f g) w‖} :=
        add_le_add le_rfl (measure_biUnion_finset_le _ _)
    _ ≤ gaussianMatrixMeasure N Gᶜ + ∑ _c ∈ s, ENNReal.ofReal (C_m * η / ε) :=
        add_le_add le_rfl (Finset.sum_le_sum fun c hc ↦ hball c hc)
    _ = gaussianMatrixMeasure N Gᶜ + ENNReal.ofReal ((s.card : ℝ) * C_m * η / ε) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 2; ring

end ComplexResolventHelpers

section MainExteriorConcentration

/-- Helper: if `p N ≤ ENNReal.ofReal (N⁻¹^4) + ENNReal.ofReal (C * (N^β)⁻¹)` eventually with
`β > 0`, then `p N → 0`. -/
private lemma tendsto_zero_of_eventually_le_tail_add_rpow {C β : ℝ} (hβ : 0 < β) {p : ℕ → ENNReal}
    (hbound : ∀ᶠ N : ℕ in atTop,
      p N ≤ ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4) + ENNReal.ofReal (C * ((N : ℝ) ^ β)⁻¹)) :
    Tendsto p atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℝ) ^ 4) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop)).pow 4
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  have h2 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (C * ((N : ℝ) ^ β)⁻¹)) atTop (𝓝 0) := by
    have hr : Tendsto (fun N : ℕ ↦ C * ((N : ℝ) ^ β)⁻¹) atTop (𝓝 0) := by
      have hpow : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ β) atTop atTop :=
        (tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)
    simpa only [ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hr
  have hsum : Tendsto (fun N : ℕ ↦
      ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4) + ENNReal.ofReal (C * ((N : ℝ) ^ β)⁻¹)) atTop (𝓝 0) := by
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) hbound

/-- Rate algebra helper: converts `K_c * (C / N^q) / (t * (N^(q - α))⁻¹)` into
`(K_c * C / t) * (N^α)⁻¹`. -/
private lemma exterior_rate_simp {K_c C t N q α : ℝ} (hN : 0 < N) (ht : 0 < t) :
    K_c * (C / N ^ q) / (t * (N ^ (q - α))⁻¹) = (K_c * C / t) * (N ^ α)⁻¹ := by
  have hrp : N ^ (q - α) = N ^ q * (N ^ α)⁻¹ := by
    rw [Real.rpow_sub hN, div_eq_mul_inv]
  have hNq : N ^ q ≠ 0 := (Real.rpow_pos_of_pos hN q).ne'
  rw [hrp, mul_inv, inv_inv]
  field_simp [hNq, ht.ne']

/-- Rewrites `{‖A g‖ ≤ R₀}ᶜ` as `{2√ρ + (R₀ - 2√ρ) < ‖A g‖}`. -/
private lemma compl_opNorm_le_eq {N : ℕ} (a : Fin N → Fin N → ℝ) (ρ R₀ : ℝ) :
    ({g | ‖gaussianProfileMatrix a g‖ ≤ R₀} : Set (Fin N × Fin N → ℝ))ᶜ =
      {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix a g‖} := by
  ext g; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  constructor <;> intro h <;> linarith

/-- Bundles exterior radii `(R₀, R₂, R₃, r)` with a finite cover `s : Finset ℂ` of `K` by
`ball c (r / 2)` whose enlarged compact set `⋃ c ∈ s, closedBall c r` stays at distance `≥ r`
from `[-(R₃ + M_B), R₃ + M_B]`. -/
private lemma exists_exterior_cover_of_isCompact {ρ M_B : ℝ} (hρ : 0 < ρ) (hMB : 0 ≤ M_B)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt ρ + M_B)) (2 * Real.sqrt ρ + M_B))ᶜ) :
    ∃ (R₀ R₂ R₃ r : ℝ) (s : Finset ℂ),
      2 * Real.sqrt ρ < R₀ ∧ R₀ < R₂ ∧ R₂ < R₃ ∧ 0 < r ∧
      K ⊆ ⋃ c ∈ s, ball c (r / 2) ∧
      IsCompact (⋃ c ∈ s, closedBall c r) ∧
      ∀ ζ ∈ (⋃ c ∈ s, closedBall c r),
        ∀ x ∈ Icc (-(R₃ + M_B)) (R₃ + M_B), r ≤ ‖(x : ℂ) - ζ‖ := by
  obtain ⟨R₀, R₂, R₃, r, hR₀, hR₂, hR₂₃, hr, hKr_dist⟩ :=
    exists_exterior_radii_of_isCompact hρ hMB hK_comp hK_out
  obtain ⟨s0, hs_sub, hs_fin, hK_cov0⟩ := hK_comp.elim_finite_subcover_image
    (c := fun c : ℂ ↦ ball c (r / 2)) (fun _ _ ↦ isOpen_ball)
    (fun z hz ↦ Set.mem_biUnion hz (mem_ball_self (half_pos hr)))
  let s : Finset ℂ := hs_fin.toFinset
  have hK_cov : K ⊆ ⋃ c ∈ s, ball c (r / 2) := by
    intro z hz
    have h1 := hK_cov0 hz
    simp only [Set.mem_iUnion] at h1 ⊢
    obtain ⟨c, hc, hzc⟩ := h1
    exact ⟨c, hs_fin.mem_toFinset.mpr hc, hzc⟩
  refine ⟨R₀, R₂, R₃, r, s, hR₀, hR₂, hR₂₃, hr, hK_cov,
    s.isCompact_biUnion fun c _ ↦ isCompact_closedBall c r, ?_⟩
  intro ζ hζ x hx
  simp only [Set.mem_iUnion] at hζ
  obtain ⟨c, hc, hζc⟩ := hζ
  exact hKr_dist c (hs_sub (hs_fin.mem_toFinset.mp hc)) ζ hζc x hx

/-- Specialization of `exists_exterior_cover_of_isCompact` to `M_B = 0`. -/
private lemma exists_exterior_cover_zero {ρ : ℝ} (hρ : 0 < ρ) {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ)) (2 * Real.sqrt ρ))ᶜ) :
    ∃ (R₀ R₂ R₃ r : ℝ) (s : Finset ℂ),
      2 * Real.sqrt ρ < R₀ ∧ 0 < R₀ ∧ R₀ < R₂ ∧ 0 < R₂ ∧ R₂ < R₃ ∧ 0 < r ∧
      K ⊆ ⋃ c ∈ s, ball c (r / 2) ∧
      IsCompact (⋃ c ∈ s, closedBall c r) ∧
      ∀ ζ ∈ (⋃ c ∈ s, closedBall c r), ∀ x ∈ Icc (-R₃) R₃, r ≤ ‖(x : ℂ) - ζ‖ := by
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₂, hR₂₃, hr, hK_cov, hKr_comp, hKr_d⟩ :=
    exists_exterior_cover_of_isCompact hρ le_rfl hK_comp (by simpa [add_zero] using hK_out)
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  exact ⟨R₀, R₂, R₃, r, s, hR₀, hR₀_pos, hR₂, hR₀_pos.trans hR₂, hR₂₃, hr, hK_cov, hKr_comp,
    fun ζ hζ x hx ↦ hKr_d ζ hζ x (by simpa [add_zero] using hx)⟩

/-- Cutoff `specCutoff a k (R₂^(2k))` equals `1` when `‖A g‖ ≤ R₀` and `N R₀^(2k) ≤ R₂^(2k)/2`. -/
private lemma specCutoff_eq_one_of_opNorm_le {N : ℕ} (a : Fin N → Fin N → ℝ)
    {k : ℕ} (hk : 0 < k) {R₀ R₂ : ℝ} (hR₂ : 0 < R₂)
    (hNR₀ : (N : ℝ) * R₀ ^ (2 * k) ≤ R₂ ^ (2 * k) / 2)
    {g : Fin N × Fin N → ℝ} (hg : ‖gaussianProfileMatrix a g‖ ≤ R₀) :
    specCutoff a k (R₂ ^ (2 * k)) g = 1 :=
  specCutoff_eq_one hk (pow_pos hR₂ (2 * k))
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hg _)
      (Nat.cast_nonneg N)).trans hNR₀)

/-- Converts the `ENNReal` tail bound at `2√ρ + (R₀ - 2√ρ)` to a `.toReal` bound at `R₀`. -/
private lemma toReal_measure_opNorm_gt_le {N : ℕ} (a : Fin N → Fin N → ℝ) {ρ R₀ : ℝ}
    (htail : gaussianMatrixMeasure N
      {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix a g‖} ≤
      ENNReal.ofReal ((N : ℝ)⁻¹ ^ 4)) :
    (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix a g‖}).toReal ≤ (N : ℝ)⁻¹ ^ 4 := by
  have heq : {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix a g‖} =
      {g | R₀ < ‖gaussianProfileMatrix a g‖} := by
    ext g; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
  rw [heq] at htail
  simpa only [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹ ^ 4)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top htail

/-- **Theorem 1 (Trace Resolvent Exterior Concentration)**: for a generalized Gaussian Wigner
sequence `a N` with `0 ≤ a N u v ≤ c₂ / N` and `|∑ j, a N i j - ρ| ≤ c₃ / N`, every compact
`K ⊆ ℂ \ [-2√ρ, 2√ρ]`, derivative order `m : ℕ`, exponent `0 < α`, and threshold `t > 0`,
`P(∃ z ∈ K, t * N^{-(1 - α)} < ‖iteratedDeriv m (s_N - m_{sc,ρ}) z‖) → 0`. -/
theorem tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTrace_sub_semicircle_gt
    {ρ c₂ c₃ α t : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hα : 0 < α) (ht : 0 < t)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - ρ| ≤ c₃ / (N : ℝ))
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ)) (2 * Real.sqrt ρ))ᶜ)
    (m : ℕ) :
    Tendsto (fun N : ℕ ↦ gaussianMatrixMeasure N
      {g | ∃ z ∈ K, t * ((N : ℝ) ^ (1 - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦ (N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g - w • 1)⁻¹.trace -
          resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) z‖}) atTop (𝓝 0) := by
  let v : ℝ≥0 := ⟨ρ, hρ.le⟩
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₀_pos, hR₂, hR₂_pos, hR₂₃, hr, hK_cov, hKr_comp, hKr_d⟩ :=
    exists_exterior_cover_zero hρ hK_comp hK_out
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  let kN : ℕ → ℕ := fun N ↦ Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  obtain ⟨C_mean, hCmean_nn, hmean_ev⟩ :=
    exists_const_eventually_norm_integral_specCutoff_resolvent_diag_sub_semicircle_le
      hρ hc₂ hc₃ hR₀ hR₂ hR₂₃ hr a hsym hnn hmax hrow hKr_comp hKr_d
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀)
    a hsym hnn (fun N i ↦ by linarith [(abs_le.mp (hrow N i)).2]) hmax 4
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_nn : 0 ≤ C_k := by
    have := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₂); dsimp only [C_k]; positivity
  let C_V : ℝ := 4 * c₂ / r ^ 4 + 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_L1 : ℝ := Real.sqrt C_V + C_mean
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  refine tendsto_zero_of_eventually_le_tail_add_rpow (C := (s.card : ℝ) * C_m * C_L1 / t) hα ?_
  filter_upwards [eventually_ge_atTop 1, hmean_ev, htail_ev] with N hN1 ⟨hNR₀, hp_le, hmean⟩ htail
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hkN_le : (kN N : ℝ) ≤ C_k * (N : ℝ) := (kN_properties hR₀_pos hR₂ hN1).1
  set χ := specCutoff (a N) (kN N) (R₂ ^ (2 * kN N))
  set L : ℝ := R₂ ^ (2 * kN N)
  have hL : 0 < L := pow_pos hR₂_pos (2 * kN N)
  let msc : ℂ → ℂ := fun w ↦ resolventTransform (semicircleReal 0 v) w
  have hmsc_cont : ContinuousOn msc K_r := by
    have hopen : IsOpen (((↑) : ℝ → ℂ) ''
        Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
      (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
    refine ((hopen.analyticOn_iff_analyticOnNhd.mp
      (analyticOn_resolventTransform_semicircleReal v)).continuousOn).mono ?_
    rintro ζ hζ ⟨x, hx, rfl⟩
    have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
    have h1 := hKr_d (x : ℂ) hζ x ⟨by linarith, by linarith⟩
    rw [sub_self, norm_zero] at h1; linarith
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g - w • 1)⁻¹.trace - msc w
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g - w • 1)⁻¹.trace) - msc w
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix (a N) g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := 2 * r⁻¹) (η := C_L1 / (N : ℝ) ^ (1 : ℝ)) (ε := t * ((N : ℝ) ^ (1 - α))⁻¹)
    (by positivity)
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix (a N) g) hr
        (hg.trans (hR₂.le.trans hR₂₃.le)) (hKr_d w hw_Kr)
      have htr :=
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w
          (hasDerivAt_resolvent_matrix (gaussianProfileMatrix (a N) g) hu)).const_mul (N : ℂ)⁻¹
      have hmsc_d : DifferentiableAt ℂ msc w := by
        have hopen : IsOpen (((↑) : ℝ → ℂ) ''
            Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)))ᶜ :=
          (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
        have hw_out : w ∉ ((↑) : ℝ → ℂ) ''
            Icc (-(2 * Real.sqrt (v : ℝ))) (2 * Real.sqrt (v : ℝ)) := by
          rintro ⟨x, hx, rfl⟩
          have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
          have h1 := hKr_d (x : ℂ) hw_Kr x ⟨by linarith, by linarith⟩
          rw [sub_self, norm_zero] at h1; linarith
        exact ((hopen.analyticOn_iff_analyticOnNhd.mp
          (analyticOn_resolventTransform_semicircleReal v)) w hw_out).differentiableAt
      exact (htr.differentiableAt.sub hmsc_d).differentiableWithinAt)
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one_of_opNorm_le (a N) (Nat.succ_pos _) hR₂_pos hNR₀ hg
      simp only [f, F_cut, h1, Complex.ofReal_one, one_mul])
    (fun c hc ↦ by
      have h1 := continuousOn_specCutoff_mul_resolvent_add (k := kN N) (a N) Matrix.isHermitian_zero
        (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0) (Nat.succ_pos _) hR₂_pos hR₂₃ hr
        (S := closedBall c r)
        (fun w hw x hx ↦ hKr_d w (Set.mem_biUnion hc hw) x (by simpa using hx))
      have htr0 := continuousOn_const (c := (N : ℂ)⁻¹) |>.mul
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.comp_continuousOn h1)
      have htr : ContinuousOn (fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 - p.2 • 1)⁻¹).trace)
          (Set.univ ×ˢ closedBall c r) := by
        convert htr0 using 1; ext ⟨g, w⟩; simp [χ, add_zero]
      have heq : Function.uncurry F_cut = fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 - p.2 • 1)⁻¹).trace -
            msc p.2 := by ext ⟨g, w⟩; simp [F_cut, Matrix.trace_smul]; ring
      rw [heq]
      exact htr.sub ((hmsc_cont.mono fun w hw ↦ Set.mem_biUnion hc hw).comp
        continuousOn_snd (fun _ hp ↦ hp.2)))
    (fun c hc g ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        Matrix.isHermitian_zero (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0)
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (fun x hx ↦ hKr_d ζ hζ_Kr x (by simpa using hx))
      have h1 : ‖(χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g - ζ • 1)⁻¹.trace)‖ ≤
          r⁻¹ := by simpa only [add_zero] using hvar.2.1 g
      have h2 : ‖msc ζ‖ ≤ r⁻¹ := norm_resolventTransform_semicircleReal_le v hr fun x hx ↦ by
        have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
        exact hKr_d ζ hζ_Kr x ⟨by linarith, by linarith⟩
      exact (norm_sub_le _ _).trans (by linarith))
    (fun c hc ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      let X : (Fin N × Fin N → ℝ) → ℂ := fun g ↦
        (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g - ζ • 1)⁻¹.trace)
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        Matrix.isHermitian_zero (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0)
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (fun x hx ↦ hKr_d ζ hζ_Kr x (by simpa using hx))
      have hV_le : 4 * c₂ / ((N : ℝ) ^ 2 * r ^ 4) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
          C_V / (N : ℝ) ^ 2 := by
        have h1 := add_k_sq_tail_le_div_sq (A := 4 * c₂ / r ^ 4)
          (B := 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) (by positivity)
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg hNpos hkN_le hp_le
        refine (le_of_eq ?_).trans h1
        ring
      have hmean_tr : ‖(∫ h, X h ∂gaussianMatrixMeasure N) - msc ζ‖ ≤ C_mean / (N : ℝ) := by
        have hrow_int (i : Fin N) : Integrable (fun g ↦ (χ g : ℂ) *
            (gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ i i) (gaussianMatrixMeasure N) :=
          let hp := variance_specCutoff_resolvent_apply_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
            (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr) i i
          Integrable.of_bound hp.1.continuous.aestronglyMeasurable r⁻¹ (Eventually.of_forall hp.2.1)
        have hEX : ∫ h, X h ∂gaussianMatrixMeasure N =
            (N : ℂ)⁻¹ * ∑ i : Fin N, ∫ h, (χ h : ℂ) *
              (gaussianProfileMatrix (a N) h - ζ • 1)⁻¹ i i ∂gaussianMatrixMeasure N := by
          have hrew : X = fun h ↦ (N : ℂ)⁻¹ * ∑ i : Fin N,
              (χ h : ℂ) * (gaussianProfileMatrix (a N) h - ζ • 1)⁻¹ i i := by
            ext h; simp [X, Matrix.trace, Matrix.diag, Finset.mul_sum]; ring_nf
          rw [hrew, integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hrow_int i)]
        have hsub : (∫ h, X h ∂gaussianMatrixMeasure N) - msc ζ =
            (N : ℂ)⁻¹ * ∑ i : Fin N, ((∫ h, (χ h : ℂ) *
              (gaussianProfileMatrix (a N) h - ζ • 1)⁻¹ i i ∂gaussianMatrixMeasure N) - msc ζ) := by
          rw [hEX, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_sub, ← mul_assoc,
            inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hNpos_nat.ne'), one_mul]
        rw [hsub, norm_mul, norm_inv, Complex.norm_natCast]
        calc _ ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(∫ h, (χ h : ℂ) *
                (gaussianProfileMatrix (a N) h - ζ • 1)⁻¹ i i ∂gaussianMatrixMeasure N) - msc ζ‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, (C_mean / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hmean ζ hζ_Kr i)
                (inv_nonneg.mpr hNpos.le)
          _ = C_mean / (N : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
      have hvar_c : Continuous X := by simpa only [X, add_zero] using hvar.1.continuous
      have hvar_b : ∀ g, ‖X g‖ ≤ r⁻¹ := by simpa only [X, add_zero] using hvar.2.1
      have hvar_v : ∫ g, ‖X g - ∫ h, X h ∂gaussianMatrixMeasure N‖ ^ 2 ∂gaussianMatrixMeasure N ≤
          C_V / (N : ℝ) ^ 2 := by
        have hv0 := hvar.2.2
        simp only [add_zero] at hv0
        exact hv0.trans hV_le
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := msc ζ) hvar_c hvar_b
        (by dsimp only [C_V]; positivity) hvar_v hmean_tr
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity), Real.sqrt_sq hNpos.le] at hL1
      rw [Real.rpow_one]
      exact hL1.trans_eq (by dsimp only [C_L1]; ring))
  rw [compl_opNorm_le_eq (a N) ρ R₀, exterior_rate_simp hNpos ht] at hmaster
  exact hmaster.trans (add_le_add htail le_rfl)

/-- **Theorem 1' (Spectral-Measure Exterior Concentration)**: identical `N^{-(1 - α)}` uniform
convergence in probability written in terms of `resolventTransform (spectralMeasure A_{N+1})`. -/
theorem tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTransform_sub_semicircle_gt
    {ρ c₂ c₃ α t : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hα : 0 < α) (ht : 0 < t)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - ρ| ≤ c₃ / (N : ℝ))
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ)) (2 * Real.sqrt ρ))ᶜ)
    (m : ℕ) :
    Tendsto (fun N : ℕ ↦ gaussianMatrixMeasure (N + 1)
      {g | ∃ z ∈ K, t * (((N + 1 : ℕ) : ℝ) ^ (1 - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦
          resolventTransform ((gaussianProfileMatrix (a (N + 1)) g).spectralMeasure
            (isHermitian_gaussianProfileMatrix (a (N + 1)) g) : Measure ℝ) w -
          resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) z‖}) atTop (𝓝 0) := by
  obtain ⟨R₀, R₂, R₃, r, hR₀, hR₂, hR₂₃, hr, hKr_dist⟩ :=
    exists_exterior_radii_of_isCompact hρ le_rfl hK_comp (by simpa [add_zero] using hK_out)
  have htrace :=
    (tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTrace_sub_semicircle_gt
      hρ hc₂ hc₃ hα ht a hsym hnn hmax hrow hK_comp hK_out m).comp (tendsto_add_atTop_nat 1)
  have htail := (tendsto_measure_opNorm_gt_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀) a hsym hnn
    (fun N i ↦ by linarith [(abs_le.mp (hrow N i)).2]) hmax).comp (tendsto_add_atTop_nat 1)
  have hsum : Tendsto (fun N : ℕ ↦
      gaussianMatrixMeasure (N + 1)
        {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix (a (N + 1)) g‖} +
      gaussianMatrixMeasure (N + 1)
        {g | ∃ z ∈ K, t * (((N + 1 : ℕ) : ℝ) ^ (1 - α))⁻¹ <
          ‖iteratedDeriv m (fun w ↦ ((N + 1 : ℕ) : ℂ)⁻¹ *
            (gaussianProfileMatrix (a (N + 1)) g - w • 1)⁻¹.trace -
            resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) z‖}) atTop (𝓝 0) := by
    simpa [Function.comp_def] using htail.add htrace
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun N ↦ ?_)
  have hsub : {g | ∃ z ∈ K, t * (((N + 1 : ℕ) : ℝ) ^ (1 - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦
          resolventTransform ((gaussianProfileMatrix (a (N + 1)) g).spectralMeasure
            (isHermitian_gaussianProfileMatrix (a (N + 1)) g) : Measure ℝ) w -
          resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) z‖} ⊆
      {g | 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix (a (N + 1)) g‖} ∪
      {g | ∃ z ∈ K, t * (((N + 1 : ℕ) : ℝ) ^ (1 - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦ ((N + 1 : ℕ) : ℂ)⁻¹ *
          (gaussianProfileMatrix (a (N + 1)) g - w • 1)⁻¹.trace -
          resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) z‖} := by
    intro g ⟨z, hz, hlt⟩
    by_cases hg : 2 * Real.sqrt ρ + (R₀ - 2 * Real.sqrt ρ) < ‖gaussianProfileMatrix (a (N + 1)) g‖
    · exact Or.inl hg
    · right
      refine ⟨z, hz, ?_⟩
      have hAlt : ‖gaussianProfileMatrix (a (N + 1)) g‖ ≤ R₃ := by linarith
      have hev : (fun w ↦
            resolventTransform ((gaussianProfileMatrix (a (N + 1)) g).spectralMeasure
              (isHermitian_gaussianProfileMatrix (a (N + 1)) g) : Measure ℝ) w -
            resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) =ᶠ[𝓝 z]
          (fun w ↦ ((N + 1 : ℕ) : ℂ)⁻¹ *
            (gaussianProfileMatrix (a (N + 1)) g - w • 1)⁻¹.trace -
            resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w) := by
        refine Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun w hw ↦ ?_
        have hnotmem : w ∉ spectrum ℂ (gaussianProfileMatrix (a (N + 1)) g) := by
          have hu := isUnit_sub_smul_one_of_forall_Icc
            (isHermitian_gaussianProfileMatrix (a (N + 1)) g) hr hAlt
            (fun x hx ↦ by
              simpa [add_zero] using hKr_dist z hz w (Metric.ball_subset_closedBall hw) x
                (by simpa using hx))
          rw [spectrum.mem_iff]
          intro hnotu
          have hneg : IsUnit (w • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) -
              gaussianProfileMatrix (a (N + 1)) g) := by
            simpa [neg_sub] using hu.neg
          exact hnotu (by simpa [Algebra.algebraMap_eq_smul_one] using hneg)
        have hspec := Matrix.resolventTransform_spectralMeasure
          (gaussianProfileMatrix (a (N + 1)) g)
          (isHermitian_gaussianProfileMatrix (a (N + 1)) g) hnotmem
        rw [Matrix.normalizedResolventTrace_def, Fintype.card_fin] at hspec
        dsimp only
        rw [hspec]
      rwa [hev.iteratedDeriv_eq m] at hlt
  exact (measure_mono hsub).trans (measure_union_le _ _)

/-- **Theorem 2 (Entrywise Exterior Concentration)**: uniform `N^{-(1/2 - α)}` concentration of
`iteratedDeriv m` of individual resolvent entries `(A_N - z • 1)⁻¹ (u N) (v N)` around
`δ_{u N, v N} m_{sc,ρ}(z)` on every compact `K ⊆ ℂ \ [-2√ρ, 2√ρ]`. -/
theorem tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolvent_apply_sub_gt
    {ρ c₂ c₃ α t : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hα : 0 < α) (ht : 0 < t)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, |∑ j : Fin N, a N i j - ρ| ≤ c₃ / (N : ℝ))
    (u v : (N : ℕ) → Fin N)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ)) (2 * Real.sqrt ρ))ᶜ)
    (m : ℕ) :
    Tendsto (fun N : ℕ ↦ gaussianMatrixMeasure N
      {g | ∃ z ∈ K, t * ((N : ℝ) ^ ((1 / 2 : ℝ) - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦ (gaussianProfileMatrix (a N) g - w • 1)⁻¹ (u N) (v N) -
          if u N = v N then resolventTransform (semicircleReal 0 ⟨ρ, hρ.le⟩) w else 0) z‖})
      atTop (𝓝 0) := by
  let vρ : ℝ≥0 := ⟨ρ, hρ.le⟩
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₀_pos, hR₂, hR₂_pos, hR₂₃, hr, hK_cov, hKr_comp, hKr_d⟩ :=
    exists_exterior_cover_zero hρ hK_comp hK_out
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  let kN : ℕ → ℕ := fun N ↦ Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  obtain ⟨C_mean, hCmean_nn, hmean_ev⟩ :=
    exists_const_eventually_norm_integral_specCutoff_resolvent_diag_sub_semicircle_le
      hρ hc₂ hc₃ hR₀ hR₂ hR₂₃ hr a hsym hnn hmax hrow hKr_comp hKr_d
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀)
    a hsym hnn (fun N i ↦ by linarith [(abs_le.mp (hrow N i)).2]) hmax 4
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_nn : 0 ≤ C_k := by
    have := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₂); dsimp only [C_k]; positivity
  let C_V : ℝ := 4 * c₂ / r ^ 4 + 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_L1 : ℝ := Real.sqrt C_V + C_mean
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  refine tendsto_zero_of_eventually_le_tail_add_rpow (C := (s.card : ℝ) * C_m * C_L1 / t) hα ?_
  filter_upwards [eventually_ge_atTop 1, hmean_ev, htail_ev] with N hN1 ⟨hNR₀, hp_le, hmean⟩ htail
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hkN_le : (kN N : ℝ) ≤ C_k * (N : ℝ) := (kN_properties hR₀_pos hR₂ hN1).1
  set χ := specCutoff (a N) (kN N) (R₂ ^ (2 * kN N))
  set L : ℝ := R₂ ^ (2 * kN N)
  have hL : 0 < L := pow_pos hR₂_pos (2 * kN N)
  let tgt : ℂ → ℂ := fun w ↦
    if u N = v N then resolventTransform (semicircleReal 0 vρ) w else 0
  have htgt_cont : ContinuousOn tgt K_r := by
    by_cases huv : u N = v N
    · simp only [tgt, huv, ↓reduceIte]
      have hopen : IsOpen (((↑) : ℝ → ℂ) ''
          Icc (-(2 * Real.sqrt (vρ : ℝ))) (2 * Real.sqrt (vρ : ℝ)))ᶜ :=
        (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
      refine ((hopen.analyticOn_iff_analyticOnNhd.mp
        (analyticOn_resolventTransform_semicircleReal vρ)).continuousOn).mono ?_
      rintro ζ hζ ⟨x, hx, rfl⟩
      have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
      have h1 := hKr_d (x : ℂ) hζ x ⟨by linarith, by linarith⟩
      rw [sub_self, norm_zero] at h1; linarith
    · simp only [tgt, huv, ↓reduceIte]; exact continuousOn_const
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (gaussianProfileMatrix (a N) g - w • 1)⁻¹ (u N) (v N) - tgt w
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (χ g : ℂ) * (gaussianProfileMatrix (a N) g - w • 1)⁻¹ (u N) (v N) - tgt w
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix (a N) g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := 2 * r⁻¹) (η := C_L1 / (N : ℝ) ^ (1 / 2 : ℝ))
    (ε := t * ((N : ℝ) ^ ((1 / 2 : ℝ) - α))⁻¹) (by positivity)
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix (a N) g) hr
        (hg.trans (hR₂.le.trans hR₂₃.le)) (hKr_d w hw_Kr)
      have hent :=
        ((Matrix.entryLinearMap ℂ ℂ (u N) (v N)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
          w (hasDerivAt_resolvent_matrix (gaussianProfileMatrix (a N) g) hu)).differentiableAt
      have htgt_d : DifferentiableAt ℂ tgt w := by
        by_cases huv : u N = v N
        · simp only [tgt, huv, ↓reduceIte]
          have hopen : IsOpen (((↑) : ℝ → ℂ) ''
              Icc (-(2 * Real.sqrt (vρ : ℝ))) (2 * Real.sqrt (vρ : ℝ)))ᶜ :=
            (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
          have hw_out : w ∉ ((↑) : ℝ → ℂ) ''
              Icc (-(2 * Real.sqrt (vρ : ℝ))) (2 * Real.sqrt (vρ : ℝ)) := by
            rintro ⟨x, hx, rfl⟩
            have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
            have h1 := hKr_d (x : ℂ) hw_Kr x ⟨by linarith, by linarith⟩
            rw [sub_self, norm_zero] at h1; linarith
          exact ((hopen.analyticOn_iff_analyticOnNhd.mp
            (analyticOn_resolventTransform_semicircleReal vρ)) w hw_out).differentiableAt
        · simp only [tgt, huv, ↓reduceIte]; exact differentiableAt_const _
      exact (hent.sub htgt_d).differentiableWithinAt)
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one_of_opNorm_le (a N) (Nat.succ_pos _) hR₂_pos hNR₀ hg
      simp [f, F_cut, h1])
    (fun c hc ↦ by
      have hsub_Kr : closedBall c r ⊆ K_r := fun w hw ↦ Set.mem_biUnion hc hw
      have h1 := continuousOn_specCutoff_mul_resolvent_add (k := kN N) (a N) Matrix.isHermitian_zero
        (by simp : ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ ≤ 0) (Nat.succ_pos _) hR₂_pos hR₂₃ hr
        (S := closedBall c r) (fun w hw x hx ↦ hKr_d w (hsub_Kr hw) x (by simpa using hx))
      have hent : ContinuousOn (fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 - p.2 • 1)⁻¹) (u N) (v N))
          (Set.univ ×ˢ closedBall c r) := by
        simpa only [add_zero, Function.comp_def, LinearMap.coe_toContinuousLinearMap',
          Matrix.entryLinearMap_apply] using
          (Matrix.entryLinearMap ℝ ℂ (u N) (v N)).toContinuousLinearMap.continuous.comp_continuousOn
            h1
      have heq : Function.uncurry F_cut = fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 - p.2 • 1)⁻¹) (u N) (v N) - tgt p.2 := by
        ext ⟨g, w⟩; simp [F_cut]
      rw [heq]
      exact hent.sub ((htgt_cont.mono hsub_Kr).comp continuousOn_snd (fun _ hp ↦ hp.2)))
    (fun c hc g ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_resolvent_apply_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr) (u N) (v N)
      have h2 : ‖tgt ζ‖ ≤ r⁻¹ := by
        by_cases huv : u N = v N
        · simp only [tgt, huv, ↓reduceIte]
          exact norm_resolventTransform_semicircleReal_le vρ hr fun x hx ↦ by
            have hx' : -(2 * Real.sqrt ρ) ≤ x ∧ x ≤ 2 * Real.sqrt ρ := hx
            exact hKr_d ζ hζ_Kr x ⟨by linarith, by linarith⟩
        · simp only [tgt, huv, ↓reduceIte, norm_zero]; exact inv_nonneg.mpr hr.le
      exact (norm_sub_le _ _).trans (by linarith [hvar.2.1 g]))
    (fun c hc ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_resolvent_apply_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr) (u N) (v N)
      have hV_le : 4 * c₂ / ((N : ℝ) * r ^ 4) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
          C_V / (N : ℝ) := by
        have hk2_p : (kN N : ℝ) ^ 2 *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
            C_k ^ 2 / (N : ℝ) ^ 2 := by
          calc _ ≤ (C_k * (N : ℝ)) ^ 2 * (N : ℝ)⁻¹ ^ 4 :=
                mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hkN_le 2) hp_le
                  ENNReal.toReal_nonneg (by positivity)
            _ = C_k ^ 2 / (N : ℝ) ^ 2 := by field_simp [hNpos.ne']
        have h2 : 4 * c₂ / ((N : ℝ) * r ^ 4) +
            (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
              (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
            4 * c₂ / r ^ 4 / (N : ℝ) + (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2) / (N : ℝ) ^ 2 := by
          have heq1 : 4 * c₂ / ((N : ℝ) * r ^ 4) = 4 * c₂ / r ^ 4 / (N : ℝ) := by ring
          have heq2 : (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
              (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal =
              (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * ((kN N : ℝ) ^ 2 *
                (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal) := by
            ring
          have heq3 : (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2) / (N : ℝ) ^ 2 =
              (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) * (C_k ^ 2 / (N : ℝ) ^ 2) := by ring
          rw [heq1, heq2, heq3]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk2_p
            (by positivity : (0 : ℝ) ≤ 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2))
        have h3 : (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2) / (N : ℝ) ^ 2 ≤
            (144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2) / (N : ℝ) := by gcongr; nlinarith
        dsimp only [C_V]; rw [add_div]; linarith only [h2, h3]
      have hmean_e : ‖(∫ h, (χ h : ℂ) * (gaussianProfileMatrix (a N) h - ζ • 1)⁻¹ (u N) (v N)
          ∂gaussianMatrixMeasure N) - tgt ζ‖ ≤ C_mean / Real.sqrt (N : ℝ) := by
        by_cases huv : u N = v N
        · simp only [tgt, huv, ↓reduceIte]
          have hsqN : Real.sqrt (N : ℝ) ≤ (N : ℝ) := Real.sqrt_le_iff.mpr ⟨hNpos.le, by nlinarith⟩
          exact (hmean ζ hζ_Kr (v N)).trans
            (div_le_div_of_nonneg_left hCmean_nn (Real.sqrt_pos.mpr hNpos) hsqN)
        · simp only [tgt, huv, ↓reduceIte, sub_zero]
          have hzero := integral_specCutoff_resolvent_pow_apply_eq_zero_of_ne (a N) (kN N) L ζ 1
            one_pos huv
          simp only [pow_one] at hzero
          rw [hzero, norm_zero]; positivity
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := tgt ζ) hvar.1.continuous hvar.2.1
        (by dsimp only [C_V]; positivity) (hvar.2.2.trans hV_le) hmean_e
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity)] at hL1
      rw [← Real.sqrt_eq_rpow]
      exact hL1.trans_eq (by dsimp only [C_L1]; ring))
  rw [compl_opNorm_le_eq (a N) ρ R₀, exterior_rate_simp hNpos ht] at hmaster
  exact hmaster.trans (add_le_add htail le_rfl)

/-- **Theorem 3 (Off-Diagonal Quadratic-Form Exterior Concentration)**: for bounded zero-diagonal
deterministic matrices `B N` (`‖B N‖ ≤ M_B`, `∀ u, B N u u = 0`), `iteratedDeriv m` of
`N⁻¹ Tr((A_N - z • 1)⁻² B_N)` concentrates at rate `N^{-(1 - α)}` around `0` uniformly on every
compact `K ⊆ ℂ \ [-2√ρ, 2√ρ]`. -/
theorem tendsto_measure_exists_mem_compact_norm_iteratedDeriv_trace_resolvent_sq_mul_gt
    {ρ c₂ c₃ M_B α t : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hMB : 0 ≤ M_B) (hα : 0 < α) (ht : 0 < t)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (B : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ)
    (hB_norm : ∀ N, ‖B N‖ ≤ M_B) (hB_diag : ∀ N u, B N u u = 0)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) '' Icc (-(2 * Real.sqrt ρ)) (2 * Real.sqrt ρ))ᶜ)
    (m : ℕ) :
    Tendsto (fun N : ℕ ↦ gaussianMatrixMeasure N
      {g | ∃ z ∈ K, t * ((N : ℝ) ^ (1 - α))⁻¹ <
        ‖iteratedDeriv m (fun w ↦ (N : ℂ)⁻¹ *
          (((gaussianProfileMatrix (a N) g - w • 1)⁻¹ ^ 2) * B N).trace) z‖}) atTop (𝓝 0) := by
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₀_pos, hR₂, hR₂_pos, hR₂₃, hr, hK_cov, _, hKr_d⟩ :=
    exists_exterior_cover_zero hρ hK_comp hK_out
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  let kN : ℕ → ℕ := fun N ↦ Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀)
    a hsym hnn hrow hmax 4
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_nn : 0 ≤ C_k := by
    have := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₂); dsimp only [C_k]; positivity
  let C_V : ℝ := 16 * c₂ * M_B ^ 2 / r ^ 6 + 144 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  refine tendsto_zero_of_eventually_le_tail_add_rpow
    (C := (s.card : ℝ) * C_m * Real.sqrt C_V / t) hα ?_
  filter_upwards [eventually_ge_atTop 1, htail_ev] with N hN1 htail
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  obtain ⟨hkN_le, hNR₀⟩ := kN_properties hR₀_pos hR₂ hN1
  set χ := specCutoff (a N) (kN N) (R₂ ^ (2 * kN N))
  set L : ℝ := R₂ ^ (2 * kN N)
  have hL : 0 < L := pow_pos hR₂_pos (2 * kN N)
  have hp_le := toReal_measure_opNorm_gt_le (a N) htail
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (N : ℂ)⁻¹ * (((gaussianProfileMatrix (a N) g - w • 1)⁻¹ ^ 2) * B N).trace
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦ (χ g : ℂ) * f g w
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix (a N) g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := M_B * r⁻¹ ^ 2) (η := Real.sqrt C_V / (N : ℝ) ^ (1 : ℝ))
    (ε := t * ((N : ℝ) ^ (1 - α))⁻¹) (by positivity)
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc (isHermitian_gaussianProfileMatrix (a N) g) hr
        (hg.trans (hR₂.le.trans hR₂₃.le)) (hKr_d w hw_Kr)
      have hsq : DifferentiableAt ℂ (fun ζ ↦ ((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) * B N)
          w :=
        ((hasDerivAt_resolvent_matrix (gaussianProfileMatrix (a N) g) hu).differentiableAt.pow
          2).mul (differentiableAt_const _)
      exact (((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.differentiableAt.comp w
        hsq).const_mul (N : ℂ)⁻¹).differentiableWithinAt)
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one_of_opNorm_le (a N) (Nat.succ_pos _) hR₂_pos hNR₀ hg
      simp [F_cut, h1])
    (fun c hc ↦ by
      have hsub_Kr : closedBall c r ⊆ K_r := fun w hw ↦ Set.mem_biUnion hc hw
      have hT_cont : Continuous (fun g ↦ ((gaussianProfileMatrix (a N) g ^ (2 * kN N)).trace).re) :=
        (contDiff_re_trace_pow (a N) (2 * kN N)).continuous
      intro p hp
      by_cases hgt : L < ((gaussianProfileMatrix (a N) p.1 ^ (2 * kN N)).trace).re
      · have hopen : IsOpen ({g | L < ((gaussianProfileMatrix (a N) g ^ (2 * kN N)).trace).re} ×ˢ
            (Set.univ : Set ℂ)) := (isOpen_lt continuous_const hT_cont).prod isOpen_univ
        refine (continuousAt_const (y := (0 : ℂ))).continuousWithinAt.congr_of_eventuallyEq
          (Filter.eventually_of_mem (nhdsWithin_le_nhds (hopen.mem_nhds ⟨hgt, trivial⟩))
            fun q hq ↦ by
              have hz0 : χ q.1 = 0 := specCutoff_eq_zero_of_le (a N) (kN N) hL hq.1.le
              simp [Function.uncurry, F_cut, hz0])
          (by
            have hz0 : χ p.1 = 0 := specCutoff_eq_zero_of_le (a N) (kN N) hL hgt.le
            simp [Function.uncurry, F_cut, hz0])
      · have hAlt : ‖gaussianProfileMatrix (a N) p.1‖ < R₃ :=
          (le_of_pow_le_pow_left₀ (by omega) hR₂_pos.le
            ((opNorm_pow_two_mul_le_re_trace (isHermitian_gaussianProfileMatrix (a N) p.1)
              (Nat.succ_pos _)).trans (not_lt.mp hgt))).trans_lt hR₂₃
        obtain ⟨u0, hux⟩ := isUnit_sub_smul_one_of_forall_Icc
          (isHermitian_gaussianProfileMatrix (a N) p.1) hr hAlt.le (hKr_d p.2 (hsub_Kr hp.2))
        have haff : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
            gaussianProfileMatrix (a N) q.1 - q.2 • (1 : Matrix (Fin N) (Fin N) ℂ)) p :=
          (((contDiff_gaussianProfileMatrix (a N)).continuous.comp continuous_fst).sub
            (continuous_snd.smul continuous_const)).continuousAt
        have hinv_u : ContinuousAt
            (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ)
            (gaussianProfileMatrix (a N) p.1 - p.2 • 1) := by
          rw [← hux]; exact (hasFDerivAt_ringInverse (𝕜 := ℂ) u0).continuousAt
        have hinv : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
            (gaussianProfileMatrix (a N) q.1 - q.2 • 1)⁻¹) p := by
          have hc' := ContinuousAt.comp
            (g := (Ring.inverse : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℂ))
            (f := fun q : (Fin N × Fin N → ℝ) × ℂ ↦ gaussianProfileMatrix (a N) q.1 - q.2 • 1)
            hinv_u haff
          simpa only [Function.comp_def, Matrix.nonsing_inv_eq_ringInverse] using hc'
        have hχc : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦ (χ q.1 : ℂ)) p :=
          (Complex.ofRealCLM.continuous.comp
            ((contDiff_specCutoff (a N) (kN N) L).continuous.comp continuous_fst)).continuousAt
        have htr : ContinuousAt (fun q : (Fin N × Fin N → ℝ) × ℂ ↦
            (((gaussianProfileMatrix (a N) q.1 - q.2 • 1)⁻¹ ^ 2) * B N).trace) p :=
          (Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.continuousAt.comp
            ((hinv.pow 2).mul continuousAt_const)
        exact (hχc.mul (continuousAt_const.mul htr)).continuousWithinAt)
    (fun c hc g ζ hζ ↦
      (variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        (B N) (hB_norm N) hMB (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀
        (hKr_d ζ (Set.mem_biUnion hc hζ))).2.1 g)
    (fun c hc ζ hζ ↦ by
      have hζ_Kr : ζ ∈ K_r := Set.mem_biUnion hc hζ
      have hvar := variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat (hsym N) (hnn N) (hmax N)
        hc₂ (B N) (hB_norm N) hMB (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr)
      have hint_uv (u v : Fin N) : Integrable (fun g ↦ (χ g : ℂ) *
          ((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) u v) (gaussianMatrixMeasure N) := by
        let E : Matrix (Fin N) (Fin N) ℂ := Matrix.single v u (1 : ℂ)
        have hE_norm : ‖E‖ ≤ 1 := by
          rw [Matrix.l2_opNorm_def]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
          rw [one_mul, LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap',
            EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
          refine Real.sqrt_le_sqrt ?_
          have hvec (i : Fin N) :
              (Matrix.toEuclideanLin E x) i = if i = v then x u else 0 := by
            simp [Matrix.mulVec, dotProduct, E, Matrix.single_apply, ite_and, Finset.sum_ite_eq,
              eq_comm]
          simp_rw [hvec]
          have hsum : ∑ i : Fin N, ‖if i = v then x u else 0‖ ^ 2 = ‖x u‖ ^ 2 := by
            rw [Finset.sum_eq_single v]
            · simp
            · intro b _ hb; simp [hb]
            · intro hv; exact (hv (Finset.mem_univ v)).elim
          rw [hsum]
          exact Finset.single_le_sum (f := fun i : Fin N ↦ ‖x i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ u)
        have hvE := variance_specCutoff_trace_resolvent_sq_mul_le hNpos_nat (hsym N) (hnn N)
          (hmax N) hc₂ E hE_norm zero_le_one (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀ (hKr_d ζ hζ_Kr)
        have hrew : (fun g ↦ (χ g : ℂ) *
            ((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) u v) =
            fun g ↦ (N : ℂ) * ((χ g : ℂ) * ((N : ℂ)⁻¹ *
              (((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) * E).trace)) := by
          ext g
          have htr : (((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) * E).trace =
              ((gaussianProfileMatrix (a N) g - ζ • 1)⁻¹ ^ 2) u v := by
            simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, E, Matrix.single_apply,
              ite_and, Finset.sum_ite_eq]
          rw [htr]
          field_simp [Nat.cast_ne_zero.mpr hNpos_nat.ne']
        rw [hrew]
        exact (Integrable.of_bound hvE.1.continuous.aestronglyMeasurable (1 * r⁻¹ ^ 2)
          (Eventually.of_forall hvE.2.1)).const_mul (N : ℂ)
      have hzero : ∫ h, F_cut h ζ ∂gaussianMatrixMeasure N = 0 :=
        integral_specCutoff_trace_resolvent_sq_mul_eq_zero_of_diag_zero (a N) (kN N) L ζ (B N)
          (hB_diag N) hint_uv
      have hV_le : 16 * c₂ * M_B ^ 2 / ((N : ℝ) ^ 2 * r ^ 6) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
          C_V / (N : ℝ) ^ 2 := by
        have h1 := add_k_sq_tail_le_div_sq (A := 16 * c₂ * M_B ^ 2 / r ^ 6)
          (B := 144 * c₂ * (M_B * r⁻¹ ^ 2) ^ 2 / R₂ ^ 2) (by positivity)
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg hNpos hkN_le hp_le
        refine (le_of_eq ?_).trans h1; ring
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := 0) hvar.1.continuous hvar.2.1
        (by dsimp only [C_V]; positivity) (hvar.2.2.trans hV_le)
        (by rw [hzero, sub_zero, norm_zero])
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity), Real.sqrt_sq hNpos.le, add_zero] at hL1
      simpa only [sub_zero, Real.rpow_one] using hL1)
  rw [compl_opNorm_le_eq (a N) ρ R₀, exterior_rate_simp hNpos ht] at hmaster
  exact hmaster.trans (add_le_add htail le_rfl)

/-- **Theorem 4 (Perturbed Trace Resolvent Exterior Concentration around Cutoff Mean)**:
for bounded Hermitian deterministic perturbations `B N` (`‖B N‖ ≤ M_B`), `iteratedDeriv m` of
`N⁻¹ Tr((A_N + B_N - z • 1)⁻¹)` concentrates at rate `N^{-(1 - α)}` around its cutoff expectation
uniformly on every compact `K ⊆ ℂ \ [-(2√ρ + M_B), 2√ρ + M_B]`. -/
theorem tendsto_measure_exists_mem_compact_norm_iteratedDeriv_resolventTrace_add_sub_mean_gt
    {ρ c₂ c₃ M_B α t : ℝ} (hρ : 0 < ρ) (hc₂ : 0 ≤ c₂) (hMB : 0 ≤ M_B) (hα : 0 < α) (ht : 0 < t)
    (a : (N : ℕ) → Fin N → Fin N → ℝ)
    (hsym : ∀ N u v, a N u v = a N v u) (hnn : ∀ N u v, 0 ≤ a N u v)
    (hmax : ∀ N i j, a N i j ≤ c₂ / (N : ℝ))
    (hrow : ∀ N i, ∑ j : Fin N, a N i j ≤ ρ + c₃ / (N : ℝ))
    (B : (N : ℕ) → Matrix (Fin N) (Fin N) ℂ)
    (hB_herm : ∀ N, (B N).IsHermitian) (hB_norm : ∀ N, ‖B N‖ ≤ M_B)
    {K : Set ℂ} (hK_comp : IsCompact K)
    (hK_out : K ⊆ (((↑) : ℝ → ℂ) ''
      Icc (-(2 * Real.sqrt ρ + M_B)) (2 * Real.sqrt ρ + M_B))ᶜ)
    (m : ℕ) :
    ∃ (R₂ : ℝ) (kN : ℕ → ℕ), 2 * Real.sqrt ρ < R₂ ∧
      Tendsto (fun N : ℕ ↦ gaussianMatrixMeasure N
        {g | ∃ z ∈ K, t * ((N : ℝ) ^ (1 - α))⁻¹ <
          ‖iteratedDeriv m (fun w ↦
            (N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g + B N - w • 1)⁻¹.trace -
            ∫ h, (specCutoff (a N) (kN N) (R₂ ^ (2 * kN N)) h : ℂ) *
              ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) h + B N - w • 1)⁻¹.trace)
              ∂gaussianMatrixMeasure N) z‖}) atTop (𝓝 0) := by
  obtain ⟨R₀, R₂, R₃, r, s, hR₀, hR₂, hR₂₃, hr, hK_cov, _, hKr_d⟩ :=
    exists_exterior_cover_of_isCompact hρ hMB hK_comp hK_out
  have hR₀_pos : 0 < R₀ := lt_trans (by positivity) hR₀
  have hR₂_pos : 0 < R₂ := hR₀_pos.trans hR₂
  let kN : ℕ → ℕ := fun N ↦ Nat.ceil (Real.log (2 * (N : ℝ)) / (2 * Real.log (R₂ / R₀))) + 1
  refine ⟨R₂, kN, hR₀.trans hR₂, ?_⟩
  let K_r : Set ℂ := ⋃ c ∈ s, closedBall c r
  have htail_ev := measure_opNorm_gt_le_inv_pow_gaussianProfileMatrix hρ hc₂ (sub_pos.mpr hR₀)
    a hsym hnn hrow hmax 4
  let C_k : ℝ := 1 / Real.log (R₂ / R₀) + 2
  have hCk_nn : 0 ≤ C_k := by
    have := Real.log_pos ((one_lt_div hR₀_pos).mpr hR₂); dsimp only [C_k]; positivity
  let C_V : ℝ := 4 * c₂ / r ^ 4 + 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2 * C_k ^ 2
  let C_m : ℝ := (m.factorial : ℝ) * 2 ^ (m + 1) / r ^ m
  refine tendsto_zero_of_eventually_le_tail_add_rpow
    (C := (s.card : ℝ) * C_m * Real.sqrt C_V / t) hα ?_
  filter_upwards [eventually_ge_atTop 1, htail_ev] with N hN1 htail
  have hNpos_nat : 0 < N := Nat.pos_of_ne_zero (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos_nat
  obtain ⟨hkN_le, hNR₀⟩ := kN_properties hR₀_pos hR₂ hN1
  set χ := specCutoff (a N) (kN N) (R₂ ^ (2 * kN N))
  set L : ℝ := R₂ ^ (2 * kN N)
  have hL : 0 < L := pow_pos hR₂_pos (2 * kN N)
  have hp_le := toReal_measure_opNorm_gt_le (a N) htail
  let μ_cut : ℂ → ℂ := fun w ↦
    ∫ h, (χ h : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) h + B N - w • 1)⁻¹.trace)
      ∂gaussianMatrixMeasure N
  let f : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g + B N - w • 1)⁻¹.trace - μ_cut w
  let F_cut : (Fin N × Fin N → ℝ) → ℂ → ℂ := fun g w ↦
    (χ g : ℂ) * ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) g + B N - w • 1)⁻¹.trace) - μ_cut w
  have hμ_diff (c : ℂ) (hc : c ∈ s) : DifferentiableOn ℂ μ_cut (closedBall c r) :=
    differentiableOn_integral_specCutoff_resolventTrace_add hNpos_nat (a N) (hB_herm N)
      (hB_norm N) (Nat.succ_pos _) hR₂_pos hR₂₃ hr (fun w hw ↦ hKr_d w (Set.mem_biUnion hc hw))
  have hmaster := measure_exists_mem_compact_norm_iteratedDeriv_gt_le hr hK_cov m
    (G := {g | ‖gaussianProfileMatrix (a N) g‖ ≤ R₀}) (f := f) (F_cut := F_cut)
    (B := 2 * r⁻¹) (η := Real.sqrt C_V / (N : ℝ) ^ (1 : ℝ))
    (ε := t * ((N : ℝ) ^ (1 - α))⁻¹) (by positivity)
    (fun g hg c hc w hw ↦ by
      have hw_Kr : w ∈ K_r := Set.mem_biUnion hc hw
      have hu := isUnit_sub_smul_one_of_forall_Icc
        ((isHermitian_gaussianProfileMatrix (a N) g).add (hB_herm N)) hr
        ((norm_add_le _ _).trans (add_le_add (hg.trans (hR₂.le.trans hR₂₃.le)) (hB_norm N)))
        (hKr_d w hw_Kr)
      have htr :=
        ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w
          (hasDerivAt_resolvent_matrix (gaussianProfileMatrix (a N) g + B N) hu)).const_mul
            (N : ℂ)⁻¹
      exact htr.differentiableAt.differentiableWithinAt.sub (hμ_diff c hc w hw))
    (fun g hg _ _ _ _ ↦ by
      have h1 : χ g = 1 := specCutoff_eq_one_of_opNorm_le (a N) (Nat.succ_pos _) hR₂_pos hNR₀ hg
      simp [f, F_cut, h1])
    (fun c hc ↦ by
      have hsub_Kr : closedBall c r ⊆ K_r := fun w hw ↦ Set.mem_biUnion hc hw
      have h1 := continuousOn_specCutoff_mul_resolvent_add (k := kN N) (a N) (hB_herm N) (hB_norm N)
        (Nat.succ_pos _) hR₂_pos hR₂₃ hr (S := closedBall c r)
        (fun w hw ↦ hKr_d w (hsub_Kr hw))
      have htr : ContinuousOn (fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 + B N - p.2 • 1)⁻¹).trace)
          (Set.univ ×ˢ closedBall c r) :=
        continuousOn_const.mul
          ((Matrix.traceLinearMap (Fin N) ℂ ℂ).toContinuousLinearMap.continuous.comp_continuousOn
            h1)
      have heq : Function.uncurry F_cut = fun p : (Fin N × Fin N → ℝ) × ℂ ↦
          (N : ℂ)⁻¹ * ((χ p.1 : ℂ) • (gaussianProfileMatrix (a N) p.1 + B N - p.2 • 1)⁻¹).trace -
            μ_cut p.2 := by ext ⟨g, w⟩; simp [F_cut, Matrix.trace_smul]; ring
      rw [heq]
      exact htr.sub ((hμ_diff c hc).continuousOn.comp continuousOn_snd (fun _ hp ↦ hp.2)))
    (fun c hc g ζ hζ ↦ by
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        (hB_herm N) (hB_norm N) (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀
        (hKr_d ζ (Set.mem_biUnion hc hζ))
      have hX_int : Integrable (fun h ↦ (χ h : ℂ) *
          ((N : ℂ)⁻¹ * (gaussianProfileMatrix (a N) h + B N - ζ • 1)⁻¹.trace))
          (gaussianMatrixMeasure N) :=
        Integrable.of_bound hvar.1.continuous.aestronglyMeasurable r⁻¹
          (Eventually.of_forall hvar.2.1)
      have hμ_bd : ‖μ_cut ζ‖ ≤ r⁻¹ :=
        (norm_integral_le_integral_norm _).trans
          ((integral_mono hX_int.norm (integrable_const _) hvar.2.1).trans_eq
            (by rw [integral_const, probReal_univ, one_smul]))
      exact (norm_sub_le _ _).trans (by linarith [hvar.2.1 g]))
    (fun c hc ζ hζ ↦ by
      have hvar := variance_specCutoff_resolventTrace_add_le hNpos_nat (hsym N) (hnn N) (hmax N) hc₂
        (hB_herm N) (hB_norm N) (Nat.succ_pos _) hR₂_pos hR₂₃ hr hNR₀
        (hKr_d ζ (Set.mem_biUnion hc hζ))
      have hV_le : 4 * c₂ / ((N : ℝ) ^ 2 * r ^ 4) +
          (144 * (kN N : ℝ) ^ 2 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) *
            (gaussianMatrixMeasure N {g | R₀ < ‖gaussianProfileMatrix (a N) g‖}).toReal ≤
          C_V / (N : ℝ) ^ 2 := by
        have h1 := add_k_sq_tail_le_div_sq (A := 4 * c₂ / r ^ 4)
          (B := 144 * c₂ * r⁻¹ ^ 2 / R₂ ^ 2) (by positivity)
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg hNpos hkN_le hp_le
        refine (le_of_eq ?_).trans h1; ring
      have hL1 := integral_norm_sub_le_sqrt_var_add_bias (c := μ_cut ζ) hvar.1.continuous hvar.2.1
        (by dsimp only [C_V]; positivity) (hvar.2.2.trans hV_le) (by rw [sub_self, norm_zero])
      rw [Real.sqrt_div (by dsimp only [C_V]; positivity), Real.sqrt_sq hNpos.le, add_zero] at hL1
      rwa [Real.rpow_one])
  rw [compl_opNorm_le_eq (a N) ρ R₀, exterior_rate_simp hNpos ht] at hmaster
  exact hmaster.trans (add_le_add htail le_rfl)

end MainExteriorConcentration

end ProbabilityTheory
