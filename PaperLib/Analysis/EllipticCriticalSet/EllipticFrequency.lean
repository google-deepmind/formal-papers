module

public import PaperLib.Analysis.EllipticCriticalSet.AdaptedFrequency
public import PaperLib.Analysis.EllipticCriticalSet.EllipticApproximation
public import PaperLib.Analysis.EllipticCriticalSet.FrequencyBridge
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicBeta
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicCompactness
public import PaperLib.Analysis.EllipticCriticalSet.HarmonicPinching
public import PaperLib.Analysis.EllipticCriticalSet.JonesBeta
public import PaperLib.Analysis.EllipticCriticalSet.SphericalExpansion

import PaperLib.Analysis.Calculus.GradientChainRule
import PaperLib.Analysis.MeanInequalities.RealInequalities
import TauCeti.Analysis.InnerProductSpace.Harmonic.Dilation
import all PaperLib.Analysis.EllipticCriticalSet.JonesBeta

/-!
# Elliptic Frequency Bridging, Jones `β²` Bound, and Off-Plane Stability

This module connects weak divergence-form solutions of uniformly elliptic PDEs with `C^α`
coefficients (`-div(A ∇u) = 0` on `B_4(0)`) to the harmonic compactness, homogeneity pinching, and
Jones `β²` machinery. Using the normal-coordinate adapted rescaling
`v(y) = u(z + 4 s₁ √A(z) y)`, upgraded `C^1` harmonic approximation, and local `L²` oscillation
equivalence, we prove:
1. `exists_elliptic_jonesBetaSq_le`: the `(d - 2)`-dimensional Jones `β²`-number of critical
   points in `B(z, s)` is controlled by the summed modified frequency drop between `2^(kL + 2) s`
   and `2^(kL + 3) s`.
2. `exists_elliptic_offPlane_and_freq_close`: quantitative linear independence and small modified
   frequency pinching at `d - 1` points force the critical set in `B(z, 2s)` into an `εs`-tube
   around the `(d - 2)`-plane and pin the modified frequency at scale `ρs` within `ε`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace Matrix TauCeti
open PaperLib.Analysis.Calculus PaperLib.Analysis.MeanInequalities
open scoped ContDiff Gradient RealInnerProductSpace BigOperators ENNReal NNReal

namespace PaperLib.Analysis.EllipticCriticalSet

open Internal

section PrivateEngine

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private abbrev freqH (H : Euc d → ℝ) (q : Euc d) (r : ℝ) : ℝ :=
  Real.log (harmonicSolidOsc (fun w ↦ H (q + w)) (2 * r) /
    harmonicSolidOsc (fun w ↦ H (q + w)) r) / (2 * Real.log 2)

private lemma volume_real_ball_pos (x : Euc d) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne

private lemma harmonicSolidOsc_eq (h : Euc d → ℝ) (r : ℝ) :
    harmonicSolidOsc h r = (volume.real (ball (0 : Euc d) r))⁻¹ *
      ∫ x in ball (0 : Euc d) r, (h x - h 0) ^ 2 := by rfl

private lemma harmonicSolidOsc_nonneg (h : Euc d → ℝ) (r : ℝ) :
    0 ≤ harmonicSolidOsc h r := by
  rw [harmonicSolidOsc_eq]
  exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)

private lemma planeEnergy_eq {k n : ℕ} (x : Fin n → Euc d) (r : Fin n → ℝ)
    (J : Finset (Fin n)) (z p : Euc d) (s : ℝ) (w : Fin (d - k) → Euc d) :
    planeEnergy k x r J z s p w = s⁻¹ ^ (k + 2) * ∑ i ∈ J,
      (ball z s).indicator (fun _ ↦ r i ^ k * ‖normalProjCLM w (x i - p)‖ ^ 2) (x i) := by rfl

private lemma exists_rescaled_harmonic_engine (hd : 2 ≤ d)
    {lam α M N₀ C_mod r'_min : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) (hC_mod : 0 < C_mod)
    (hr'_pos : 0 < r'_min) (hr'_le : r'_min ≤ 4) :
    ∃ K Θ₀ C_int8 C_grad C_freq δ_ex r_eng : ℝ,
      1 ≤ K ∧ 1 ≤ Θ₀ ∧ 0 < C_int8 ∧ 0 < C_grad ∧ 0 < C_freq ∧ 0 < δ_ex ∧
      0 < r_eng ∧ r_eng ≤ 1 ∧
      ∀ (A : Euc d → Matrix (Fin d) (Fin d) ℝ) (u : Euc d → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) → IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : Euc d) 4, ∃ y ∈ ball (0 : Euc d) 4, u x ≠ u y) →
        ∀ (z : Euc d) {s : ℝ}, z ∈ ball (0 : Euc d) (3 / 2) → 0 < s → s ≤ r_eng →
          let s₁ : ℝ := (2 : ℝ) ^ (ellipticDyadicShift lam) * s
          let Φinv : Euc d → Euc d := ellipticCoordInv A z s₁
          ∃ H : Euc d → ℝ, HarmonicOnNhd H (ball 0 36) ∧ H 0 = 0 ∧
            (∫ y in ball (0 : Euc d) 4, (H y) ^ 2 = volume.real (ball (0 : Euc d) 4)) ∧
            (∫ y in ball (0 : Euc d) 6, (H y) ^ 2 ≤ K * volume.real (ball (0 : Euc d) 6)) ∧
            (∀ y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s),
              Φinv y ∈ closedBall (0 : Euc d) 2 ∧
              ‖∇ H (Φinv y)‖ ≤ C_grad * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α))) ∧
            ∀ x ∈ ball z s,
              Φinv x ∈ ball (0 : Euc d) 1 ∧
              HarmonicOnNhd (fun w ↦ H (Φinv x + w)) (closedBall 0 34) ∧
              (∫ w in ball (0 : Euc d) 8, (H (Φinv x + w) - H (Φinv x)) ^ 2 ≤ C_int8) ∧
              (∀ r' ∈ Icc r'_min 16, 0 < harmonicSolidOsc (fun w ↦ H (Φinv x + w)) r') ∧
              (harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 16 /
                harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 8 ≤ (4 : ℝ) ^ Θ₀) ∧
              (∀ r' ∈ Icc r'_min 8,
                |freqH H (Φinv x) r' - adaptedFreq A u x (s₁ * r')| ≤
                  C_freq * s ^ (freqErrExp d α + δ_ex)) ∧
              (∃ N_x : ℝ, 1 ≤ N_x ∧ N_x ≤ Θ₀ ∧
                ∫ w in ball (0 : Euc d) 8,
                  (⟪w, ∇ (fun t ↦ H (Φinv x + t)) w⟫_ℝ -
                    N_x * (H (Φinv x + w) - H (Φinv x))) ^ 2 ≤
                  ((4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) *
                    (∫ w in ball (0 : Euc d) 8, (H (Φinv x + w) - H (Φinv x)) ^ 2) *
                    (modFreq C_mod (freqErrExp d α) A u x
                        ((2 : ℝ) ^ (ellipticDyadicShift lam + 3) * s) -
                      modFreq C_mod (freqErrExp d α) A u x
                        ((2 : ℝ) ^ (ellipticDyadicShift lam + 2) * s))) := by
  have _ := hN₀
  have hlam2_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam
  have hlam2_le1 : lam ^ 2 ≤ 1 := by nlinarith only [hlam, hlam1]
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  set kL := ellipticDyadicShift lam; set β₀ := freqErrExp d α
  have hβ₀_pos : 0 < β₀ := freqErrExp_pos d hα0
  set p₁ : ℝ := 2 * α / ((d : ℝ) + 2 * α)
  set q : ℝ := (2 + (d : ℝ) * p₁) / ((d : ℝ) + 2)
  have hq_gt : 2 / ((d : ℝ) + 2) < q := by
    have hdp : 0 < (d : ℝ) * p₁ := mul_pos (by positivity) (by dsimp only [p₁]; positivity)
    dsimp only [q]
    rw [div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
    linarith only [hdp]
  have hα_gt : β₀ < α := by
    have hβ : β₀ = 2 * α / ((d : ℝ) + 2) := rfl
    rw [hβ, div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 2)]
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith only [hα0, hd2]
  set δ_ex : ℝ := min (α - β₀) (α * (q - 2 / ((d : ℝ) + 2)))
  have hδ_ex_pos : 0 < δ_ex :=
    lt_min (by linarith only [hα_gt]) (mul_pos hα0 (by linarith only [hq_gt]))
  have hβδ_le_α : β₀ + δ_ex ≤ α := by
    linarith only [min_le_left (α - β₀) (α * (q - 2 / ((d : ℝ) + 2)))]
  have hβδ_le_αq : β₀ + δ_ex ≤ α * q := by
    have h1 := min_le_right (α - β₀) (α * (q - 2 / ((d : ℝ) + 2)))
    have h2 : β₀ = α * (2 / ((d : ℝ) + 2)) := by
      have hβ : β₀ = 2 * α / ((d : ℝ) + 2) := rfl
      rw [hβ]; ring
    linarith only [h1, h2]
  obtain ⟨C_sch, hC_sch_pos, hsch⟩ :=
    exists_unit_c1alpha_bound (d := d) hd hlam2_pos hlam2_le1 hα0 hα1 (K₀ := 1) zero_le_one
  obtain ⟨C_up, hC_up_pos, hup⟩ :=
    exists_upgraded_harmonic_approx (d := d) hd hlam2_pos hlam2_le1 hα0 hα1
      (r₀ := 6) (r₁ := 7) (R₁ := 9) (R₂ := 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set K_hol : ℝ := (d : ℝ) * lam⁻¹ * (Real.sqrt lam)⁻¹ ^ α * M
  set K_hol2 : ℝ := K_hol * ((4 * (2 : ℝ) ^ kL) ^ α)
  set K_pert : ℝ := 2 * (d : ℝ) * lam⁻¹ * M
  have hK_hol2_nn : 0 ≤ K_hol2 := by positivity
  set vol10 : ℝ := volume.real (ball (0 : Euc d) 10)
  set vol8 : ℝ := volume.real (ball (0 : Euc d) 8)
  set D_40 : ℝ := (10 : ℝ)⁻¹ ^ d * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (4 + 2 * kL)
  set m_r : ℕ := Nat.clog 2 (Nat.ceil (16 / r'_min))
  set D_zx : ℝ := 2 * (Real.sqrt lam)⁻¹ ^ (2 * d) *
    (((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (3 + 2 * kL) + 64 * C_sch ^ 2 * vol10)
  set D_16r : ℝ := (16 / 10 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) + 2 * N₀)) ^ (m_r + 2 * kL)
  set C_Sx : ℝ := Real.sqrt (vol10 * (D_zx * D_16r))
  set C_Sz : ℝ := Real.sqrt (vol10 * D_40)
  set C_eta : ℝ := (2 * C_up * K_hol2 ^ q + K_pert * C_sch) * max C_Sx C_Sz
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := max 1 ((36 / 25 : ℝ) * (8 * C_sch + C_up) ^ 2 * (vol10 * D_40))
  set Θ_raw : ℝ := N₀ + (kL : ℝ) * ((d : ℝ) + 2 * N₀)
  set Θ₀ : ℝ := max 1 (Θ_raw + 1)
  set C_int8 : ℝ := max 1 (vol8 * (36 / 25 : ℝ) * (16 * C_sch + 2 * C_up) ^ 2 * (vol10 * D_40))
  set C_grad : ℝ := max 1 ((1 / 4 : ℝ) * C_up * K_hol2 ^ p₁ * (Real.sqrt (36 / 25) * C_Sz))
  set C_freq : ℝ := max 1 (8 * C_eta / Real.log 2)
  have hβδ_pos : 0 < β₀ + δ_ex := add_pos hβ₀_pos hδ_ex_pos
  have hgap_pos :
      0 < C_mod * ((8 : ℝ) ^ β₀ - (4 : ℝ) ^ β₀) * ((2 : ℝ) ^ kL) ^ β₀ := by
    have h84 : (4 : ℝ) ^ β₀ < (8 : ℝ) ^ β₀ :=
      Real.rpow_lt_rpow (by norm_num) (by norm_num) hβ₀_pos
    exact mul_pos (mul_pos hC_mod (by linarith only [h84])) (by positivity)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := exists_pos_rpow_lt hK_hol2_nn hα0 zero_lt_one
  obtain ⟨r₂, hr₂_pos, hr₂⟩ :=
    exists_pos_rpow_lt (show 0 ≤ K_pert by positivity) hα0 zero_lt_one
  obtain ⟨r₃, hr₃_pos, hr₃⟩ :=
    exists_pos_rpow_lt (show 0 ≤ C_eta by positivity) hβδ_pos (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨r₄, hr₄_pos, hr₄⟩ :=
    exists_pos_rpow_lt (show 0 ≤ C_freq by positivity) hβδ_pos zero_lt_one
  obtain ⟨r₅, hr₅_pos, hr₅⟩ :=
    exists_pos_rpow_lt (show 0 ≤ 2 * C_freq by positivity) hδ_ex_pos hgap_pos
  set m_big : ℕ := max (m_r + 3 * kL + 4) (7 + 3 * kL)
  set r_eng : ℝ := min ((2 : ℝ)⁻¹ ^ m_big) (min (min (min r₁ r₂) (min r₃ r₄)) r₅)
  have hr_eng_pos : 0 < r_eng := lt_min (by positivity)
    (lt_min (lt_min (lt_min hr₁_pos hr₂_pos) (lt_min hr₃_pos hr₄_pos)) hr₅_pos)
  have hr_eng_le1 : r_eng ≤ 1 :=
    (min_le_left _ _).trans (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨K, Θ₀, C_int8, C_grad, C_freq, δ_ex, r_eng, le_max_left _ _, le_max_left _ _,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), hδ_ex_pos, hr_eng_pos, hr_eng_le1, ?_⟩
  intro A u hA hM_hol hsol hdoub hnc z s hz hs hs_le s₁ Φinv
  have hu_cont : ContinuousOn u (ball 0 4) := (isWeakDivFormSolutionOn_iff.mp hsol).2.1.continuousOn
  have hz2 : z ∈ ball (0 : Euc d) 2 := ball_subset_ball (by norm_num) hz
  have hz4 : z ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hz
  obtain ⟨hsym_z, hlow_z, hupp_z⟩ := elliptic_quad_at hA hz4
  have hk_ge : (Real.sqrt lam)⁻¹ ≤ (2 : ℝ) ^ kL := inv_sqrt_le_two_pow_ellipticDyadicShift
  have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ kL := one_le_two_pow_ellipticDyadicShift lam
  have hs_le1 : s ≤ 1 := hs_le.trans hr_eng_le1
  have hs₁_pos : 0 < s₁ := mul_pos (pow_pos zero_lt_two kL) hs
  let s₂ : ℝ := 4 * s₁; have hs₂_pos : 0 < s₂ := mul_pos (by norm_num) hs₁_pos
  have hpow_big : (2 : ℝ) ^ m_big * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hs_le.trans (min_le_left _ _)) (by positivity)).trans_eq
      (by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow])
  have hpow_le1 : ∀ k : ℕ, k ≤ m_big → (2 : ℝ) ^ k * s ≤ 1 := fun k hk ↦
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk) hs.le).trans hpow_big
  have hs₂_pow4 : (2 : ℝ) ^ (4 + 2 * kL) * s₂ ≤ 1 := by
    rw [show (2 : ℝ) ^ (4 + 2 * kL) * s₂ = (2 : ℝ) ^ (6 + 3 * kL) * s by
      dsimp only [s₂, s₁]; rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        show 6 + 3 * kL = 4 + 2 * kL + 2 + kL by omega]; simp only [pow_add]; ring]
    exact hpow_le1 _ (le_trans (by omega) (le_max_right _ _))
  have hinv16 : (Real.sqrt lam)⁻¹ * (16 * s₁) ≤ 1 := by
    calc _ ≤ (2 : ℝ) ^ kL * (16 * ((2 : ℝ) ^ kL * s)) := by gcongr
      _ = (2 : ℝ) ^ (4 + 2 * kL) * s := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, show 4 + 2 * kL = 4 + kL + kL by omega]
          simp only [pow_add]; ring
      _ ≤ 1 := hpow_le1 _ (le_trans (by omega) (le_max_right _ _))
  have hsr_tail := hs_le.trans (min_le_right _ _)
  have hsr14 := hsr_tail.trans (min_le_left _ _)
  have hε₂_eq : K_hol * s₂ ^ α = K_hol2 * s ^ α := by
    dsimp only [K_hol2, s₂, s₁]; rw [← mul_assoc, Real.mul_rpow (by positivity) hs.le]; ring
  have hε₂_le1 : K_hol * s₂ ^ α ≤ 1 := by
    rw [hε₂_eq]; exact (hr₁ s hs (hsr14.trans ((min_le_left _ _).trans (min_le_left _ _)))).le
  have hε₁_le1 : K_hol * s₁ ^ α ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs₁_pos.le (by linarith only [hs₁_pos])
      hα0.le) (by positivity)).trans hε₂_le1
  have hpert_le1 : K_pert * s ^ α ≤ 1 :=
    (hr₂ s hs (hsr14.trans ((min_le_left _ _).trans (min_le_right _ _)))).le
  have hη_le : C_eta * s ^ (β₀ + δ_ex) ≤ 1 / 6 :=
    (hr₃ s hs (hsr14.trans ((min_le_right _ _).trans (min_le_left _ _)))).le
  have hCfreq_s_le1 : C_freq * s ^ (β₀ + δ_ex) ≤ 1 :=
    (hr₄ s hs (hsr14.trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have habs_le : 2 * C_freq * s ^ δ_ex ≤
      C_mod * ((8 : ℝ) ^ β₀ - (4 : ℝ) ^ β₀) * ((2 : ℝ) ^ kL) ^ β₀ :=
    (hr₅ s hs (hsr_tail.trans (min_le_right _ _))).le
  have hmaps10_z : MapsTo (fun y ↦ z + s₂ • ellipticSqrtCLM (A z) y)
      (closedBall 0 10) (ball 0 4) := fun y hy ↦ by
    rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hz2
    have h2k : (2 : ℝ) ^ kL * 16 ≤ (2 : ℝ) ^ (4 + 2 * kL) := by
      rw [pow_add, mul_comm 2 kL, pow_mul]
      nlinarith only [hk1, pow_pos (zero_lt_two (α := ℝ)) kL]
    have hstep : ‖s₂ • ellipticSqrtCLM (A z) y‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs₂_pos]
      calc _ ≤ s₂ * ((Real.sqrt lam)⁻¹ * 10) := mul_le_mul_of_nonneg_left
            ((norm_ellipticSqrtCLM_le_inv_sqrt_mul hsym_z hlam hlow_z hupp_z y).trans
              (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy) (by positivity)))
            hs₂_pos.le
        _ ≤ s₂ * ((2 : ℝ) ^ kL * 16) := by gcongr; norm_num
        _ ≤ s₂ * (2 : ℝ) ^ (4 + 2 * kL) := mul_le_mul_of_nonneg_left h2k hs₂_pos.le
        _ ≤ 1 := by linarith only [hs₂_pow4]
    exact (norm_add_le z _).trans_lt (by linarith only [hz2, hstep])
  let v : Euc d → ℝ := fun y ↦ u (z + s₂ • ellipticSqrtCLM (A z) y)
  have hv_int : IntegrableOn (fun w ↦ (v w - v 0) ^ 2) (ball 0 10) volume :=
    ((((hu_cont.comp (continuousOn_const.add
      ((ellipticSqrtCLM (A z)).continuous.continuousOn.const_smul s₂)) hmaps10_z).sub
      continuousOn_const).pow 2).integrableOn_compact (isCompact_closedBall 0 10)).mono_set
        ball_subset_closedBall
  have hmaps10_z' := hmaps10_z.mono_left ball_subset_closedBall
  have hA_t_ell := isUniformlyEllipticMatrixField_adaptedMatrix hA hz4 hmaps10_z'
  have hA_t_hol := hasHolderMatrixBound_adaptedMatrix hA hz4 hM_hol hs₂_pos hmaps10_z'
  have hv_sol := isWeakDivFormSolutionOn_adapted hsol hA hz4 hs₂_pos isOpen_ball hmaps10_z'
  obtain ⟨-, hC1_v, -, hLinf_v⟩ := hsch (adaptedMatrix A z s₂) v hA_t_ell
    (hA_t_hol.mono_const hε₂_le1) hv_sol hv_int
  obtain ⟨h, hh_harm, hh0, hlinf6, hgrad7⟩ := hup (by positivity) hε₂_le1
    (adaptedMatrix A z s₂) v (adaptedMatrix_zero s₂ hA hz4) hA_t_ell hA_t_hol hv_sol hv_int
  let S : ℝ := Real.sqrt (∫ w in ball (0 : Euc d) 10, (v w - v 0) ^ 2)
  have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
  have hv_osc : ∀ R : ℝ, 0 < R → harmonicSolidOsc v R = adaptedOsc A u z (R * s₂) :=
    fun R hR ↦ by
    have hosc : adaptedOsc A u z (R * s₂) =
        harmonicSolidOsc (fun w ↦ u (z + ellipticSqrtCLM (A z) w)) (R * s₂) := rfl
    rw [show v = fun y ↦ u (z + ellipticSqrtCLM (A z) (s₂ • y)) by ext y; simp [v, map_smul],
      harmonicSolidOsc_comp_smul (fun w ↦ u (z + ellipticSqrtCLM (A z) w)) hs₂_pos hR,
      hosc, mul_comm]
  have hS_sq : S ^ 2 = vol10 * adaptedOsc A u z (10 * s₂) := by
    rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), ← hv_osc 10 (by norm_num),
      harmonicSolidOsc_eq]
    exact (mul_inv_cancel_left₀ (volume_real_ball_pos 0 (by norm_num)).ne' _).symm
  obtain ⟨hosc_z_pos, hdb_z10⟩ := adaptedOsc_pos_and_doubling hA hu_cont hdoub hnc hz2 hs₂_pos
    (by norm_num : (1 : ℝ) ≤ 10) 4 (by norm_num) hs₂_pow4
  have hS_le_z : S ≤ C_Sz * Real.sqrt (adaptedOsc A u z s₂) := by
    have hsq : S ^ 2 ≤ (C_Sz * Real.sqrt (adaptedOsc A u z s₂)) ^ 2 := by
      rw [mul_pow, show C_Sz ^ 2 = vol10 * D_40 from Real.sq_sqrt (by positivity),
        Real.sq_sqrt hosc_z_pos.le, hS_sq]
      exact (mul_le_mul_of_nonneg_left hdb_z10 (by positivity)).trans_eq (by ring)
    nlinarith only [hsq, hS_nn, mul_nonneg (Real.sqrt_nonneg (vol10 * D_40))
      (Real.sqrt_nonneg (adaptedOsc A u z s₂))]
  let H₀ : Euc d → ℝ := fun y ↦ h ((4 : ℝ)⁻¹ • y)
  have hH₀_harm : HarmonicOnNhd H₀ (ball 0 36) := by
    have h1 := (harmonicOnNhd_comp_const_add_smul_iff (0 : Euc d)
      (by norm_num : (4 : ℝ)⁻¹ ≠ 0) (f := h) (s := ball 0 9)).mpr hh_harm
    have h2 : HarmonicOnNhd (fun y : Euc d ↦ h (0 + (4 : ℝ)⁻¹ • y)) (ball 0 36) :=
      h1.mono fun y hy ↦ by
        rw [Set.mem_preimage, zero_add, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]; linarith only [mem_ball_zero_iff.mp hy]
    simpa only [zero_add] using h2
  have hH₀_osc : ∀ R : ℝ, 0 < R → harmonicSolidOsc H₀ R = harmonicSolidOsc h (R / 4) :=
    fun R hR ↦ by
      simpa only [H₀, div_eq_inv_mul] using
        harmonicSolidOsc_comp_smul h (by norm_num : (0 : ℝ) < 4⁻¹) hR
  have hε₂_q_le : (K_hol * s₂ ^ α) ^ q ≤ K_hol2 ^ q * s ^ (β₀ + δ_ex) := by
    rw [hε₂_eq, Real.mul_rpow hK_hol2_nn (Real.rpow_nonneg hs.le α), ← Real.rpow_mul hs.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs hs_le1 hβδ_le_αq) (by positivity)
  have hH₀_4_lo : (1 - C_eta * s ^ (β₀ + δ_ex)) ^ 2 * adaptedOsc A u z s₂ ≤
      harmonicSolidOsc H₀ 4 := by
    rw [hH₀_osc 4 (by norm_num), show (4 : ℝ) / 4 = 1 by norm_num]
    have hv_c : ContinuousOn v (closedBall 0 1) :=
      hu_cont.comp (continuousOn_const.add
        ((ellipticSqrtCLM (A z)).continuous.continuousOn.const_smul s₂))
        (hmaps10_z.mono_left (closedBall_subset_closedBall (by norm_num)))
    have hdiff := sqrt_harmonicSolidOsc_sub_le_of_linf zero_lt_one (by positivity) hh0.symm
      hv_c (hh_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn
      fun w hw ↦ hlinf6 w (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hw))
    rw [hv_osc 1 zero_lt_one, one_mul] at hdiff
    have hle : C_up * K_hol2 ^ q * C_Sz ≤ C_eta := by
      have ha : 0 ≤ C_up * K_hol2 ^ q := by positivity
      have hb : 0 ≤ K_pert * C_sch := by positivity
      exact mul_le_mul (by linarith only [ha, hb]) (le_max_right _ _)
        (by positivity) (by positivity)
    have hE_le : C_up * (K_hol * s₂ ^ α) ^ q * S ≤
        C_eta * s ^ (β₀ + δ_ex) * Real.sqrt (adaptedOsc A u z s₂) := by
      calc _ ≤ C_up * (K_hol2 ^ q * s ^ (β₀ + δ_ex)) *
              (C_Sz * Real.sqrt (adaptedOsc A u z s₂)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hε₂_q_le hC_up_pos.le) hS_le_z hS_nn
              (by positivity)
        _ = (C_up * K_hol2 ^ q * C_Sz) *
              (s ^ (β₀ + δ_ex) * Real.sqrt (adaptedOsc A u z s₂)) := by ring
        _ ≤ C_eta * (s ^ (β₀ + δ_ex) * Real.sqrt (adaptedOsc A u z s₂)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = _ := by ring
    have hbd := (abs_le.mp (hdiff.trans hE_le)).2
    have hp := pow_le_pow_left₀ (mul_nonneg (by linarith only [hη_le]) (Real.sqrt_nonneg _))
      (show (1 - C_eta * s ^ (β₀ + δ_ex)) * Real.sqrt (adaptedOsc A u z s₂) ≤
        Real.sqrt (harmonicSolidOsc h 1) by linarith only [hbd]) 2
    rwa [mul_pow, Real.sq_sqrt hosc_z_pos.le, Real.sq_sqrt (harmonicSolidOsc_nonneg h 1)] at hp
  have hH₀_4_pos : 0 < harmonicSolidOsc H₀ 4 :=
    lt_of_lt_of_le (mul_pos (sq_pos_of_pos (by linarith only [hη_le])) hosc_z_pos) hH₀_4_lo
  let c_norm : ℝ := (Real.sqrt (harmonicSolidOsc H₀ 4))⁻¹
  have hc_norm_pos : 0 < c_norm := inv_pos.mpr (Real.sqrt_pos.mpr hH₀_4_pos)
  have hc_norm_sq : c_norm ^ 2 = (harmonicSolidOsc H₀ 4)⁻¹ := by
    dsimp only [c_norm]; rw [inv_pow, Real.sq_sqrt hH₀_4_pos.le]
  have hc_norm_S_sq : c_norm ^ 2 * S ^ 2 ≤ (36 / 25 : ℝ) * (vol10 * D_40) := by
    have h25 : (25 / 36 : ℝ) * adaptedOsc A u z s₂ ≤ harmonicSolidOsc H₀ 4 :=
      (mul_le_mul_of_nonneg_right (by nlinarith only [hη_le]) hosc_z_pos.le).trans hH₀_4_lo
    have hinv_le : (harmonicSolidOsc H₀ 4)⁻¹ ≤
        (36 / 25 : ℝ) * (adaptedOsc A u z s₂)⁻¹ := by
      have := inv_anti₀ (mul_pos (by norm_num) hosc_z_pos) h25
      rw [mul_inv] at this; norm_num at this; exact this
    have hS_sq_le : S ^ 2 ≤ vol10 * D_40 * adaptedOsc A u z s₂ := by
      rw [hS_sq]; exact (mul_le_mul_of_nonneg_left hdb_z10 (by positivity)).trans_eq (by ring)
    rw [hc_norm_sq]
    exact (mul_le_mul hinv_le hS_sq_le (sq_nonneg _) (by positivity)).trans_eq
      (by field_simp [hosc_z_pos.ne'])
  let H : Euc d → ℝ := fun y ↦ c_norm * (H₀ y - H₀ 0)
  have hH_harm : HarmonicOnNhd H (ball 0 36) :=
    (hH₀_harm.sub (harmonicOnNhd_const _)).const_smul (c := c_norm)
  have hH_0 : H 0 = 0 := by dsimp only [H]; ring
  have hH_int4 : ∫ y in ball (0 : Euc d) 4, (H y) ^ 2 = volume.real (ball (0 : Euc d) 4) := by
    rw [show (fun y ↦ (H y) ^ 2) = fun y ↦ c_norm ^ 2 * (H₀ y - H₀ 0) ^ 2 by
      ext y; dsimp only [H]; ring, integral_const_mul,
      show ∫ y in ball (0 : Euc d) 4, (H₀ y - H₀ 0) ^ 2 =
        volume.real (ball (0 : Euc d) 4) * harmonicSolidOsc H₀ 4 by
          rw [harmonicSolidOsc_eq]
          exact (mul_inv_cancel_left₀ (volume_real_ball_pos 0 (by norm_num)).ne' _).symm,
      hc_norm_sq]; field_simp [hH₀_4_pos.ne']
  have hH₀_pw : ∀ y ∈ closedBall (0 : Euc d) 24,
      |H₀ y - H₀ 0| ≤ (8 * C_sch + C_up) * S := by
    intro y hy
    have hy4 : (4 : ℝ)⁻¹ • y ∈ closedBall (0 : Euc d) 6 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
      linarith only [mem_closedBall_zero_iff.mp hy]
    have h2' : |v ((4 : ℝ)⁻¹ • y) - h ((4 : ℝ)⁻¹ • y)| ≤ C_up * S :=
      (hlinf6 _ hy4).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_one (by positivity) hε₂_le1 (by positivity)) hC_up_pos.le)
        hS_nn).trans_eq (by ring))
    rw [show H₀ y - H₀ 0 =
      (v ((4 : ℝ)⁻¹ • y) - v 0) - (v ((4 : ℝ)⁻¹ • y) - h ((4 : ℝ)⁻¹ • y)) by
        dsimp only [H₀]; rw [smul_zero, hh0]; ring]
    exact (abs_sub _ _).trans ((add_le_add
      (hLinf_v _ (closedBall_subset_closedBall (by norm_num) hy4)) h2').trans_eq (by ring))
  have hH_int6 : ∫ y in ball (0 : Euc d) 6, (H y) ^ 2 ≤
      K * volume.real (ball (0 : Euc d) 6) := by
    have hHint : IntegrableOn (fun y ↦ (H y) ^ 2) (ball 0 6) volume :=
      ((((hH_harm.mono (closedBall_subset_ball (by norm_num))).continuousOn).pow 2)
        |>.integrableOn_compact (isCompact_closedBall 0 6)).mono_set ball_subset_closedBall
    have hmono := setIntegral_mono_on hHint (integrableOn_const (C := K) measure_ball_lt_top.ne)
      measurableSet_ball fun y hy ↦ by
      have h1 := hH₀_pw y (closedBall_subset_closedBall (by norm_num) (ball_subset_closedBall hy))
      rw [show (H y) ^ 2 = c_norm ^ 2 * |H₀ y - H₀ 0| ^ 2 by dsimp only [H]; rw [sq_abs]; ring]
      calc _ ≤ c_norm ^ 2 * ((8 * C_sch + C_up) * S) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
        _ = (8 * C_sch + C_up) ^ 2 * (c_norm ^ 2 * S ^ 2) := by ring
        _ ≤ (8 * C_sch + C_up) ^ 2 * ((36 / 25 : ℝ) * (vol10 * D_40)) :=
            mul_le_mul_of_nonneg_left hc_norm_S_sq (sq_nonneg _)
        _ ≤ K := (le_max_right _ _).trans_eq' (by ring)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono; exact hmono
  have hPhi_norm : ∀ y, ‖Φinv y‖ ≤ s⁻¹ * ‖y - z‖ :=
    fun y ↦ ellipticCoordInv_norm_le hA hlam hz4 hs y
  have hPhi_inv : ∀ y, z + s₁ • ellipticSqrtCLM (A z) (Φinv y) = y :=
    fun y ↦ ellipticCoordInv_apply hA hlam hz4 hs₁_pos.ne' y
  have hcrit_part : ∀ y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s),
      Φinv y ∈ closedBall (0 : Euc d) 2 ∧
      ‖∇ H (Φinv y)‖ ≤ C_grad * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α)) := by
    intro y ⟨hy_crit, hy_ball⟩
    have hyz : ‖y - z‖ < 2 * s := by simpa [mem_ball, dist_eq_norm] using hy_ball
    have hy_cb2 : Φinv y ∈ closedBall (0 : Euc d) 2 := by
      rw [mem_closedBall_zero_iff]
      exact (hPhi_norm y).trans ((mul_le_mul_of_nonneg_left hyz.le (by positivity)).trans_eq
        (by field_simp [hs.ne']))
    refine ⟨hy_cb2, ?_⟩
    let y4 : Euc d := (4 : ℝ)⁻¹ • Φinv y
    have hy4_cb7 : y4 ∈ closedBall (0 : Euc d) 7 := by
      rw [mem_closedBall_zero_iff]; dsimp only [y4]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4⁻¹)]
      linarith only [mem_closedBall_zero_iff.mp hy_cb2]
    have hmap_y4 : z + s₂ • ellipticSqrtCLM (A z) y4 = y := by
      dsimp only [y4, s₂]; rw [map_smul, smul_smul, show 4 * s₁ * 4⁻¹ = s₁ by ring]
      exact hPhi_inv y
    have hgu_y : ∇ u y = 0 := ext_inner_right ℝ fun w ↦ by
      rw [inner_gradient_left, hy_crit.2]; simp
    have hgv_y4 : ∇ v y4 = 0 := by
      have hdu := ((isWeakDivFormSolutionOn_iff.mp hsol).2.1.contDiffAt
        (isOpen_ball.mem_nhds hy_crit.1)).differentiableAt one_ne_zero
      have h1 := gradient_comp_add_smul_symmCLM (f := u) (L := ellipticSqrtCLM (A z))
        (z := z) (y := y4) (s := s₂) (hmap_y4.symm ▸ hdu) (ellipticSqrtCLM_adjoint (A z))
      rw [hmap_y4, hgu_y, map_zero, smul_zero] at h1; exact h1
    have hgh_y4 : ‖∇ h y4‖ ≤ C_up * (K_hol * s₂ ^ α) ^ p₁ * S := by
      have h1 := hgrad7 y4 hy4_cb7; rwa [hgv_y4, zero_sub, norm_neg] at h1
    have hgH₀_y : ∇ H₀ (Φinv y) = (4 : ℝ)⁻¹ • ∇ h y4 :=
      gradient_comp_smul (f := h) (y := Φinv y) (s := (4 : ℝ)⁻¹)
        ((hh_harm y4 (closedBall_subset_ball (by norm_num) hy4_cb7)).1.differentiableAt
          (by norm_num))
    have hgH_y : ∇ H (Φinv y) = (c_norm * (4 : ℝ)⁻¹) • ∇ h y4 := by
      have hH_diff := (hH₀_harm (Φinv y)
        (closedBall_subset_ball (by norm_num) hy_cb2)).1.differentiableAt (by norm_num)
      have hfd : fderiv ℝ H (Φinv y) = c_norm • fderiv ℝ H₀ (Φinv y) := by
        have h1 : HasFDerivAt (fun t ↦ c_norm * (H₀ t - H₀ 0))
            (c_norm • (fderiv ℝ H₀ (Φinv y) - 0)) (Φinv y) :=
          (hH_diff.hasFDerivAt.sub (hasFDerivAt_const _ _)).const_mul c_norm
        simpa only [sub_zero] using h1.fderiv
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_gradient_left, hfd, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        ← inner_gradient_left, hgH₀_y, inner_smul_left, inner_smul_left]; simp [mul_assoc]
    have hc_S : c_norm * S ≤ Real.sqrt (36 / 25) * C_Sz := by
      have hsq : (c_norm * S) ^ 2 ≤ (Real.sqrt (36 / 25) * C_Sz) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 36 / 25),
          show C_Sz ^ 2 = vol10 * D_40 from Real.sq_sqrt (by positivity)]; exact hc_norm_S_sq
      nlinarith only [hsq, mul_nonneg hc_norm_pos.le hS_nn,
        mul_nonneg (Real.sqrt_nonneg (36 / 25)) (Real.sqrt_nonneg (vol10 * D_40))]
    have hεp1 : (K_hol * s₂ ^ α) ^ p₁ =
        K_hol2 ^ p₁ * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α)) := by
      rw [hε₂_eq, Real.mul_rpow hK_hol2_nn (Real.rpow_nonneg hs.le α), ← Real.rpow_mul hs.le]
      dsimp only [p₁]; congr 2; ring
    rw [hgH_y, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc_norm_pos (by norm_num))]
    calc _ ≤ c_norm * 4⁻¹ * (C_up * (K_hol * s₂ ^ α) ^ p₁ * S) :=
          mul_le_mul_of_nonneg_left hgh_y4 (by positivity)
      _ = (1 / 4 : ℝ) * C_up * (K_hol2 ^ p₁ * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α))) *
            (c_norm * S) := by rw [hεp1]; ring
      _ ≤ (1 / 4 : ℝ) * C_up * (K_hol2 ^ p₁ * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α))) *
            (Real.sqrt (36 / 25) * C_Sz) := mul_le_mul_of_nonneg_left hc_S (by positivity)
      _ = ((1 / 4 : ℝ) * C_up * K_hol2 ^ p₁ * (Real.sqrt (36 / 25) * C_Sz)) *
            s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α)) := by ring
      _ ≤ C_grad * s ^ (2 * α ^ 2 / ((d : ℝ) + 2 * α)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  refine ⟨H, hH_harm, hH_0, hH_int4, hH_int6, hcrit_part, ?_⟩
  intro x hx_z
  have hxz_norm : ‖x - z‖ < s := by simpa [mem_ball, dist_eq_norm] using hx_z
  have hx_tilde : Φinv x ∈ ball (0 : Euc d) 1 := by
    rw [mem_ball_zero_iff]
    exact (hPhi_norm x).trans_lt ((mul_lt_mul_of_pos_left hxz_norm (inv_pos.mpr hs)).trans_eq
      (inv_mul_cancel₀ hs.ne'))
  have hHx_harm : HarmonicOnNhd (fun w ↦ H (Φinv x + w)) (closedBall 0 34) := by
    have h1 := (harmonicOnNhd_comp_const_add_smul_iff (Φinv x) one_ne_zero
      (f := H) (s := ball 0 36)).mpr hH_harm
    have h2 : HarmonicOnNhd (fun w : Euc d ↦ H (Φinv x + (1 : ℝ) • w)) (closedBall 0 34) :=
      h1.mono fun w hw ↦ by
        rw [Set.mem_preimage, one_smul, mem_ball_zero_iff]
        exact (norm_add_le (Φinv x) w).trans_lt (by
          linarith only [mem_ball_zero_iff.mp hx_tilde, mem_closedBall_zero_iff.mp hw])
    simpa only [one_smul] using h2
  have hHx_int8 : ∫ w in ball (0 : Euc d) 8, (H (Φinv x + w) - H (Φinv x)) ^ 2 ≤ C_int8 := by
    have hint : IntegrableOn (fun w ↦ (H (Φinv x + w) - H (Φinv x)) ^ 2) (ball 0 8) volume :=
      ((((hHx_harm.mono (closedBall_subset_closedBall (by norm_num))).continuousOn.sub
        continuousOn_const).pow 2).integrableOn_compact (isCompact_closedBall 0 8)).mono_set
          ball_subset_closedBall
    let B8 : ℝ := (36 / 25 : ℝ) * (16 * C_sch + 2 * C_up) ^ 2 * (vol10 * D_40)
    have hmono := setIntegral_mono_on hint (integrableOn_const (C := B8) measure_ball_lt_top.ne)
      measurableSet_ball fun w hw ↦ by
      have hx1 : ‖Φinv x‖ < 1 := mem_ball_zero_iff.mp hx_tilde
      have hw8 : ‖w‖ < 8 := mem_ball_zero_iff.mp hw
      have hdiff : |H₀ (Φinv x + w) - H₀ (Φinv x)| ≤ (16 * C_sch + 2 * C_up) * S := by
        rw [show H₀ (Φinv x + w) - H₀ (Φinv x) =
          (H₀ (Φinv x + w) - H₀ 0) - (H₀ (Φinv x) - H₀ 0) by ring]
        exact (abs_sub _ _).trans ((add_le_add (hH₀_pw _ (by
          rw [mem_closedBall_zero_iff]
          exact (norm_add_le _ _).trans (by linarith only [hx1, hw8])))
          (hH₀_pw _ (by rw [mem_closedBall_zero_iff]; linarith only [hx1]))).trans_eq (by ring))
      rw [show (H (Φinv x + w) - H (Φinv x)) ^ 2 =
        c_norm ^ 2 * |H₀ (Φinv x + w) - H₀ (Φinv x)| ^ 2 by dsimp only [H]; rw [sq_abs]; ring]
      calc _ ≤ c_norm ^ 2 * ((16 * C_sch + 2 * C_up) * S) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
        _ = (16 * C_sch + 2 * C_up) ^ 2 * (c_norm ^ 2 * S ^ 2) := by ring
        _ ≤ (16 * C_sch + 2 * C_up) ^ 2 * ((36 / 25 : ℝ) * (vol10 * D_40)) :=
            mul_le_mul_of_nonneg_left hc_norm_S_sq (sq_nonneg _)
        _ = B8 := by dsimp only [B8]; ring
    rw [setIntegral_const, smul_eq_mul] at hmono
    exact hmono.trans ((le_max_right _ _).trans_eq' (by dsimp only [B8]; ring))
  have hx2 : x ∈ ball (0 : Euc d) 2 := by
    rw [mem_ball_zero_iff]; rw [mem_ball_zero_iff] at hz
    have h1 := hpow_le1 1 (by omega); rw [pow_one] at h1
    have htri : ‖x‖ ≤ ‖x - z‖ + ‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le (x - z) z
    linarith only [htri, hxz_norm, hz, h1]
  have hlog_r' : ∀ r' ∈ Icc r'_min 16, 0 < adaptedOsc A u x (s₁ * r') ∧
      0 < harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) r' ∧
      |Real.log (harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) r' /
        adaptedOsc A u x (s₁ * r'))| ≤ 8 * (C_eta * s ^ (β₀ + δ_ex)) := by
    intro r' hr'
    obtain ⟨hosc_x_pos, hS_bound_sq⟩ := sqrt_S_le_mul_sqrt_adaptedOsc hlam hlam1 hr'_pos
      hA hM_hol hsol hdoub hnc
      (fun B w hBe hBh hBs hBi ↦ (hsch B w hBe hBh hBs hBi).2.2.2)
      hs hr' hz hx_z hε₁_le1 hpow_big
    have hS_le_x : S ≤ C_Sx * Real.sqrt (adaptedOsc A u x (s₁ * r')) := by
      have hsq : S ^ 2 ≤ (C_Sx * Real.sqrt (adaptedOsc A u x (s₁ * r'))) ^ 2 := by
        rw [mul_pow, show C_Sx ^ 2 = vol10 * (D_zx * D_16r) from Real.sq_sqrt (by positivity),
          Real.sq_sqrt hosc_x_pos.le, hS_sq, show 10 * s₂ = 40 * s₁ by dsimp only [s₂]; ring]
        exact hS_bound_sq
      nlinarith only [hsq, hS_nn, mul_nonneg (Real.sqrt_nonneg (vol10 * (D_zx * D_16r)))
        (Real.sqrt_nonneg (adaptedOsc A u x (s₁ * r')))]
    have herr_bd : (2 * C_up * (K_hol * s₂ ^ α) ^ q + K_pert * C_sch * s ^ α) * S ≤
        (C_eta * s ^ (β₀ + δ_ex)) * Real.sqrt (adaptedOsc A u x (s₁ * r')) := by
      have h1 : 2 * C_up * (K_hol * s₂ ^ α) ^ q + K_pert * C_sch * s ^ α ≤
          (2 * C_up * K_hol2 ^ q + K_pert * C_sch) * s ^ (β₀ + δ_ex) := by
        have hq1 := mul_le_mul_of_nonneg_left hε₂_q_le (by positivity : 0 ≤ 2 * C_up)
        have ha1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hs hs_le1 hβδ_le_α)
          (by positivity : 0 ≤ K_pert * C_sch); linarith only [hq1, ha1]
      have h2 : (2 * C_up * K_hol2 ^ q + K_pert * C_sch) * C_Sx ≤ C_eta :=
        mul_le_mul_of_nonneg_left (le_max_left C_Sx C_Sz) (by positivity)
      calc _ ≤ ((2 * C_up * K_hol2 ^ q + K_pert * C_sch) * s ^ (β₀ + δ_ex)) *
              (C_Sx * Real.sqrt (adaptedOsc A u x (s₁ * r'))) :=
            mul_le_mul h1 hS_le_x hS_nn (by positivity)
        _ = ((2 * C_up * K_hol2 ^ q + K_pert * C_sch) * C_Sx) *
              (s ^ (β₀ + δ_ex) * Real.sqrt (adaptedOsc A u x (s₁ * r'))) := by ring
        _ ≤ C_eta * (s ^ (β₀ + δ_ex) * Real.sqrt (adaptedOsc A u x (s₁ * r'))) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    obtain ⟨hpos_H0, hlog_H0⟩ := harmonic_log_ratio_close_of_approx hlam hα0 hM hC_sch_pos
      hC_up_pos hS_nn (by positivity) (by positivity) (by positivity) hη_le hA hM_hol hu_cont hs
      hs₁_pos (lt_of_lt_of_le hr'_pos hr'.1) hr'.2 hz4 hx2 hxz_norm hx_tilde (hPhi_inv x) hinv16
      rfl hpert_le1 (fun _ ↦ rfl) hv_sol hC1_v hlinf6 (fun _ ↦ rfl) hH₀_harm
      (fun w hw ↦ by
        rw [mem_ball_zero_iff]
        linarith only [norm_add_le (Φinv x) w, mem_ball_zero_iff.mp hx_tilde,
          (mem_closedBall_zero_iff.mp hw).trans hr'.2])
      hosc_x_pos herr_bd
    exact ⟨hosc_x_pos, hpos_H0, hlog_H0⟩
  have hosc_H_scale : ∀ r' : ℝ, harmonicSolidOsc (fun w ↦ H (Φinv x + w)) r' =
      c_norm ^ 2 * harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) r' := fun r' ↦
    harmonicSolidOsc_const_mul_sub_const (fun w ↦ H₀ (Φinv x + w)) c_norm (H₀ 0) r'
  have hpos_r' : ∀ r' ∈ Icc r'_min 16, 0 < harmonicSolidOsc (fun w ↦ H (Φinv x + w)) r' :=
    fun r' hr' ↦ by
      rw [hosc_H_scale r']; exact mul_pos (sq_pos_of_pos hc_norm_pos) (hlog_r' r' hr').2.1
  have hfreq_close : ∀ r' ∈ Icc r'_min 8,
      |freqH H (Φinv x) r' - adaptedFreq A u x (s₁ * r')| ≤ C_freq * s ^ (β₀ + δ_ex) := by
    intro r' hr'
    obtain ⟨ha1, hb1, hl1⟩ := hlog_r' r' ⟨hr'.1, hr'.2.trans (by norm_num)⟩
    obtain ⟨ha2, hb2, hl2⟩ := hlog_r' (2 * r') ⟨by linarith only [hr'.1, hr'_pos],
      by linarith only [hr'.2]⟩
    have hfr : adaptedFreq A u x (s₁ * r') =
        Real.log (adaptedOsc A u x (2 * (s₁ * r')) / adaptedOsc A u x (s₁ * r')) /
          (2 * Real.log 2) := rfl
    dsimp only [freqH]
    rw [hosc_H_scale (2 * r'), hosc_H_scale r',
      mul_div_mul_left _ _ (sq_pos_of_pos hc_norm_pos).ne', hfr,
      show 2 * (s₁ * r') = s₁ * (2 * r') by ring, ← sub_div, abs_div,
      abs_of_pos (by positivity : 0 < 2 * Real.log 2), div_le_iff₀ (by positivity),
      show Real.log (harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) (2 * r') /
          harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) r') -
        Real.log (adaptedOsc A u x (s₁ * (2 * r')) / adaptedOsc A u x (s₁ * r')) =
        Real.log (harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) (2 * r') /
          adaptedOsc A u x (s₁ * (2 * r'))) -
        Real.log (harmonicSolidOsc (fun w ↦ H₀ (Φinv x + w)) r' /
          adaptedOsc A u x (s₁ * r')) by
          rw [Real.log_div hb2.ne' hb1.ne', Real.log_div ha2.ne' ha1.ne',
            Real.log_div hb2.ne' ha2.ne', Real.log_div hb1.ne' ha1.ne']; ring]
    have h1 := (abs_sub _ _).trans (add_le_add hl2 hl1)
    have h2 : 8 * (C_eta * s ^ (β₀ + δ_ex)) + 8 * (C_eta * s ^ (β₀ + δ_ex)) =
        (8 * C_eta / Real.log 2) * (s ^ (β₀ + δ_ex) * (2 * Real.log 2)) := by
      field_simp [hlog2_pos.ne']; ring
    have h3 : (8 * C_eta / Real.log 2) * (s ^ (β₀ + δ_ex) * (2 * Real.log 2)) ≤
        C_freq * (s ^ (β₀ + δ_ex) * (2 * Real.log 2)) :=
      mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (8 * C_eta / Real.log 2))
        (mul_nonneg (Real.rpow_nonneg hs.le (β₀ + δ_ex)) (by positivity))
    linarith only [h1, h2, h3]
  have hfreq_8_16 : harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 16 /
      harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 8 ≤ (4 : ℝ) ^ Θ₀ := by
    have hcl := (abs_le.mp (hfreq_close 8 ⟨hr'_le.trans (by norm_num), le_rfl⟩)).2
    dsimp only [freqH] at hcl; rw [show (2 : ℝ) * 8 = 16 by norm_num] at hcl
    have hraw8 : adaptedFreq A u x (s₁ * 8) ≤ Θ_raw :=
      adaptedFreq_le_raw_bound hA hu_cont hdoub hnc hx2 (by positivity) (by
        rw [show (2 : ℝ) ^ (1 + 2 * kL) * (s₁ * 8) = (2 : ℝ) ^ (4 + 3 * kL) * s by
          dsimp only [s₁]; rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num,
            show 4 + 3 * kL = 1 + 2 * kL + 3 + kL by omega]; simp only [pow_add]; ring]
        exact hpow_le1 _ (le_trans (by omega) (le_max_right _ _)))
    have hlog_le : Real.log (harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 16 /
        harmonicSolidOsc (fun w ↦ H (Φinv x + w)) 8) ≤ Θ₀ * (2 * Real.log 2) :=
      (div_le_iff₀ (by positivity : 0 < 2 * Real.log 2)).mp (by
        have hΘ : Θ_raw + 1 ≤ Θ₀ := le_max_right _ _
        linarith only [hcl, hraw8, hCfreq_s_le1, hΘ])
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos (hpos_r' 16 ⟨hr'_le.trans (by norm_num), le_rfl⟩)
      (hpos_r' 8 ⟨hr'_le.trans (by norm_num), by norm_num⟩))] at hexp
    refine hexp.trans_eq ?_
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4),
      show Real.log (4 : ℝ) = 2 * Real.log 2 by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num]; ring_nf
  have hpinch_x := harmonic_pinching_of_freq_close hd hα0 hs hr'_le (by norm_num : (16 : ℝ) < 34)
    hHx_harm hpos_r' hfreq_8_16 hfreq_close habs_le
  exact ⟨hx_tilde, hHx_harm, hHx_int8, hpos_r', hfreq_8_16, hfreq_close, hpinch_x⟩

end PrivateEngine

public section

/-- Elliptic Jones `β²`-number bound by modified frequency pinching: for a nonconstant weak
divergence-form solution with `C^α` uniformly elliptic coefficients and normalized `L²` doubling,
the `(d - 2)`-dimensional Jones `β²`-number of critical-point measures on `B(z, s)` is controlled
by the summed modified frequency drop between scales `2^(kL + 2) * s` and `2^(kL + 3) * s`. -/
public theorem exists_elliptic_jonesBetaSq_le {d : ℕ} (hd : 2 ≤ d)
    {lam α M N₀ C_mod : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) (hC_mod : 0 < C_mod) :
    ∃ C_β r_0 : ℝ, 0 < C_β ∧ 0 < r_0 ∧ r_0 ≤ 1 ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u p ≠ u q) →
        ∀ {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (r : Fin n → ℝ)
          (J : Finset (Fin n)) (z : EuclideanSpace ℝ (Fin d)) {s : ℝ},
          z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2) → 0 < s → s ≤ r_0 →
          (∀ i ∈ J, 0 ≤ r i) →
          (∀ i ∈ J, x i ∈ ball z s → x i ∈ ellipticCriticalSet u (ball 0 4)) →
          jonesBetaSq (d - 2) x r J z s ≤
            C_β * s⁻¹ ^ (d - 2) * ∑ i ∈ J, (ball z s).indicator
              (fun _ ↦ r i ^ (d - 2) *
                (modFreq C_mod (freqErrExp d α) A u (x i)
                    ((2 : ℝ) ^ (ellipticDyadicShift lam + 3) * s) -
                  modFreq C_mod (freqErrExp d α) A u (x i)
                    ((2 : ℝ) ^ (ellipticDyadicShift lam + 2) * s)))
              (x i) := by
  classical
  set kL := ellipticDyadicShift lam
  obtain ⟨K, Θ₀, C_int8, C_grad, _, _, r_eng, hK1, _, _, hC_grad, _, _,
    hr_eng_pos, hr_eng_le1, heng⟩ := exists_rescaled_harmonic_engine (d := d) hd hlam hlam1
    hα0 hα1 hM hN₀ hC_mod (r'_min := 4) (by norm_num) le_rfl
  obtain ⟨C_h, η_h, hC_h_pos, hη_h_pos, hbeta_h⟩ :=
    exists_harmonic_jonesBetaSq_le (d := d) hd hK1
  obtain ⟨r_grad, hr_grad_pos, hr_grad⟩ := exists_pos_rpow_lt hC_grad.le
    (show 0 < 2 * α ^ 2 / ((d : ℝ) + 2 * α) by positivity) hη_h_pos
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c_pin : ℝ := (4 : ℝ) ^ Θ₀ / (2 * Real.log 2) * C_int8
  let C_β : ℝ := ((2 : ℝ) ^ kL) ^ 2 * lam⁻¹ * C_h * c_pin
  let r_0 : ℝ := min r_eng r_grad
  refine ⟨C_β, r_0, by positivity, lt_min hr_eng_pos hr_grad_pos,
    (min_le_left _ _).trans hr_eng_le1, ?_⟩
  intro A u hA hM_hol hsol hdoub hnc n x r J z s hz hs hs_le hr hcrit
  let ΔM : Fin n → ℝ := fun i ↦
    modFreq C_mod (freqErrExp d α) A u (x i) ((2 : ℝ) ^ (kL + 3) * s) -
      modFreq C_mod (freqErrExp d α) A u (x i) ((2 : ℝ) ^ (kL + 2) * s)
  let I : Finset (Fin n) := J.filter (fun i ↦ x i ∈ ball z s)
  have hI_ind : ∀ (f : Fin n → ℝ),
      ∑ i ∈ J, (ball z s).indicator (fun _ ↦ f i) (x i) = ∑ i ∈ I, f i := fun f ↦ by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : x i ∈ ball z s <;> simp [hi]
  change jonesBetaSq (d - 2) x r J z s ≤
    C_β * s⁻¹ ^ (d - 2) *
      ∑ i ∈ J, (ball z s).indicator (fun _ ↦ r i ^ (d - 2) * ΔM i) (x i)
  by_cases hI_emp : I = ∅
  · let w₀ : Fin (d - (d - 2)) → Euc d :=
      fun a ↦ EuclideanSpace.basisFun (Fin d) ℝ ⟨a.val, by omega⟩
    have hw₀ : Orthonormal ℝ w₀ :=
      (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.comp
        (fun a : Fin (d - (d - 2)) ↦ (⟨a.val, by omega⟩ : Fin d))
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hpe0 : planeEnergy (d - 2) x r J z s z w₀ = 0 := by
      rw [planeEnergy_eq, hI_ind, hI_emp, Finset.sum_empty, mul_zero]
    rw [hI_ind, hI_emp, Finset.sum_empty, mul_zero, ← hpe0]
    exact jonesBetaSq_le_planeEnergy hs.le hr hw₀
  · obtain ⟨i₀, hi₀I⟩ := Finset.ne_empty_iff_nonempty.mp hI_emp
    have hi₀J : i₀ ∈ J := (Finset.mem_filter.mp hi₀I).1
    have hi₀B : x i₀ ∈ ball z s := (Finset.mem_filter.mp hi₀I).2
    let s₁ : ℝ := (2 : ℝ) ^ kL * s
    have hs₁_pos : 0 < s₁ := mul_pos (pow_pos zero_lt_two kL) hs
    let Φinv : Euc d → Euc d := ellipticCoordInv A z s₁
    obtain ⟨H, hH_harm, hH_0, hH_int4, hH_int6, hH_crit, hH_pt⟩ :=
      heng A u hA hM_hol hsol hdoub hnc z hz hs (hs_le.trans (min_le_left _ _))
    have hgrad_i₀ : ∃ x_star ∈ closedBall (0 : Euc d) 1, ‖∇ H x_star‖ ≤ η_h := by
      refine ⟨Φinv (x i₀), ball_subset_closedBall (hH_pt (x i₀) hi₀B).1, ?_⟩
      exact (hH_crit (x i₀) ⟨hcrit i₀ hi₀J hi₀B,
        ball_subset_ball (by linarith only [hs]) hi₀B⟩).2.trans
        (hr_grad s hs (hs_le.trans (min_le_right _ _))).le
    let x_t : Fin n → Euc d := fun i ↦ Φinv (x i)
    have hΛ_ex : ∀ i ∈ I, ∃ N_i : ℝ,
        ∫ y in ball (0 : Euc d) 4 \ closedBall 0 2,
          (⟪y - x_t i, ∇ H y⟫_ℝ - N_i * (H y - H (x_t i))) ^ 2 ≤ c_pin * ΔM i := by
      intro i hi
      obtain ⟨hx_b1, _, hHint8, hpos_i, _, _, ⟨N_i, _, _, hNint⟩⟩ :=
        hH_pt (x i) (Finset.mem_filter.mp hi).2
      refine ⟨N_i, ?_⟩
      have hsub : ball (0 : Euc d) 4 \ closedBall 0 2 ⊆ ball (x_t i) 8 := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm]
        linarith only [norm_sub_le y (x_t i), mem_ball_zero_iff.mp hy.1, mem_ball_zero_iff.mp hx_b1]
      have hΔ_nn : 0 ≤ ΔM i := by
        have hI_nn : 0 ≤ ∫ w in ball (0 : Euc d) 8,
            (⟪w, ∇ (fun t ↦ H (x_t i + t)) w⟫_ℝ -
              N_i * (H (x_t i + w) - H (x_t i))) ^ 2 :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hI8_pos : 0 < ∫ w in ball (0 : Euc d) 8, (H (x_t i + w) - H (x_t i)) ^ 2 := by
          have h8 := hpos_i 8 (by norm_num); rw [harmonicSolidOsc_eq, add_zero] at h8
          exact (mul_pos_iff_of_pos_left
            (inv_pos.mpr (volume_real_ball_pos (0 : Euc d) (by norm_num)))).mp h8
        by_contra hlt; push Not at hlt
        nlinarith only [hI_nn, hNint, mul_neg_of_pos_of_neg
          (mul_pos (by positivity : 0 < (4 : ℝ) ^ Θ₀ / (2 * Real.log 2)) hI8_pos) hlt]
      have hsub36 : closedBall (x_t i) 8 ⊆ ball (0 : Euc d) 36 := fun y hy ↦ by
        rw [mem_ball_zero_iff]
        have htri : ‖y‖ ≤ ‖y - x_t i‖ + ‖x_t i‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - x_t i) (x_t i)
        linarith only [htri, mem_closedBall_iff_norm.mp hy, mem_ball_zero_iff.mp hx_b1]
      refine (shifted_homogeneity_integral_le isOpen_ball hH_harm hsub36 hsub).trans
        (hNint.trans ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hHint8
          (by positivity : 0 ≤ (4 : ℝ) ^ Θ₀ / (2 * Real.log 2))) hΔ_nn
    let Λ : Fin n → ℝ := fun i ↦ if hi : i ∈ I then Classical.choose (hΛ_ex i hi) else 0
    have hbeta_t := hbeta_h H (hH_harm.mono (closedBall_subset_ball (by norm_num))) hH_0
      hH_int4 hH_int6 hgrad_i₀ x_t r I Λ (fun i hi ↦ hr i (Finset.mem_filter.mp hi).1)
      (fun i hi ↦ (hH_pt (x i) (Finset.mem_filter.mp hi).2).1)
    obtain ⟨p_t, w_t, hw_t, _, hmin_t⟩ := exists_minimizing_plane (d := d) (k := d - 2)
      (by omega) zero_lt_one (fun i hi ↦ hr i (Finset.mem_filter.mp hi).1) (x := x_t) (J := I)
      (z := 0)
    have hz4 : z ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hz
    obtain ⟨w, hw_orth, _, hnorm_le⟩ :=
      exists_pushforward_normalFrame_at hA hz4 (by omega) w_t hw_t
    let p : Euc d := z + s₁ • ellipticSqrtCLM (A z) p_t
    have hpe_le : planeEnergy (d - 2) x r J z s p w ≤
        s⁻¹ ^ (d - 2) * (((2 : ℝ) ^ kL) ^ 2 * lam⁻¹) *
          planeEnergy (d - 2) x_t r I 0 1 p_t w_t := by
      rw [planeEnergy_eq, planeEnergy_eq, hI_ind, inv_one, one_pow, one_mul, pow_add, mul_assoc,
        show ∑ i ∈ I, (ball (0 : Euc d) 1).indicator
          (fun _ ↦ r i ^ (d - 2) * ‖normalProjCLM w_t (x_t i - p_t)‖ ^ 2) (x_t i) =
          ∑ i ∈ I, r i ^ (d - 2) * ‖normalProjCLM w_t (x_t i - p_t)‖ ^ 2 by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Set.indicator_of_mem (hH_pt (x i) (Finset.mem_filter.mp hi).2).1]]
      rw [mul_assoc (s⁻¹ ^ (d - 2))]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr hs.le) _)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hsub_i : x i - p = s₁ • ellipticSqrtCLM (A z) (x_t i - p_t) := by
        calc x i - p = (z + s₁ • ellipticSqrtCLM (A z) (x_t i)) -
              (z + s₁ • ellipticSqrtCLM (A z) p_t) := by
              dsimp only [p, x_t, Φinv]; rw [ellipticCoordInv_apply hA hlam hz4 hs₁_pos.ne']
          _ = s₁ • ellipticSqrtCLM (A z) (x_t i - p_t) := by rw [map_sub, smul_sub]; abel
      have hn : ‖normalProjCLM w (x i - p)‖ ^ 2 ≤
          s₁ ^ 2 * lam⁻¹ * ‖normalProjCLM w_t (x_t i - p_t)‖ ^ 2 := by
        rw [hsub_i, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁_pos, mul_pow]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) (hnorm_le (x_t i - p_t)) 2
        rw [mul_pow, inv_pow, Real.sq_sqrt hlam.le] at h1
        exact (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq (by ring)
      have hs1_eq : s⁻¹ ^ 2 * (s₁ ^ 2 * lam⁻¹) = ((2 : ℝ) ^ kL) ^ 2 * lam⁻¹ := by
        dsimp only [s₁]; field_simp [hs.ne']
      have hr_nn : 0 ≤ r i ^ (d - 2) := pow_nonneg (hr i (Finset.mem_filter.mp hi).1) _
      calc s⁻¹ ^ 2 * (r i ^ (d - 2) * ‖normalProjCLM w (x i - p)‖ ^ 2)
          ≤ s⁻¹ ^ 2 * (r i ^ (d - 2) *
              (s₁ ^ 2 * lam⁻¹ * ‖normalProjCLM w_t (x_t i - p_t)‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hr_nn) (by positivity)
        _ = (s⁻¹ ^ 2 * (s₁ ^ 2 * lam⁻¹)) *
              (r i ^ (d - 2) * ‖normalProjCLM w_t (x_t i - p_t)‖ ^ 2) := by ring
        _ = _ := by rw [hs1_eq]
    have hsum_le : ∑ i ∈ I, r i ^ (d - 2) * ∫ y in ball (0 : Euc d) 4 \ closedBall 0 2,
          (⟪y - x_t i, ∇ H y⟫_ℝ - Λ i * (H y - H (x_t i))) ^ 2 ≤
        c_pin * ∑ i ∈ I, r i ^ (d - 2) * ΔM i := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hΛi : Λ i = Classical.choose (hΛ_ex i hi) := by simp only [Λ, hi, ↓reduceDIte]
      rw [hΛi]
      exact (mul_le_mul_of_nonneg_left (Classical.choose_spec (hΛ_ex i hi))
        (pow_nonneg (hr i (Finset.mem_filter.mp hi).1) _)).trans_eq (by ring)
    rw [hI_ind]
    calc jonesBetaSq (d - 2) x r J z s
        ≤ planeEnergy (d - 2) x r J z s p w := jonesBetaSq_le_planeEnergy hs.le hr hw_orth
      _ ≤ s⁻¹ ^ (d - 2) * (((2 : ℝ) ^ kL) ^ 2 * lam⁻¹) *
            planeEnergy (d - 2) x_t r I 0 1 p_t w_t := hpe_le
      _ = s⁻¹ ^ (d - 2) * (((2 : ℝ) ^ kL) ^ 2 * lam⁻¹) *
            jonesBetaSq (d - 2) x_t r I 0 1 := by rw [hmin_t]
      _ ≤ s⁻¹ ^ (d - 2) * (((2 : ℝ) ^ kL) ^ 2 * lam⁻¹) *
            (C_h * (c_pin * ∑ i ∈ I, r i ^ (d - 2) * ΔM i)) :=
            mul_le_mul_of_nonneg_left (hbeta_t.trans
              (mul_le_mul_of_nonneg_left hsum_le hC_h_pos.le)) (by positivity)
      _ = C_β * s⁻¹ ^ (d - 2) * ∑ i ∈ I, r i ^ (d - 2) * ΔM i := by dsimp only [C_β]; ring

/-- Elliptic off-plane critical-set exclusion and frequency stability: if `d - 1` quantitatively
linearly independent points in `B(z, s)` have small modified frequency pinching, then the critical
set in `B(z, 2s)` lies in an `εs`-tubular neighborhood of their `(d - 2)`-plane and every critical
point in `B(z, s)` has modified frequency at scale `ρs` within `ε` of the base modified frequency
at scale `2^(kL + 2) * s`. -/
public theorem exists_elliptic_offPlane_and_freq_close {d : ℕ} (hd : 2 ≤ d)
    {lam α M N₀ C_mod γ ρ ε : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1)
    (hα0 : 0 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hN₀ : 0 ≤ N₀) (hC_mod : 0 < C_mod)
    (hγ : 0 < γ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hε : 0 < ε) :
    ∃ δ r_0 : ℝ, 0 < δ ∧ 0 < r_0 ∧ r_0 ≤ 1 ∧
      ∀ (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
        (u : EuclideanSpace ℝ (Fin d) → ℝ),
        IsUniformlyEllipticMatrixField lam A (ball 0 4) →
        HasHolderMatrixBound α M A (ball 0 4) →
        IsWeakDivFormSolutionOn A u (ball 0 4) →
        HasNormalizedBallL2DoublingOn u 0 1 N₀ →
        (∃ x ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4,
          ∃ y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) 4, u x ≠ u y) →
        ∀ (z : EuclideanSpace ℝ (Fin d)) {s : ℝ}
          (p : Fin (d - 1) → EuclideanSpace ℝ (Fin d)),
          z ∈ ball (0 : EuclideanSpace ℝ (Fin d)) (3 / 2) → 0 < s → s ≤ r_0 →
          (∀ i, p i ∈ ball z s) →
          (∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
            γ * s ≤ ‖(p ⟨j.val + 1, by omega⟩ - p ⟨0, by omega⟩) -
              ∑ l : Fin j.val, c l • (p ⟨l.val + 1, by omega⟩ - p ⟨0, by omega⟩)‖) →
          (∀ i,
            modFreq C_mod (freqErrExp d α) A u (p i)
                ((2 : ℝ) ^ (ellipticDyadicShift lam + 3) * s) -
              modFreq C_mod (freqErrExp d α) A u (p i)
                ((2 : ℝ) ^ (ellipticDyadicShift lam + 2) * s) ≤ δ) →
          ∃ w : Fin (d - (d - 2)) → EuclideanSpace ℝ (Fin d),
            Orthonormal ℝ w ∧
            (∀ j : Fin (d - 2),
              normalProjCLM w (p ⟨j.val + 1, by omega⟩ - p ⟨0, by omega⟩) = 0) ∧
            (∀ y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s),
              ‖normalProjCLM w (y - p ⟨0, by omega⟩)‖ ≤ ε * s) ∧
            (∀ y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z s,
              |modFreq C_mod (freqErrExp d α) A u y (ρ * s) -
                modFreq C_mod (freqErrExp d α) A u (p ⟨0, by omega⟩)
                  ((2 : ℝ) ^ (ellipticDyadicShift lam + 2) * s)| ≤ ε) := by
  classical
  set kL := ellipticDyadicShift lam; set β₀ := freqErrExp d α
  have hβ₀_pos : 0 < β₀ := freqErrExp_pos d hα0
  have hsq_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk1 : (1 : ℝ) ≤ (2 : ℝ) ^ kL := one_le_two_pow_ellipticDyadicShift lam
  let ρ_h : ℝ := ρ / (2 : ℝ) ^ kL
  have hρ_h_pos : 0 < ρ_h := div_pos hρ (by positivity)
  have hρ_h_le1 : ρ_h ≤ 1 := (div_le_one (by positivity)).mpr (hρ1.trans hk1)
  obtain ⟨K, Θ₀, C_int8, C_grad, C_freq, δ_ex, r_eng, hK1, _, _, hC_grad, hC_freq,
    hδ_ex_pos, hr_eng_pos, hr_eng_le1, heng⟩ := exists_rescaled_harmonic_engine (d := d) hd hlam
    hlam1 hα0 hα1 hM hN₀ hC_mod hρ_h_pos (hρ_h_le1.trans (by norm_num))
  let γ_h : ℝ := γ * Real.sqrt lam / (2 : ℝ) ^ kL
  let ε_h : ℝ :=
    min (ε * Real.sqrt lam / (2 : ℝ) ^ kL) (min (2 * Real.log 2 * (ε / 4)) (1 / 2))
  have hε_h_pos : 0 < ε_h := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  obtain ⟨δ_h, η_h, _, hη_h_pos, hcomp⟩ := exists_harmonic_offPlane_grad_pos_and_freq_close
    (d := d) hd hK1 (by positivity : 0 < γ_h) hρ_h_pos hρ_h_le1 hε_h_pos
  let c_Θ : ℝ := (4 : ℝ) ^ Θ₀ / (2 * Real.log 2)
  have hc_Θ_pos : 0 < c_Θ := by positivity
  let t_hom : ℝ := (ε / 8) / c_Θ
  have ht_hom_pos : 0 < t_hom := div_pos (by positivity) hc_Θ_pos
  let c_Δ : ℝ := c_Θ * ((4 : ℝ) ^ Θ₀ / (8 * Real.log 2 * t_hom))
  let δ : ℝ := min (δ_h / (c_Θ * C_int8)) ((ε / 8) / c_Δ)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  obtain ⟨r_grad, hr_grad_pos, hr_grad⟩ := exists_pos_rpow_lt hC_grad.le
    (show 0 < 2 * α ^ 2 / ((d : ℝ) + 2 * α) by positivity) hη_h_pos
  obtain ⟨r_err1, hr_err1_pos, hr_err1⟩ :=
    exists_pos_rpow_lt hC_freq.le (add_pos hβ₀_pos hδ_ex_pos) (show 0 < ε / 8 by positivity)
  obtain ⟨r_err2, hr_err2_pos, hr_err2⟩ :=
    exists_pos_rpow_lt (show 0 ≤ C_mod * (4 * (2 : ℝ) ^ kL) ^ β₀ by positivity) hβ₀_pos
      (show 0 < ε / 8 by positivity)
  let r_0 : ℝ := min r_eng (min r_grad (min r_err1 r_err2))
  refine ⟨δ, r_0, hδ_pos,
    lt_min hr_eng_pos (lt_min hr_grad_pos (lt_min hr_err1_pos hr_err2_pos)),
    (min_le_left _ _).trans hr_eng_le1, ?_⟩
  intro A u hA hM_hol hsol hdoub hnc z s p hz hs hs_le hp_ball hp_ind hp_pinch
  let s₁ : ℝ := (2 : ℝ) ^ kL * s
  have hs₁_pos : 0 < s₁ := mul_pos (pow_pos zero_lt_two kL) hs
  let Φinv : Euc d → Euc d := ellipticCoordInv A z s₁
  obtain ⟨H, hH_harm, hH_0, hH_int4, hH_int6, hH_crit, hH_pt⟩ :=
    heng A u hA hM_hol hsol hdoub hnc z hz hs (hs_le.trans (min_le_left _ _))
  have hz4 : z ∈ ball (0 : Euc d) 4 := ball_subset_ball (by norm_num) hz
  obtain ⟨hsym_z, hlow_z, hupp_z⟩ := elliptic_quad_at hA hz4
  let i0 : Fin (d - 1) := ⟨0, by omega⟩
  let q : Fin (d - 1) → Euc d := fun i ↦ Φinv (p i)
  have hpush_sub : ∀ a b : Euc d,
      s₁ • ellipticSqrtCLM (A z) (Φinv a - Φinv b) = a - b := fun a b ↦ by
    calc s₁ • ellipticSqrtCLM (A z) (Φinv a - Φinv b)
        = (z + s₁ • ellipticSqrtCLM (A z) (Φinv a)) -
            (z + s₁ • ellipticSqrtCLM (A z) (Φinv b)) := by rw [map_sub, smul_sub]; abel
      _ = a - b := by
          dsimp only [Φinv]
          rw [ellipticCoordInv_apply hA hlam hz4 hs₁_pos.ne',
            ellipticCoordInv_apply hA hlam hz4 hs₁_pos.ne']
  have hq_ind : ∀ j : Fin (d - 2), ∀ c : Fin j.val → ℝ,
      γ_h ≤ ‖(q ⟨j.val + 1, by omega⟩ - q i0) -
        ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q i0)‖ := by
    intro j c
    let v_q : Euc d := (q ⟨j.val + 1, by omega⟩ - q i0) -
      ∑ l : Fin j.val, c l • (q ⟨l.val + 1, by omega⟩ - q i0)
    have hpush : s₁ • ellipticSqrtCLM (A z) v_q =
        (p ⟨j.val + 1, by omega⟩ - p i0) -
          ∑ l : Fin j.val, c l • (p ⟨l.val + 1, by omega⟩ - p i0) := by
      dsimp only [v_q, q]; rw [map_sub, smul_sub, map_sum, Finset.smul_sum, hpush_sub]
      congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [map_smul, smul_comm, hpush_sub]
    have hnorm := hp_ind j c
    rw [← hpush, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁_pos] at hnorm
    have hbd := hnorm.trans (mul_le_mul_of_nonneg_left
      (norm_ellipticSqrtCLM_le_inv_sqrt_mul hsym_z hlam hlow_z hupp_z v_q) hs₁_pos.le)
    rw [show γ_h = γ * s / (s₁ * (Real.sqrt lam)⁻¹) by
      dsimp only [γ_h, s₁]
      field_simp [hs.ne', hsq_pos.ne', (pow_pos (zero_lt_two (α := ℝ)) kL).ne'],
      div_le_iff₀ (by positivity)]
    linarith only [hbd]
  let Λ : Fin (d - 1) → ℝ := fun i ↦ Classical.choose (hH_pt (p i) (hp_ball i)).2.2.2.2.2.2
  have hΛ_spec : ∀ i, 1 ≤ Λ i ∧ Λ i ≤ Θ₀ ∧
      ∫ w in ball (0 : Euc d) 8,
        (⟪w, ∇ (fun t ↦ H (q i + t)) w⟫_ℝ - Λ i * (H (q i + w) - H (q i))) ^ 2 ≤
        c_Θ * (∫ w in ball (0 : Euc d) 8, (H (q i + w) - H (q i)) ^ 2) * δ := fun i ↦ by
    obtain ⟨h1, h2, h3⟩ := Classical.choose_spec (hH_pt (p i) (hp_ball i)).2.2.2.2.2.2
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_left (hp_pinch i)
      (mul_nonneg hc_Θ_pos.le (integral_nonneg fun _ ↦ sq_nonneg _)))⟩
  have hq_int4 : ∀ i,
      ∫ y in ball (0 : Euc d) 4,
        (⟪y - q i, ∇ H y⟫_ℝ - Λ i * (H y - H (q i))) ^ 2 ≤ δ_h :=
    fun i ↦ by
      have hqi := (hH_pt (p i) (hp_ball i)).1
      have hsub : ball (0 : Euc d) 4 ⊆ ball (q i) 8 := fun y hy ↦ by
        rw [mem_ball, dist_eq_norm]
        linarith only [norm_sub_le y (q i), mem_ball_zero_iff.mp hy, mem_ball_zero_iff.mp hqi]
      have hsub36 : closedBall (q i) 8 ⊆ ball (0 : Euc d) 36 := fun y hy ↦ by
        rw [mem_ball_zero_iff]
        have htri : ‖y‖ ≤ ‖y - q i‖ + ‖q i‖ := by
          simpa only [sub_add_cancel] using norm_add_le (y - q i) (q i)
        linarith only [htri, mem_closedBall_iff_norm.mp hy, mem_ball_zero_iff.mp hqi]
      refine (shifted_homogeneity_integral_le isOpen_ball hH_harm hsub36 hsub).trans
        ((hΛ_spec i).2.2.trans ?_)
      calc _ ≤ c_Θ * C_int8 * δ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hH_pt (p i) (hp_ball i)).2.2.1 hc_Θ_pos.le) hδ_pos.le
        _ ≤ c_Θ * C_int8 * (δ_h / (c_Θ * C_int8)) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ = δ_h := mul_div_cancel₀ δ_h (by positivity)
  obtain ⟨u_t, hu_t_orth, hu_t_ker, hoff, hfreq_c⟩ :=
    hcomp H (hH_harm.mono (closedBall_subset_ball (by norm_num))) hH_0 hH_int4 hH_int6 q Λ
      (fun i ↦ ball_subset_closedBall (hH_pt (p i) (hp_ball i)).1) hq_ind hq_int4
  obtain ⟨w, hw_orth, hw_ker, hw_norm⟩ :=
    exists_pushforward_normalFrame hlam hsym_z hlow_z hupp_z (by omega) u_t hu_t_orth
  have hgrad_lt : ∀ y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s),
      ‖∇ H (Φinv y)‖ < η_h := fun y hy ↦
    (hH_crit y hy).2.trans_lt (hr_grad s hs (hs_le.trans ((min_le_right _ _).trans
      (min_le_left _ _))))
  refine ⟨w, hw_orth, ?_, ?_, ?_⟩
  · intro j; rw [← hpush_sub, map_smul, hw_ker _ (hu_t_ker j), smul_zero]
  · intro y hy
    have hlt : ‖normalProjCLM u_t (Φinv y - q i0)‖ < ε_h := by
      by_contra hge; push Not at hge
      linarith only [hoff (Φinv y) (hH_crit y hy).1 hge, hgrad_lt y hy]
    rw [← hpush_sub, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁_pos]
    calc s₁ * ‖normalProjCLM w (ellipticSqrtCLM (A z) (Φinv y - q i0))‖
        ≤ s₁ * ((Real.sqrt lam)⁻¹ * ‖normalProjCLM u_t (Φinv y - q i0)‖) :=
          mul_le_mul_of_nonneg_left (hw_norm _) hs₁_pos.le
      _ ≤ s₁ * ((Real.sqrt lam)⁻¹ * (ε * Real.sqrt lam / (2 : ℝ) ^ kL)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hlt.le.trans (min_le_left _ _))
            (by positivity)) hs₁_pos.le
      _ = ε * s := by
          dsimp only [s₁]; field_simp [hsq_pos.ne', (pow_pos (zero_lt_two (α := ℝ)) kL).ne']
  · intro y hy
    have hy2 : y ∈ ellipticCriticalSet u (ball 0 4) ∩ ball z (2 * s) :=
      ⟨hy.1, ball_subset_ball (by linarith only [hs]) hy.2⟩
    obtain ⟨_, hrat_cl⟩ := hfreq_c (Φinv y) (ball_subset_closedBall (hH_pt y hy.2).1)
      (hgrad_lt y hy2).le
    have h4L : (4 : ℝ) ≤ (4 : ℝ) ^ Λ i0 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) (hΛ_spec i0).1
    have hR_ge1 : 1 ≤ harmonicSolidOsc (fun w ↦ H (Φinv y + w)) (2 * ρ_h) /
        harmonicSolidOsc (fun w ↦ H (Φinv y + w)) ρ_h := by
      have hεh_half : ε_h ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
      linarith only [(abs_le.mp hrat_cl).1, h4L, hεh_half]
    have hstep2 : |freqH H (Φinv y) ρ_h - Λ i0| ≤ ε / 4 := by
      have hlog := (abs_log_sub_le_of_one_le hR_ge1 (by linarith only [h4L])).trans hrat_cl
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 4),
        show Real.log (4 : ℝ) = 2 * Real.log 2 by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num] at hlog
      dsimp only [freqH]
      rw [show Real.log (harmonicSolidOsc (fun w ↦ H (Φinv y + w)) (2 * ρ_h) /
          harmonicSolidOsc (fun w ↦ H (Φinv y + w)) ρ_h) / (2 * Real.log 2) - Λ i0 =
        (Real.log (harmonicSolidOsc (fun w ↦ H (Φinv y + w)) (2 * ρ_h) /
          harmonicSolidOsc (fun w ↦ H (Φinv y + w)) ρ_h) - Λ i0 * (2 * Real.log 2)) /
          (2 * Real.log 2) by field_simp [hlog2_pos.ne'],
        abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log 2), div_le_iff₀ (by positivity)]
      exact hlog.trans (((min_le_right _ _).trans (min_le_left _ _)).trans_eq (by ring))
    have hstep3 : |freqH H (q i0) 4 - Λ i0| ≤ ε / 4 := by
      have h0pt := hH_pt (p i0) (hp_ball i0)
      have hhom := homogeneity_lambda_close_to_freq hd
        (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) * 4 < 34)
        (hΛ_spec i0).1 (hΛ_spec i0).2.1 ht_hom_pos h0pt.2.1
        (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using
          h0pt.2.2.2.1 8 ⟨hρ_h_le1.trans (by norm_num), by norm_num⟩)
        (by simpa only [show (4 : ℝ) * 4 = 16 by norm_num,
          show (2 : ℝ) * 4 = 8 by norm_num] using h0pt.2.2.2.2.1)
        (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num, q, Φinv, s₁, c_Θ, add_zero] using
          (hΛ_spec i0).2.2)
      dsimp only [freqH]; rw [show (2 : ℝ) * 4 = 8 by norm_num]
      have h1 : c_Θ * t_hom = ε / 8 := mul_div_cancel₀ (ε / 8) hc_Θ_pos.ne'
      have h2 : c_Δ * δ ≤ ε / 8 := (mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by positivity)).trans_eq (mul_div_cancel₀ (ε / 8) (by positivity))
      dsimp only [c_Θ, c_Δ] at h1 h2; linarith only [hhom, h1, h2]
    have hsr_e1 := hr_err1 s hs (hs_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
    have hsr_e2 := hr_err2 s hs (hs_le.trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
    have hstep1 : |modFreq C_mod (freqErrExp d α) A u y (ρ * s) -
        freqH H (Φinv y) ρ_h| ≤ ε / 4 := by
      have hcl := (hH_pt y hy.2).2.2.2.2.2.1 ρ_h ⟨le_rfl, hρ_h_le1.trans (by norm_num)⟩
      rw [show s₁ * ρ_h = ρ * s by
        dsimp only [s₁, ρ_h]; field_simp [(pow_pos (zero_lt_two (α := ℝ)) kL).ne'],
        abs_sub_comm] at hcl
      have hcm : C_mod * (ρ * s) ^ β₀ ≤ ε / 8 := by
        have hle : ρ * s ≤ 4 * (2 : ℝ) ^ kL * s := by nlinarith only [hρ1, hk1, hs]
        exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hle hβ₀_pos.le)
          hC_mod.le).trans_eq (by rw [Real.mul_rpow (by positivity) hs.le]; ring)).trans hsr_e2.le
      have hm : modFreq C_mod (freqErrExp d α) A u y (ρ * s) =
          adaptedFreq A u y (ρ * s) + C_mod * (ρ * s) ^ β₀ := rfl
      rw [hm, add_sub_right_comm]
      exact (abs_add_le _ _).trans (by
        rw [abs_of_nonneg (by positivity : 0 ≤ C_mod * (ρ * s) ^ β₀)]
        linarith only [hcl, hsr_e1, hcm])
    have hstep4 : |freqH H (q i0) 4 -
        modFreq C_mod (freqErrExp d α) A u (p i0) ((2 : ℝ) ^ (kL + 2) * s)| ≤ ε / 4 := by
      have hcl := (hH_pt (p i0) (hp_ball i0)).2.2.2.2.2.1 4
        ⟨hρ_h_le1.trans (by norm_num), by norm_num⟩
      have h4eq : s₁ * 4 = (2 : ℝ) ^ (kL + 2) * s := by
        dsimp only [s₁]; rw [pow_add]; norm_num; ring
      rw [h4eq] at hcl
      have hcm : C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀ ≤ ε / 8 := by
        rw [← h4eq, show s₁ * 4 = 4 * (2 : ℝ) ^ kL * s by dsimp only [s₁]; ring,
          Real.mul_rpow (by positivity) hs.le, ← mul_assoc]; exact hsr_e2.le
      have hm : modFreq C_mod (freqErrExp d α) A u (p i0) ((2 : ℝ) ^ (kL + 2) * s) =
          adaptedFreq A u (p i0) ((2 : ℝ) ^ (kL + 2) * s) +
            C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀ := rfl
      rw [hm, show freqH H (q i0) 4 - (adaptedFreq A u (p i0) ((2 : ℝ) ^ (kL + 2) * s) +
          C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀) =
        (freqH H (q i0) 4 - adaptedFreq A u (p i0) ((2 : ℝ) ^ (kL + 2) * s)) -
          C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀ by ring]
      exact (abs_sub _ _).trans (by
        rw [abs_of_nonneg (by positivity : 0 ≤ C_mod * ((2 : ℝ) ^ (kL + 2) * s) ^ β₀)]
        linarith only [hcl, hsr_e1, hcm])
    have h1 := abs_sub_le (modFreq C_mod (freqErrExp d α) A u y (ρ * s)) (freqH H (Φinv y) ρ_h)
      (modFreq C_mod (freqErrExp d α) A u (p i0) ((2 : ℝ) ^ (kL + 2) * s))
    have h2 := abs_sub_le (freqH H (Φinv y) ρ_h) (Λ i0)
      (modFreq C_mod (freqErrExp d α) A u (p i0) ((2 : ℝ) ^ (kL + 2) * s))
    have h3 := abs_sub_le (Λ i0) (freqH H (q i0) 4)
      (modFreq C_mod (freqErrExp d α) A u (p i0) ((2 : ℝ) ^ (kL + 2) * s))
    rw [abs_sub_comm (Λ i0) (freqH H (q i0) 4)] at h3
    linarith only [h1, h2, h3, hstep1, hstep2, hstep3, hstep4]

end

end PaperLib.Analysis.EllipticCriticalSet

end
