module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.Interpolation
public import PaperLib.Analysis.Fourier.Summability.Convergence
public import PaperLib.Analysis.Fourier.Summability.Kernels

/-!
# Transference from the Real-Line Carleson Operator to `AddCircle T`

This module transfers the strong-type $L^p(\mathbb{R})$ maximal bound for the continuous Carleson
operator (`CarlesonHunt.lintegral_iSup_carlesonOp_le`) to the periodic Carleson maximal operator
`fun x ↦ ⨆ N : ℕ, ‖AddCircle.circlePartialSum N f x‖ₑ` on `AddCircle T` (`[Fact (0 < T)]`) with
normalized Haar measure `AddCircle.haarAddCircle`, for every `1 < p < ∞`:

1. Non-degeneracy and finiteness of `∫⁻ z : ℝ, ‖phi z‖ₑ ^ p.toReal` for the mother wave packet
   `phi = 𝓕⁻ phiHat`.
2. Exact Fourier-multiplier representation of `AddCircle.circlePartialSum N P` on `AddCircle 1`
   via `carlesonOp (N + 1 / 2) F - carlesonOp (-N - 1 / 2) F` for the localized lift
   `F t = P (t : AddCircle 1) * phi (t - y)` of any trigonometric polynomial `P`.
3. Tonelli averaging over `y ∈ Set.Ioc 0 1` to obtain the uniform $L^p$ maximal inequality for
   trigonometric polynomials on `AddCircle 1`.
4. Density extension to all `f ∈ L^p(AddCircle 1)` via Cesàro–Fejér means
   (`AddCircle.circleCesaroMean`) and Fatou's lemma.
5. Period rescaling from `AddCircle 1` to `AddCircle T` via the Haar-measure-preserving
   homeomorphism `AddCircle.homeomorphAddCircle`.
-/

public section

noncomputable section

open AddCircle Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Non-Degeneracy and $L^p$ Integrability of the Window `phi` -/

private lemma continuous_circlePartialSum' {T : ℝ} [Fact (0 < T)] (N : ℕ)
    (g : AddCircle T → ℂ) : Continuous (circlePartialSum N g) := by
  rw [circlePartialSum_def]
  exact continuous_finsetSum (Finset.Icc (-(N : ℤ)) N) fun k _ ↦
    (AddCircle.fourier k).continuous.smul continuous_const

private lemma measurable_iSup_circlePartialSum {T : ℝ} [Fact (0 < T)] (g : AddCircle T → ℂ) :
    Measurable (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N g x‖ₑ) :=
  Measurable.iSup fun N : ℕ ↦ (continuous_circlePartialSum' N g).measurable.eNorm

private lemma iSup_rpow_eq_rpow_iSup_circle {ι : Sort*} (a : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p) :
    (⨆ i, a i) ^ p = ⨆ i, (a i) ^ p := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup a i) hp.le)
  have h1 : ⨆ i, a i ≤ (⨆ i, (a i) ^ p) ^ p⁻¹ := by
    refine iSup_le fun i ↦ ?_
    calc a i = ((a i) ^ p) ^ p⁻¹ := by
          rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp.ne', ENNReal.rpow_one]
      _ ≤ (⨆ j, (a j) ^ p) ^ p⁻¹ :=
          ENNReal.rpow_le_rpow (le_iSup (fun j ↦ (a j) ^ p) i) (by positivity)
  calc (⨆ i, a i) ^ p ≤ ((⨆ i, (a i) ^ p) ^ p⁻¹) ^ p := ENNReal.rpow_le_rpow h1 hp.le
    _ = ⨆ i, (a i) ^ p := by rw [← ENNReal.rpow_mul, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]

private lemma norm_phi_zero_pos : 0 < ‖phi 0‖ := by
  have hcb_int : Integrable (fun ξ : ℝ ↦ (carlesonBump ξ : ℝ)) volume :=
    carlesonBump.continuous.integrable_of_hasCompactSupport carlesonBump.hasCompactSupport
  have hphi0 : phi 0 = ((∫ ξ : ℝ, carlesonBump ξ : ℝ) : ℂ) := by
    rw [phi_apply_eq_fourierInv 0]
    have h1 : (fun ξ : ℝ ↦ Complex.exp (↑(2 * π * (ξ * 0)) * Complex.I) * phiHat ξ) =
        fun ξ : ℝ ↦ (carlesonBump ξ : ℂ) := by
      ext ξ
      simp [phiHat_apply]
    rw [h1]
    exact Complex.ofRealCLM.integral_comp_comm hcb_int
  have hge : (1 / 8 : ℝ) ≤ ∫ ξ : ℝ, carlesonBump ξ := by
    let I : Set ℝ := Set.Icc (-(1 / 16 : ℝ)) (1 / 16)
    have hI_eq : ∫ ξ in I, carlesonBump ξ = (1 / 8 : ℝ) := by
      have hcongr : Set.EqOn (fun ξ : ℝ ↦ carlesonBump ξ) (fun _ ↦ (1 : ℝ)) I := fun ξ hξ ↦
        carlesonBump_eq_one_of_abs_le (abs_le.mpr ⟨hξ.1, hξ.2⟩)
      rw [setIntegral_congr_fun measurableSet_Icc hcongr, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    rw [← hI_eq]
    exact setIntegral_le_integral hcb_int (Eventually.of_forall fun _ ↦ carlesonBump.nonneg)
  rw [hphi0, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

private lemma lintegral_enorm_phi_rpow_pos {pr : ℝ} (hpr : 0 < pr) :
    0 < ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr := by
  have h0 : 0 < ‖phi 0‖ := norm_phi_zero_pos
  have hcont : ContinuousAt (fun z : ℝ ↦ ‖phi z‖) 0 := phi.continuous.norm.continuousAt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (Metric.tendsto_nhds.mp hcont.tendsto (‖phi 0‖ / 2) (half_pos h0))
  have hball : ∀ z ∈ Metric.ball (0 : ℝ) δ,
      ENNReal.ofReal (‖phi 0‖ / 2) ^ pr ≤ ‖phi z‖ₑ ^ pr := fun z hz ↦ by
    have hdist : dist ‖phi z‖ ‖phi 0‖ < ‖phi 0‖ / 2 := hδ (by simpa [Metric.mem_ball] using hz)
    rw [Real.dist_eq, abs_lt] at hdist
    have hle : ‖phi 0‖ / 2 ≤ ‖phi z‖ := by linarith
    refine ENNReal.rpow_le_rpow ?_ hpr.le
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hle
  have hpos_const : 0 < ENNReal.ofReal (‖phi 0‖ / 2) ^ pr :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (half_pos h0)) ENNReal.ofReal_ne_top
  have hpos_vol : 0 < volume (Metric.ball (0 : ℝ) δ) := by
    rw [Real.volume_ball]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  calc (0 : ℝ≥0∞)
      < ENNReal.ofReal (‖phi 0‖ / 2) ^ pr * volume (Metric.ball (0 : ℝ) δ) :=
        ENNReal.mul_pos hpos_const.ne' hpos_vol.ne'
    _ = ∫⁻ _ in Metric.ball (0 : ℝ) δ, ENNReal.ofReal (‖phi 0‖ / 2) ^ pr := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ z in Metric.ball (0 : ℝ) δ, ‖phi z‖ₑ ^ pr := setLIntegral_mono' measurableSet_ball hball
    _ ≤ ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr := setLIntegral_le_lintegral _ _

private lemma lintegral_enorm_phi_rpow_lt_top {pr : ℝ} (hpr : 1 ≤ pr) :
    ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr < ⊤ := by
  have hpr_pos : 0 < pr := lt_of_lt_of_le zero_lt_one hpr
  have hC_pos : 0 < phiDecayConst 2 := phiDecayConst_pos 2
  have hbound : ∀ z : ℝ,
      ‖phi z‖ₑ ^ pr ≤ ENNReal.ofReal (phiDecayConst 2 ^ pr) *
        ENNReal.ofReal (bumpWeight 2 0 0 z) := fun z ↦ by
    have hbw_pos : 0 < bumpWeight 2 0 0 z := bumpWeight_pos 2 0 0 z
    have hbw_le1 : bumpWeight 2 0 0 z ≤ 1 := bumpWeight_le_one 2 0 0 z
    have hphi_le : ‖phi z‖ ≤ phiDecayConst 2 * bumpWeight 2 0 0 z := by
      simpa [bumpWeight_def] using norm_phi_le 2 z
    have hrpow : ‖phi z‖ ^ pr ≤ phiDecayConst 2 ^ pr * bumpWeight 2 0 0 z := by
      calc ‖phi z‖ ^ pr
          ≤ (phiDecayConst 2 * bumpWeight 2 0 0 z) ^ pr :=
            Real.rpow_le_rpow (norm_nonneg _) hphi_le hpr_pos.le
        _ = phiDecayConst 2 ^ pr * bumpWeight 2 0 0 z ^ pr :=
            Real.mul_rpow hC_pos.le hbw_pos.le
        _ ≤ phiDecayConst 2 ^ pr * bumpWeight 2 0 0 z ^ (1 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hbw_pos hbw_le1 hpr)
              (Real.rpow_nonneg hC_pos.le _)
        _ = phiDecayConst 2 ^ pr * bumpWeight 2 0 0 z := by rw [Real.rpow_one]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hC_pos.le _)]
    exact ENNReal.ofReal_le_ofReal hrpow
  have hbw_int : Integrable (bumpWeight 2 0 0) volume := integrable_bumpWeight le_rfl 0 0
  have hbw_fin : ∫⁻ z : ℝ, ENNReal.ofReal (bumpWeight 2 0 0 z) < ⊤ := by
    have h1 := hbw_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at h1
    refine h1.trans_eq' (lintegral_congr fun z ↦ ?_)
    rw [← ofReal_norm, Real.norm_of_nonneg (bumpWeight_pos 2 0 0 z).le]
  calc ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr
      ≤ ∫⁻ z : ℝ, ENNReal.ofReal (phiDecayConst 2 ^ pr) *
          ENNReal.ofReal (bumpWeight 2 0 0 z) := lintegral_mono hbound
    _ = ENNReal.ofReal (phiDecayConst 2 ^ pr) *
          ∫⁻ z : ℝ, ENNReal.ofReal (bumpWeight 2 0 0 z) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbw_fin

/-! ### 2. Exact Carleson-Operator Identity for Trigonometric Polynomials on `AddCircle 1` -/

private lemma fourier_mode_mul_phi_integrable (k : ℤ) (y : ℝ) :
    Integrable (fun t : ℝ ↦ AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) *
      phi (t - y)) volume := by
  have hphi_int : Integrable (fun t : ℝ ↦ phi (t - y)) volume :=
    phi.integrable.comp_sub_right y
  refine hphi_int.norm.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
  · exact (((AddCircle.fourier (T := (1 : ℝ)) k).continuous.comp
      (AddCircle.continuous_mk' (1 : ℝ))).mul
      (phi.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]

private lemma fourier_mode_mul_phi (k : ℤ) (y ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) *
        phi (t - y)) ξ =
      Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k) := by
  rw [Real.fourier_eq']
  have hshift :
      ∫ t : ℝ, Complex.exp (↑(-2 * π * (t * ξ)) * Complex.I) *
          (AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) * phi (t - y)) =
        ∫ u : ℝ, Complex.exp (↑(-2 * π * ((u + y) * ξ)) * Complex.I) *
          (AddCircle.fourier (T := (1 : ℝ)) k ((u + y : ℝ) : AddCircle (1 : ℝ)) * phi u) := by
    have h := integral_add_right_eq_self (μ := volume) (fun t : ℝ ↦
      Complex.exp (↑(-2 * π * (t * ξ)) * Complex.I) *
        (AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) * phi (t - y))) y
    exact h.symm.trans (integral_congr_ae (Eventually.of_forall fun u ↦ by
      simp only [add_sub_cancel_right]))
  have hmain :
      ∫ v : ℝ, Complex.exp (↑(-2 * π * inner ℝ v ξ) * Complex.I) •
          (AddCircle.fourier (T := (1 : ℝ)) k (v : AddCircle (1 : ℝ)) * phi (v - y)) =
        ∫ u : ℝ, Complex.exp (↑(-2 * π * ((u + y) * ξ)) * Complex.I) *
          (AddCircle.fourier (T := (1 : ℝ)) k ((u + y : ℝ) : AddCircle (1 : ℝ)) * phi u) := by
    rw [← hshift]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm ξ t]
  rw [hmain]
  have hphi :
      ∫ u : ℝ, Complex.exp (↑(-2 * π * (u * (ξ - k))) * Complex.I) * phi u = phiHat (ξ - k) := by
    rw [← fourier_phi_apply (ξ - k), Real.fourier_eq']
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, mul_comm (ξ - k) u]
  rw [← hphi, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [AddCircle.fourier_coe_apply]
  have hexp :
      Complex.exp (↑(-2 * π * ((u + y) * ξ)) * Complex.I) *
          Complex.exp (2 * ↑π * Complex.I * ↑k * ↑(u + y) / ↑(1 : ℝ)) =
        Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) *
          Complex.exp (↑(-2 * π * (u * (ξ - k))) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (↑(-2 * π * ((u + y) * ξ)) * Complex.I) *
        (Complex.exp (2 * ↑π * Complex.I * ↑k * ↑(u + y) / ↑(1 : ℝ)) * phi u)
      = (Complex.exp (↑(-2 * π * ((u + y) * ξ)) * Complex.I) *
          Complex.exp (2 * ↑π * Complex.I * ↑k * ↑(u + y) / ↑(1 : ℝ))) * phi u := by ring
    _ = (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) *
          Complex.exp (↑(-2 * π * (u * (ξ - k))) * Complex.I)) * phi u := by rw [hexp]
    _ = Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) *
          (Complex.exp (↑(-2 * π * (u * (ξ - k))) * Complex.I) * phi u) := by ring

private lemma integrable_fourier_mode_mul_phi (k : ℤ) (y : ℝ) :
    Integrable (fun ξ : ℝ ↦
      Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) volume := by
  have hhat : Integrable (fun ξ : ℝ ↦ phiHat (ξ - k)) volume :=
    phiHat.integrable.comp_sub_right (k : ℝ)
  refine hhat.norm.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · exact ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul continuous_const)).mul
      (phiHat.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma setIntegral_Iic_mode_of_ge {k : ℤ} {q : ℝ} (hq : (k : ℝ) + 1 / 8 ≤ q) (y x : ℝ) :
    ∫ ξ in Set.Iic q,
        Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
          (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) =
      AddCircle.fourier (T := (1 : ℝ)) k (x : AddCircle (1 : ℝ)) * phi (x - y) := by
  let g : ℝ → ℂ := fun ξ ↦
    Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
      (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k))
  have hzero : ∀ ξ ∉ Set.Iic q, g ξ = 0 := fun ξ hξ ↦ by
    have hgt : q < ξ := not_le.mp hξ
    have habs : (1 / 8 : ℝ) ≤ |ξ - k| := by
      rw [le_abs]
      left
      linarith
    simp [g, phiHat_eq_zero_of_abs_ge habs]
  have hIic : ∫ ξ in Set.Iic q, g ξ = ∫ ξ : ℝ, g ξ := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    by_cases hξ : ξ ∈ Set.Iic q
    · simp [Set.indicator_of_mem hξ]
    · simp [Set.indicator_of_notMem hξ, hzero ξ hξ]
  rw [show (∫ ξ in Set.Iic q, _) = ∫ ξ in Set.Iic q, g ξ from rfl, hIic]
  have hshift : ∫ ξ : ℝ, g ξ = ∫ u : ℝ, g (u + k) :=
    (integral_add_right_eq_self (μ := volume) g (k : ℝ)).symm
  rw [hshift, phi_apply_eq_fourierInv (x - y), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only [g]
  rw [add_sub_cancel_right, AddCircle.fourier_coe_apply]
  have hexp :
      Complex.exp (↑(2 * π * (u + k) * x) * Complex.I) *
          Complex.exp (↑(-2 * π * y * u) * Complex.I) =
        Complex.exp (2 * ↑π * Complex.I * ↑k * ↑x / ↑(1 : ℝ)) *
          Complex.exp (↑(2 * π * (u * (x - y))) * Complex.I) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc Complex.exp (↑(2 * π * (u + k) * x) * Complex.I) *
        (Complex.exp (↑(-2 * π * y * u) * Complex.I) * phiHat u)
      = (Complex.exp (↑(2 * π * (u + k) * x) * Complex.I) *
          Complex.exp (↑(-2 * π * y * u) * Complex.I)) * phiHat u := by ring
    _ = (Complex.exp (2 * ↑π * Complex.I * ↑k * ↑x / ↑(1 : ℝ)) *
          Complex.exp (↑(2 * π * (u * (x - y))) * Complex.I)) * phiHat u := by rw [hexp]
    _ = Complex.exp (2 * ↑π * Complex.I * ↑k * ↑x / ↑(1 : ℝ)) *
          (Complex.exp (↑(2 * π * (u * (x - y))) * Complex.I) * phiHat u) := by ring

private lemma setIntegral_Iic_mode_of_le {k : ℤ} {q : ℝ} (hq : q ≤ (k : ℝ) - 1 / 8) (y x : ℝ) :
    ∫ ξ in Set.Iic q,
        Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
          (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
  have hle : ξ ≤ q := hξ
  have habs : (1 / 8 : ℝ) ≤ |ξ - k| := by
    rw [le_abs]
    right
    linarith
  simp [phiHat_eq_zero_of_abs_ge habs]

private lemma circlePartialSum_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) (N : ℕ)
    (z : AddCircle (1 : ℝ)) :
    circlePartialSum N (fun w : AddCircle (1 : ℝ) ↦ ∑ k ∈ s, c k * AddCircle.fourier k w) z =
      ∑ k ∈ s, if k ∈ Finset.Icc (-(N : ℤ)) N then c k * AddCircle.fourier k z else 0 := by
  let P : AddCircle (1 : ℝ) → ℂ := fun w ↦ ∑ k ∈ s, c k * AddCircle.fourier k w
  have hcoeff : ∀ m : ℤ, AddCircle.fourierCoeff P m = if m ∈ s then c m else 0 := fun m ↦ by
    have hP_eq : P = ∑ k ∈ s, fun w : AddCircle (1 : ℝ) ↦ c k * AddCircle.fourier k w := by
      ext w
      simp [P]
    have hsum_int : ∀ k ∈ s,
        Integrable (fun w : AddCircle (1 : ℝ) ↦ c k * AddCircle.fourier k w) haarAddCircle :=
      fun k _ ↦
        (continuous_const.mul (AddCircle.fourier k).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [hP_eq, AddCircle.fourierCoeff_sum s (fun k w ↦ c k * AddCircle.fourier k w) hsum_int,
      Finset.sum_apply]
    have hterm : ∀ k ∈ s,
        AddCircle.fourierCoeff (fun w : AddCircle (1 : ℝ) ↦ c k * AddCircle.fourier k w) m =
          if m = k then c k else 0 := fun k _ ↦ by
      rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier, Pi.single_apply]
      by_cases hmk : m = k
      · simp [hmk]
      · simp [hmk]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m ∈ s
    · simp only [hm, ↓reduceIte]
      rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [Ne.symm hkm])
        (fun h ↦ absurd hm h)]
      simp
    · simp only [hm, ↓reduceIte]
      exact Finset.sum_eq_zero fun k hk ↦ by
        have hne : m ≠ k := fun h ↦ hm (h ▸ hk)
        simp [hne]
  rw [circlePartialSum_apply]
  have h1 :
      ∑ m ∈ Finset.Icc (-(N : ℤ)) N, AddCircle.fourier m z • AddCircle.fourierCoeff P m =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
          if m ∈ s then c m * AddCircle.fourier m z else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hcoeff m]
    by_cases hm : m ∈ s
    · simp only [hm, ↓reduceIte, smul_eq_mul, mul_comm]
    · simp only [hm, ↓reduceIte, smul_zero]
  rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp [and_comm]

private lemma trigPoly_carlesonOp_identity (s : Finset ℤ) (c : ℤ → ℂ) (y : ℝ) :
    let P : AddCircle (1 : ℝ) → ℂ := fun z ↦ ∑ k ∈ s, c k * AddCircle.fourier k z
    let F : ℝ → ℂ := fun t ↦ P (t : AddCircle (1 : ℝ)) * phi (t - y)
    Integrable F volume ∧ Integrable (𝓕 F) volume ∧
      (∀ {p : ℝ≥0∞}, 1 < p → p ≠ ⊤ → MemLp F p volume) ∧
      (∀ (N : ℕ) (x : ℝ),
        carlesonOp ((N : ℝ) + 1 / 2) F x - carlesonOp (-(N : ℝ) - 1 / 2) F x =
          phi (x - y) * circlePartialSum N P (x : AddCircle (1 : ℝ))) := by
  intro P F
  have hF_eq : F = fun t : ℝ ↦
      ∑ k ∈ s, c k * (AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) *
        phi (t - y)) := by
    ext t
    simp [F, P, Finset.sum_mul, mul_assoc]
  have hF_int : Integrable F volume := by
    rw [hF_eq]
    exact integrable_finsetSum s fun k _ ↦ (fourier_mode_mul_phi_integrable k y).const_mul (c k)
  have hF_hat : ∀ ξ : ℝ, 𝓕 F ξ =
      ∑ k ∈ s, c k * (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) := by
    intro ξ
    rw [hF_eq, Real.fourier_eq']
    have hsum_eq :
        (fun t : ℝ ↦ Complex.exp (↑(-2 * π * inner ℝ t ξ) * Complex.I) •
            ∑ k ∈ s, c k *
              (AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) * phi (t - y))) =
          fun t : ℝ ↦ ∑ k ∈ s, c k *
            (Complex.exp (↑(-2 * π * inner ℝ t ξ) * Complex.I) •
              (AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) * phi (t - y))) := by
      ext t
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    rw [hsum_eq, integral_finsetSum s fun k _ ↦ by
      have hint := (fourier_mode_mul_phi_integrable k y).norm.const_mul ‖c k‖
      refine hint.mono' ?_ (Eventually.of_forall fun t ↦ ?_)
      · exact (continuous_const.mul
          ((Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              (continuous_const.mul (continuous_id.inner continuous_const))).mul
              continuous_const)).smul
          (((AddCircle.fourier (T := (1 : ℝ)) k).continuous.comp
            (AddCircle.continuous_mk' (1 : ℝ))).mul
            (phi.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
      · simp only [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_rfl]]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, ← Real.fourier_eq', fourier_mode_mul_phi]
  have hF_hat_int : Integrable (𝓕 F) volume := by
    have hfun : 𝓕 F = fun ξ : ℝ ↦
        ∑ k ∈ s, c k * (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) :=
      funext hF_hat
    rw [hfun]
    exact integrable_finsetSum s fun k _ ↦ (integrable_fourier_mode_mul_phi k y).const_mul (c k)
  have hF_memLp : ∀ {p : ℝ≥0∞}, 1 < p → p ≠ ⊤ → MemLp F p volume := fun {p} hp hp_top ↦ by
    have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hpr_gt1 : 1 < p.toReal := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
    have hpr_pos : 0 < p.toReal := lt_trans zero_lt_one hpr_gt1
    have hF_cont : Continuous F := by
      have hP_cont : Continuous P := continuous_finsetSum s fun k _ ↦
        continuous_const.mul (AddCircle.fourier k).continuous
      exact (hP_cont.comp (AddCircle.continuous_mk' (1 : ℝ))).mul
        (phi.continuous.comp (continuous_id.sub continuous_const))
    let M : ℝ := ∑ k ∈ s, ‖c k‖
    have hP_bd : ∀ z : AddCircle (1 : ℝ), ‖P z‖ ≤ M := fun z ↦ by
      calc ‖∑ k ∈ s, c k * AddCircle.fourier k z‖
          ≤ ∑ k ∈ s, ‖c k * AddCircle.fourier k z‖ := norm_sum_le _ _
        _ = M := Finset.sum_congr rfl fun k _ ↦ by
            rw [norm_mul, AddCircle.fourier_apply, Circle.norm_coe, mul_one]
    have hlt : ∫⁻ t : ℝ, ‖F t‖ₑ ^ p.toReal < ⊤ := by
      have hmono : ∀ t : ℝ, ‖F t‖ₑ ^ p.toReal ≤
          ENNReal.ofReal M ^ p.toReal * ‖phi (t - y)‖ₑ ^ p.toReal := fun t ↦ by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
        refine ENNReal.rpow_le_rpow ?_ hpr_pos.le
        rw [show F t = P (t : AddCircle (1 : ℝ)) * phi (t - y) from rfl, eNorm_mul]
        refine mul_le_mul_left ?_ _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hP_bd _)
      have htrans : ∫⁻ t : ℝ, ‖phi (t - y)‖ₑ ^ p.toReal = ∫⁻ z : ℝ, ‖phi z‖ₑ ^ p.toReal :=
        lintegral_sub_right_eq_self (fun z : ℝ ↦ ‖phi z‖ₑ ^ p.toReal) y
      calc ∫⁻ t : ℝ, ‖F t‖ₑ ^ p.toReal
          ≤ ∫⁻ t : ℝ, ENNReal.ofReal M ^ p.toReal * ‖phi (t - y)‖ₑ ^ p.toReal :=
            lintegral_mono hmono
        _ = ENNReal.ofReal M ^ p.toReal * ∫⁻ t : ℝ, ‖phi (t - y)‖ₑ ^ p.toReal :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top)
        _ = ENNReal.ofReal M ^ p.toReal * ∫⁻ z : ℝ, ‖phi z‖ₑ ^ p.toReal := by rw [htrans]
        _ < ⊤ := ENNReal.mul_lt_top
            (ENNReal.rpow_lt_top_of_nonneg hpr_pos.le ENNReal.ofReal_ne_top)
            (lintegral_enorm_phi_rpow_lt_top hpr_gt1.le)
    rw [memLp_iff_eLpNorm_of_ne_zero hp_ne,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hF_cont.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlt.ne
  have hid : ∀ (N : ℕ) (x : ℝ),
      carlesonOp ((N : ℝ) + 1 / 2) F x - carlesonOp (-(N : ℝ) - 1 / 2) F x =
        phi (x - y) * circlePartialSum N P (x : AddCircle (1 : ℝ)) := fun N x ↦ by
    have hcar_eq : ∀ q : ℝ,
        carlesonOp q F x = ∑ k ∈ s, c k * ∫ ξ in Set.Iic q,
          Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
            (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k)) := fun q ↦ by
      rw [carlesonOp_def]
      have hintegrand :
          (fun ξ : ℝ ↦ Complex.exp (↑(2 * π * ξ * x) * Complex.I) * 𝓕 F ξ) =
            fun ξ : ℝ ↦ ∑ k ∈ s, c k *
              (Complex.exp (↑(2 * π * ξ * x) * Complex.I) *
                (Complex.exp (↑(-2 * π * y * (ξ - k)) * Complex.I) * phiHat (ξ - k))) := by
        ext ξ
        rw [hF_hat ξ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hintegrand, integral_finsetSum s fun k _ ↦ by
        have hint := ((integrable_fourier_mode_mul_phi k y).norm.const_mul ‖c k‖).integrableOn
          (s := Set.Iic q)
        refine hint.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
        · exact (continuous_const.mul
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                ((continuous_const.mul continuous_id).mul continuous_const)).mul
                continuous_const)).mul
            ((Complex.continuous_exp.comp
              ((Complex.continuous_ofReal.comp
                (continuous_const.mul (continuous_id.sub continuous_const))).mul
                continuous_const)).mul
              (phiHat.continuous.comp (continuous_id.sub continuous_const))))).aestronglyMeasurable
        · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (c k) _
    rw [hcar_eq ((N : ℝ) + 1 / 2), hcar_eq (-(N : ℝ) - 1 / 2), ← Finset.sum_sub_distrib,
      circlePartialSum_trigPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_sub]
    by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) N
    · simp only [hk, ↓reduceIte]
      rw [Finset.mem_Icc] at hk
      have hk1 : (-(N : ℝ)) ≤ (k : ℝ) := by exact_mod_cast hk.1
      have hk2 : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk.2
      rw [setIntegral_Iic_mode_of_ge (by linarith) y x,
        setIntegral_Iic_mode_of_le (by linarith) y x, sub_zero]
      ring
    · simp only [hk, ↓reduceIte, mul_zero]
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      rcases hk with hlt | hgt
      · have hle : (k : ℝ) ≤ -(N : ℝ) - 1 := by
          have : k ≤ -(N : ℤ) - 1 := by omega
          exact_mod_cast this
        rw [setIntegral_Iic_mode_of_ge (by linarith) y x,
          setIntegral_Iic_mode_of_ge (by linarith) y x, sub_self, mul_zero]
      · have hge : (N : ℝ) + 1 ≤ (k : ℝ) := by
          have : (N : ℤ) + 1 ≤ k := by omega
          exact_mod_cast this
        rw [setIntegral_Iic_mode_of_le (by linarith) y x,
          setIntegral_Iic_mode_of_le (by linarith) y x, sub_self, mul_zero]
  exact ⟨hF_int, hF_hat_int, hF_memLp, hid⟩

/-! ### 3. Tonelli Averaging and Maximal Bound for Trigonometric Polynomials on `AddCircle 1` -/

private lemma lintegral_Ioc_mul_phi_rpow {pr : ℝ} {H : AddCircle (1 : ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ y in Set.Ioc (0 : ℝ) 1,
        ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H (x : AddCircle (1 : ℝ)) =
      (∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr) * ∫⁻ b : AddCircle (1 : ℝ), H b ∂haarAddCircle := by
  have hshift : ∀ y : ℝ,
      ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H (x : AddCircle (1 : ℝ)) =
        ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr * H ((z + y : ℝ) : AddCircle (1 : ℝ)) := fun y ↦ by
    have h := lintegral_add_right_eq_self (μ := volume)
      (fun x : ℝ ↦ ‖phi (x - y)‖ₑ ^ pr * H (x : AddCircle (1 : ℝ))) y
    exact h.symm.trans (lintegral_congr fun z ↦ by simp only [add_sub_cancel_right])
  simp_rw [hshift]
  have hmeas_prod :
      AEMeasurable (Function.uncurry fun y z : ℝ ↦
        ‖phi z‖ₑ ^ pr * H ((z + y : ℝ) : AddCircle (1 : ℝ)))
        ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod volume) := by
    have hm1 : Measurable (fun p : ℝ × ℝ ↦ ‖phi p.2‖ₑ ^ pr) :=
      (phi.continuous.measurable.comp measurable_snd).eNorm.pow_const pr
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ H ((p.2 + p.1 : ℝ) : AddCircle (1 : ℝ))) :=
      hH.comp (AddCircle.measurable_mk'.comp (measurable_snd.add measurable_fst))
    exact (hm1.mul hm2).aemeasurable
  rw [lintegral_lintegral_swap hmeas_prod]
  have hinner : ∀ z : ℝ,
      ∫⁻ y in Set.Ioc (0 : ℝ) 1, ‖phi z‖ₑ ^ pr * H ((z + y : ℝ) : AddCircle (1 : ℝ)) =
        ‖phi z‖ₑ ^ pr * ∫⁻ b : AddCircle (1 : ℝ), H b ∂haarAddCircle := fun z ↦ by
    have hmH : Measurable (fun y : ℝ ↦ H ((z + y : ℝ) : AddCircle (1 : ℝ))) :=
      hH.comp (AddCircle.measurable_mk'.comp (measurable_const.add measurable_id))
    rw [lintegral_const_mul _ hmH, ← lintegral_indicator measurableSet_Ioc]
    have htr :
        ∫⁻ y : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
            (fun y ↦ H ((z + y : ℝ) : AddCircle (1 : ℝ))) y =
          ∫⁻ u : ℝ, (Set.Ioc z (z + 1)).indicator
            (fun u : ℝ ↦ H (u : AddCircle (1 : ℝ))) u := by
      have h := (lintegral_add_right_eq_self (μ := volume)
        ((Set.Ioc (0 : ℝ) 1).indicator (fun y : ℝ ↦ H ((z + y : ℝ) : AddCircle (1 : ℝ))))
        (-z)).symm
      rw [h]
      refine lintegral_congr fun u ↦ ?_
      by_cases hu : u ∈ Set.Ioc z (z + 1)
      · have hu' : u + -z ∈ Set.Ioc (0 : ℝ) 1 := by
          rw [Set.mem_Ioc] at hu ⊢
          constructor <;> linarith
        rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu, add_add_neg_cancel'_right]
      · have hu' : u + -z ∉ Set.Ioc (0 : ℝ) 1 := by
          rw [Set.mem_Ioc] at hu ⊢
          intro ⟨h1, h2⟩
          exact hu ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
    rw [htr, lintegral_indicator measurableSet_Ioc, AddCircle.lintegral_preimage 1 z H,
      AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (phi.continuous.measurable.eNorm.pow_const pr)]

private lemma lintegral_iSup_trigPoly_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ (s : Finset ℤ) (c : ℤ → ℂ),
      let P : AddCircle (1 : ℝ) → ℂ := fun z ↦ ∑ k ∈ s, c k * AddCircle.fourier k z
      ∫⁻ b : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circlePartialSum N P b‖ₑ) ^ p.toReal
          ∂haarAddCircle ≤
        (C : ℝ≥0∞) ^ p.toReal * ∫⁻ b : AddCircle (1 : ℝ), ‖P b‖ₑ ^ p.toReal ∂haarAddCircle := by
  obtain ⟨C₀, hC₀⟩ := lintegral_iSup_carlesonOp_le hp hp_top
  refine ⟨2 * C₀, fun s c ↦ ?_⟩
  intro P
  let pr : ℝ := p.toReal
  have hpr_gt1 : 1 < pr := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < pr := lt_trans zero_lt_one hpr_gt1
  let H₁ : AddCircle (1 : ℝ) → ℝ≥0∞ :=
    fun b ↦ (⨆ N : ℕ, ‖circlePartialSum N P b‖ₑ) ^ pr
  let H₂ : AddCircle (1 : ℝ) → ℝ≥0∞ := fun b ↦ ‖P b‖ₑ ^ pr
  have hP_cont : Continuous P := continuous_finsetSum s fun k _ ↦
    continuous_const.mul (AddCircle.fourier k).continuous
  have hH₁_meas : Measurable H₁ := (measurable_iSup_circlePartialSum P).pow_const pr
  have hH₂_meas : Measurable H₂ := hP_cont.measurable.eNorm.pow_const pr
  have hy_bound : ∀ y : ℝ,
      ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H₁ (x : AddCircle (1 : ℝ)) ≤
        ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ pr *
          ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H₂ (x : AddCircle (1 : ℝ)) := fun y ↦ by
    let F : ℝ → ℂ := fun t ↦ P (t : AddCircle (1 : ℝ)) * phi (t - y)
    obtain ⟨hF_int, hF_hat_int, hF_memLp, hF_id⟩ := trigPoly_carlesonOp_identity s c y
    have hpt : ∀ x : ℝ,
        ‖phi (x - y)‖ₑ ^ pr * H₁ (x : AddCircle (1 : ℝ)) ≤
          (2 : ℝ≥0∞) ^ pr * (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) ^ pr := fun x ↦ by
      have h1 :
          ‖phi (x - y)‖ₑ * (⨆ N : ℕ, ‖circlePartialSum N P (x : AddCircle (1 : ℝ))‖ₑ) ≤
            2 * ⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ := by
        rw [ENNReal.mul_iSup]
        refine iSup_le fun N ↦ ?_
        rw [← eNorm_mul, ← hF_id N x]
        let q₁ : ℚ := (N : ℚ) + 1 / 2
        let q₂ : ℚ := -(N : ℚ) - 1 / 2
        have hq₁ : (q₁ : ℝ) = (N : ℝ) + 1 / 2 := by push_cast [q₁]; ring
        have hq₂ : (q₂ : ℝ) = -(N : ℝ) - 1 / 2 := by push_cast [q₂]; ring
        calc ‖carlesonOp ((N : ℝ) + 1 / 2) F x - carlesonOp (-(N : ℝ) - 1 / 2) F x‖ₑ
            ≤ ‖carlesonOp (q₁ : ℝ) F x‖ₑ + ‖carlesonOp (q₂ : ℝ) F x‖ₑ := by
              rw [hq₁, hq₂]; exact eNorm_sub_le
          _ ≤ (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) + (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) :=
              add_le_add
                (le_iSup (fun q : ℚ ↦ ‖carlesonOp (q : ℝ) F x‖ₑ) q₁)
                (le_iSup (fun q : ℚ ↦ ‖carlesonOp (q : ℝ) F x‖ₑ) q₂)
          _ = 2 * ⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ := by rw [two_mul]
      calc ‖phi (x - y)‖ₑ ^ pr * H₁ (x : AddCircle (1 : ℝ))
          = (‖phi (x - y)‖ₑ *
              ⨆ N : ℕ, ‖circlePartialSum N P (x : AddCircle (1 : ℝ))‖ₑ) ^ pr := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
        _ ≤ (2 * ⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) ^ pr :=
            ENNReal.rpow_le_rpow h1 hpr_pos.le
        _ = (2 : ℝ≥0∞) ^ pr * (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) ^ pr :=
            ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le
    have hF_norm : ∀ x : ℝ, ‖F x‖ₑ ^ pr = ‖phi (x - y)‖ₑ ^ pr * H₂ (x : AddCircle (1 : ℝ)) :=
      fun x ↦ by
        dsimp only [F, H₂]
        rw [eNorm_mul, mul_comm, ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le]
    have hcar := hC₀ F hF_int hF_hat_int (hF_memLp hp hp_top)
    calc ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H₁ (x : AddCircle (1 : ℝ))
        ≤ ∫⁻ x : ℝ, (2 : ℝ≥0∞) ^ pr * (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) ^ pr :=
          lintegral_mono hpt
      _ = (2 : ℝ≥0∞) ^ pr * ∫⁻ x : ℝ, (⨆ q : ℚ, ‖carlesonOp (q : ℝ) F x‖ₑ) ^ pr :=
          lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le (by norm_num))
      _ ≤ (2 : ℝ≥0∞) ^ pr * ((C₀ : ℝ≥0∞) ^ pr * ∫⁻ x : ℝ, ‖F x‖ₑ ^ pr) :=
          mul_le_mul_right hcar _
      _ = ((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ pr *
            ∫⁻ x : ℝ, ‖phi (x - y)‖ₑ ^ pr * H₂ (x : AddCircle (1 : ℝ)) := by
          rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hpr_pos.le,
            ENNReal.coe_mul, ENNReal.coe_ofNat]
          congr 1
          exact lintegral_congr hF_norm
  have havg :
      (∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr) * ∫⁻ b : AddCircle (1 : ℝ), H₁ b ∂haarAddCircle ≤
        (∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr) *
          (((2 * C₀ : ℝ≥0) : ℝ≥0∞) ^ pr * ∫⁻ b : AddCircle (1 : ℝ), H₂ b ∂haarAddCircle) := by
    rw [← lintegral_Ioc_mul_phi_rpow hH₁_meas, mul_left_comm,
      ← lintegral_Ioc_mul_phi_rpow hH₂_meas,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hpr_pos.le ENNReal.coe_ne_top)]
    exact lintegral_mono hy_bound
  have hphi_ne0 : ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr ≠ 0 := (lintegral_enorm_phi_rpow_pos hpr_pos).ne'
  have hphi_ne_top : ∫⁻ z : ℝ, ‖phi z‖ₑ ^ pr ≠ ⊤ := (lintegral_enorm_phi_rpow_lt_top hpr_gt1.le).ne
  exact (ENNReal.mul_le_mul_iff_right hphi_ne0 hphi_ne_top).mp havg

/-! ### 4. Density Extension on `AddCircle 1` via Cesàro–Fejér Means -/

private lemma tendsto_circlePartialSum_circleCesaroMean {T : ℝ} [Fact (0 < T)]
    (f : AddCircle T → ℂ) (N : ℕ) (x : AddCircle T) :
    Tendsto (fun M : ℕ ↦ circlePartialSum N (circleCesaroMean M f) x)
      atTop (𝓝 (circlePartialSum N f x)) := by
  have hcoeff : ∀ k : ℤ,
      Tendsto (fun M : ℕ ↦ AddCircle.fourierCoeff (circleCesaroMean M f) k)
        atTop (𝓝 (AddCircle.fourierCoeff f k)) := fun k ↦ by
    have hev : ∀ᶠ M : ℕ in atTop,
        AddCircle.fourierCoeff (circleCesaroMean M f) k =
          ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f k := by
      refine eventually_atTop.mpr ⟨k.natAbs + 1, fun M hM ↦ ?_⟩
      have hCM : circleCesaroMean M f =
          ∑ m ∈ Finset.Ioo (-(M : ℤ)) M,
            fun w : AddCircle T ↦
              (((1 - |(m : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f m) *
                AddCircle.fourier m w := by
        ext w
        rw [circleCesaroMean_eq_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [smul_eq_mul]
        ring
      have hsum_int : ∀ m ∈ Finset.Ioo (-(M : ℤ)) M,
          Integrable (fun w : AddCircle T ↦
            (((1 - |(m : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f m) *
              AddCircle.fourier m w)
            haarAddCircle := fun m _ ↦
        (continuous_const.mul (AddCircle.fourier m).continuous).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [hCM, AddCircle.fourierCoeff_sum (Finset.Ioo (-(M : ℤ)) M)
        (fun m w ↦ (((1 - |(m : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f m) *
          AddCircle.fourier m w)
        hsum_int, Finset.sum_apply]
      have hk_mem : k ∈ Finset.Ioo (-(M : ℤ)) M := by
        rw [Finset.mem_Ioo]
        omega
      rw [Finset.sum_eq_single k (fun m _ hmk ↦ by
        rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,
          Pi.single_eq_of_ne (Ne.symm hmk), mul_zero]) (fun h ↦ absurd hk_mem h)]
      rw [AddCircle.fourierCoeff_const_mul, AddCircle.fourierCoeff_fourier,
        Pi.single_eq_same, mul_one]
    have hreal : Tendsto (fun M : ℕ ↦ (1 : ℝ) - |(k : ℝ)| / (M : ℝ)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun M : ℕ ↦ |(k : ℝ)| / (M : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, mul_zero, div_eq_mul_inv] using
          (tendsto_const_nhds (x := |(k : ℝ)|)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
    have hcomplex :
        Tendsto (fun M : ℕ ↦ ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f k)
          atTop (𝓝 (AddCircle.fourierCoeff f k)) := by
      simpa only [Function.comp_def, Complex.ofReal_one, one_mul] using
        ((Complex.continuous_ofReal.tendsto 1).comp hreal).mul tendsto_const_nhds
    exact hcomplex.congr' (hev.mono fun _ h ↦ h.symm)
  simp_rw [circlePartialSum_apply]
  exact tendsto_finsetSum _ fun k _ ↦ tendsto_const_nhds.smul (hcoeff k)

private lemma eLpNorm_iSup_circlePartialSum_one_le {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f p haarAddCircle →
      eLpNorm (fun x : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ)
          p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := lintegral_iSup_trigPoly_le hp hp_top
  refine ⟨C, fun f hf ↦ ?_⟩
  let pr : ℝ := p.toReal
  have hp_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpr_gt1 : 1 < pr := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).mpr hp
  have hpr_pos : 0 < pr := lt_trans zero_lt_one hpr_gt1
  have hpt : ∀ x : AddCircle (1 : ℝ),
      (⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ^ pr ≤
        liminf (fun M : ℕ ↦
          (⨆ N' : ℕ, ‖circlePartialSum N' (circleCesaroMean M f) x‖ₑ) ^ pr)
          atTop := fun x ↦ by
    rw [iSup_rpow_eq_rpow_iSup_circle _ hpr_pos]
    refine iSup_le fun N ↦ ?_
    have htend :
        Tendsto (fun M : ℕ ↦
            ‖circlePartialSum N (circleCesaroMean M f) x‖ₑ ^ pr)
          atTop (𝓝 (‖circlePartialSum N f x‖ₑ ^ pr)) :=
      ((ENNReal.continuous_rpow_const (y := pr)).tendsto _).comp
        ((continuous_eNorm.tendsto _).comp (tendsto_circlePartialSum_circleCesaroMean f N x))
    rw [← htend.liminf_eq]
    exact liminf_le_liminf (.of_forall fun M ↦
      ENNReal.rpow_le_rpow
        (le_iSup (fun N' : ℕ ↦ ‖circlePartialSum N' (circleCesaroMean M f) x‖ₑ) N)
        hpr_pos.le)
  have hces_bd : ∀ M : ℕ,
      ∫⁻ x : AddCircle (1 : ℝ),
          (⨆ N' : ℕ, ‖circlePartialSum N' (circleCesaroMean M f) x‖ₑ) ^ pr
          ∂haarAddCircle ≤
        (C : ℝ≥0∞) ^ pr * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle := fun M ↦ by
    have hCM_eq : circleCesaroMean M f =
        fun z : AddCircle (1 : ℝ) ↦ ∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
          (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f k) *
            AddCircle.fourier k z := by
      ext z
      rw [circleCesaroMean_eq_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [smul_eq_mul]
      ring
    have hpoly := hC (Finset.Ioo (-(M : ℤ)) M)
      (fun k ↦ ((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f k)
    dsimp only at hpoly
    rw [← hCM_eq] at hpoly
    have hpoly_rhs :
        ∫⁻ b : AddCircle (1 : ℝ),
            ‖∑ k ∈ Finset.Ioo (-(M : ℤ)) M,
              (((1 - |(k : ℝ)| / (M : ℝ) : ℝ) : ℂ) * AddCircle.fourierCoeff f k) *
                AddCircle.fourier k b‖ₑ ^ pr
            ∂haarAddCircle =
          ∫⁻ b : AddCircle (1 : ℝ), ‖circleCesaroMean M f b‖ₑ ^ pr ∂haarAddCircle :=
      lintegral_congr fun b ↦ by rw [hCM_eq]
    have hL : ∫⁻ x : AddCircle (1 : ℝ), ‖circleCesaroMean M f x‖ₑ ^ pr ∂haarAddCircle ≤
        ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle := by
      have hle := eLpNorm_circleCesaroMean_le hp.le M hf
      have hCM_asm : AEStronglyMeasurable (circleCesaroMean M f) haarAddCircle := by
        rw [hCM_eq]
        exact (continuous_finsetSum _ fun k _ ↦
          continuous_const.mul (AddCircle.fourier k).continuous).aestronglyMeasurable
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hCM_asm,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable] at hle
      have hr := ENNReal.rpow_le_rpow hle hpr_pos.le
      rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel hpr_pos.ne',
        ENNReal.rpow_one, ENNReal.rpow_one] at hr
    exact hpoly.trans (by rw [hpoly_rhs]; exact mul_le_mul_right hL _)
  have hlint :
      ∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ^ pr
          ∂haarAddCircle ≤
        (C : ℝ≥0∞) ^ pr * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle := by
    calc ∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ^ pr
            ∂haarAddCircle
        ≤ ∫⁻ x : AddCircle (1 : ℝ), liminf (fun M : ℕ ↦
            (⨆ N' : ℕ, ‖circlePartialSum N' (circleCesaroMean M f) x‖ₑ) ^ pr)
            atTop ∂haarAddCircle := lintegral_mono hpt
      _ ≤ liminf (fun M : ℕ ↦
            ∫⁻ x : AddCircle (1 : ℝ),
              (⨆ N' : ℕ, ‖circlePartialSum N' (circleCesaroMean M f) x‖ₑ) ^ pr
              ∂haarAddCircle) atTop :=
          lintegral_liminf_le fun M ↦
            (measurable_iSup_circlePartialSum (circleCesaroMean M f)).pow_const pr
      _ ≤ (C : ℝ≥0∞) ^ pr * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle :=
          liminf_le_of_frequently_le' (Frequently.of_forall hces_bd)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top
      (measurable_iSup_circlePartialSum f).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne hp_top hf.aestronglyMeasurable]
  simp_rw [eNorm_eq_self]
  calc (∫⁻ x : AddCircle (1 : ℝ), (⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ^ pr
          ∂haarAddCircle) ^ (1 / pr)
      ≤ ((C : ℝ≥0∞) ^ pr * ∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) ^ (1 / pr) :=
        ENNReal.rpow_le_rpow hlint (by positivity)
    _ = ((C : ℝ≥0∞) ^ pr) ^ (1 / pr) *
          (∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) ^ (1 / pr) :=
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    _ = (C : ℝ≥0∞) * (∫⁻ x : AddCircle (1 : ℝ), ‖f x‖ₑ ^ pr ∂haarAddCircle) ^ (1 / pr) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hpr_pos.ne', ENNReal.rpow_one]

/-! ### 5. Period Rescaling from `AddCircle 1` to `AddCircle T` -/

private lemma measurePreserving_homeomorphAddCircle {T : ℝ} [hT : Fact (0 < T)] :
    MeasurePreserving
      (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
      haarAddCircle haarAddCircle := by
  let e := (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
  refine ⟨e.measurable, ?_⟩
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply e.measurable hs]
  have hT_pos : 0 < T := hT.out
  have hLHS :
      haarAddCircle (e ⁻¹' s) =
        ∫⁻ t : ℝ, (Set.Ioc (0 : ℝ) 1).indicator
          (fun t ↦ s.indicator (1 : AddCircle T → ℝ≥0∞) ((t * T : ℝ) : AddCircle T)) t := by
    rw [← lintegral_indicator_one (e.measurable hs)]
    have hvol1 : (haarAddCircle (T := (1 : ℝ))) = volume := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    rw [hvol1, ← AddCircle.lintegral_preimage 1 0 _, zero_add,
      ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht]
      have he_t : e (t : AddCircle (1 : ℝ)) = ((t * T : ℝ) : AddCircle T) := by
        change homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne'
          (t : AddCircle (1 : ℝ)) = _
        rw [homeomorphAddCircle_apply_mk, inv_one, one_mul]
      by_cases hmem : ((t * T : ℝ) : AddCircle T) ∈ s
      · have hmem' : (t : AddCircle (1 : ℝ)) ∈ e ⁻¹' s := by simpa [he_t] using hmem
        rw [Set.indicator_of_mem hmem', Set.indicator_of_mem hmem]
        simp only [Pi.one_apply]
      · have hmem' : (t : AddCircle (1 : ℝ)) ∉ e ⁻¹' s := by simpa [he_t] using hmem
        rw [Set.indicator_of_notMem hmem', Set.indicator_of_notMem hmem]
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht]
  let g : ℝ → ℝ≥0∞ :=
    (Set.Ioc (0 : ℝ) T).indicator (fun u ↦ s.indicator (1 : AddCircle T → ℝ≥0∞) (u : AddCircle T))
  have hg_meas : Measurable g :=
    ((measurable_const.indicator hs).comp AddCircle.measurable_mk').indicator measurableSet_Ioc
  have hg_eq1 : ∫⁻ u : ℝ, g u = ENNReal.ofReal T * haarAddCircle (e ⁻¹' s) := by
    have hsmul : ENNReal.ofReal T • Measure.map (· * T) volume = volume := by
      simpa [abs_of_pos hT_pos] using Real.smul_map_volume_mul_right hT_pos.ne'
    conv_lhs => rw [← hsmul]
    rw [lintegral_smul_measure, lintegral_map hg_meas (measurable_mul_const T), hLHS]
    congr 1
    refine lintegral_congr fun t ↦ ?_
    dsimp only [g]
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · have htT : t * T ∈ Set.Ioc (0 : ℝ) T := by
        rw [Set.mem_Ioc] at ht ⊢
        exact ⟨mul_pos ht.1 hT_pos, (mul_le_iff_le_one_left hT_pos).mpr ht.2⟩
      rw [Set.indicator_of_mem htT, Set.indicator_of_mem ht]
    · have htT : t * T ∉ Set.Ioc (0 : ℝ) T := by
        rw [Set.mem_Ioc] at ht ⊢
        intro ⟨h1, h2⟩
        exact ht ⟨pos_of_mul_pos_left h1 hT_pos.le, (mul_le_iff_le_one_left hT_pos).mp h2⟩
      rw [Set.indicator_of_notMem htT, Set.indicator_of_notMem ht]
  have hg_eq2 : ∫⁻ u : ℝ, g u = ENNReal.ofReal T * haarAddCircle s := by
    dsimp only [g]
    rw [lintegral_indicator measurableSet_Ioc,
      show Set.Ioc (0 : ℝ) T = Set.Ioc (0 : ℝ) (0 + T) by rw [zero_add],
      AddCircle.lintegral_preimage T 0 _, AddCircle.volume_eq_smul_haarAddCircle,
      lintegral_smul_measure, lintegral_indicator_one hs, smul_eq_mul]
  have heq : ENNReal.ofReal T * haarAddCircle (e ⁻¹' s) = ENNReal.ofReal T * haarAddCircle s :=
    hg_eq1.symm.trans hg_eq2
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hT_pos).ne' ENNReal.ofReal_ne_top).mp heq

private lemma fourier_homeomorphAddCircle {T : ℝ} [hT : Fact (0 < T)] (k : ℤ)
    (y : AddCircle (1 : ℝ)) :
    AddCircle.fourier (T := T) k
        ((homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv y) =
      AddCircle.fourier (T := (1 : ℝ)) k y := by
  refine QuotientAddGroup.induction_on y fun t ↦ ?_
  change AddCircle.fourier (T := T) k
      (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne' (t : AddCircle (1 : ℝ))) = _
  rw [homeomorphAddCircle_apply_mk, inv_one, one_mul, AddCircle.fourier_coe_apply,
    AddCircle.fourier_coe_apply]
  congr 1
  have hTc : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.out.ne'
  push_cast
  field_simp [hTc]

/-- **Periodic Carleson–Hunt $L^p$ maximal bound** on `AddCircle T` (`[Fact (0 < T)]`) for every
`1 < p < ∞`, proved by transference from the real-line Carleson operator. -/
theorem eLpNorm_iSup_circlePartialSum_le
    {T : ℝ} [hT : Fact (0 < T)] {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ f : AddCircle T → ℂ, MemLp f p haarAddCircle →
      eLpNorm (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ)
          p haarAddCircle ≤
        C * eLpNorm f p haarAddCircle := by
  obtain ⟨C, hC⟩ := eLpNorm_iSup_circlePartialSum_one_le hp hp_top
  refine ⟨C, fun f hf ↦ ?_⟩
  let e := (homeomorphAddCircle (1 : ℝ) T one_ne_zero hT.out.ne').toMeasurableEquiv
  have he_mp : MeasurePreserving e haarAddCircle haarAddCircle :=
    measurePreserving_homeomorphAddCircle
  have hfe_mem : MemLp (f ∘ e) p haarAddCircle :=
    hf.comp_measurePreserving he_mp
  have hcoeff : ∀ k : ℤ, AddCircle.fourierCoeff (f ∘ e) k = AddCircle.fourierCoeff f k :=
    fun k ↦ by
      rw [AddCircle.fourierCoeff, AddCircle.fourierCoeff]
      have hfun : (fun y : AddCircle (1 : ℝ) ↦
          AddCircle.fourier (T := (1 : ℝ)) (-k) y • (f ∘ e) y) =
          fun y : AddCircle (1 : ℝ) ↦ AddCircle.fourier (T := T) (-k) (e y) • f (e y) := by
        ext y
        exact congrArg (· • f (e y)) (fourier_homeomorphAddCircle (-k) y).symm
      rw [hfun]
      exact he_mp.integral_comp'
        (fun x : AddCircle T ↦ AddCircle.fourier (T := T) (-k) x • f x)
  have hpsum : ∀ (N : ℕ) (y : AddCircle (1 : ℝ)),
      circlePartialSum N (f ∘ e) y = circlePartialSum N f (e y) := fun N y ↦ by
    simp only [circlePartialSum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hcoeff k, fourier_homeomorphAddCircle k y]
  have hmax_comp :
      (fun y : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circlePartialSum N (f ∘ e) y‖ₑ) =
        (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ∘ e := by
    ext y
    simp only [Function.comp_apply, hpsum]
  have hmax_asm :
      AEStronglyMeasurable
        (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) haarAddCircle :=
    (measurable_iSup_circlePartialSum f).aestronglyMeasurable
  calc eLpNorm (fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ)
          p haarAddCircle
      = eLpNorm ((fun x : AddCircle T ↦ ⨆ N : ℕ, ‖circlePartialSum N f x‖ₑ) ∘ e)
          p haarAddCircle := (eLpNorm_comp_measurePreserving hmax_asm he_mp).symm
    _ = eLpNorm (fun y : AddCircle (1 : ℝ) ↦ ⨆ N : ℕ, ‖circlePartialSum N (f ∘ e) y‖ₑ)
          p haarAddCircle := by rw [← hmax_comp]
    _ ≤ C * eLpNorm (f ∘ e) p haarAddCircle := hC (f ∘ e) hfe_mem
    _ = C * eLpNorm f p haarAddCircle := by
        rw [eLpNorm_comp_measurePreserving hf.aestronglyMeasurable he_mp]

end CarlesonHunt

end
