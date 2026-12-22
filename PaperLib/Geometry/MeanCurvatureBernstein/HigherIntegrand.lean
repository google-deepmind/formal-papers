module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.PDE.Ellipticity.Basic

/-!
# Smooth Uniformly Elliptic Truncation of the Area Integrand

Constructs a `C^∞` radially symmetric, globally uniformly elliptic, strongly convex truncation
`truncAreaIntegrand M : EuclideanSpace ℝ (Fin n) → ℝ` of the graphical area integrand
`p ↦ √(1 + ‖p‖²)` that agrees identically with `√(1 + ‖p‖²)` on `{p | ‖p‖ ≤ M}`.

## Main declarations
- `TauCeti.truncEllipticityConst`: explicit positive ellipticity lower bound `(M² + 2)^(-3/2)`.
- `TauCeti.truncAreaIntegrand`: smooth truncated area integrand `φ_M(‖p‖²)`.
- `TauCeti.truncAreaGrad`: gradient `∇ F_M(p) = g_M(‖p‖²) • p`.
- `TauCeti.truncAreaHessMatrix`: Hessian matrix `D² F_M(p)`.
- `TauCeti.truncAreaHessMatrix_uniformlyEllipticOn`: global uniform ellipticity on `ℝⁿ`.
- `TauCeti.truncAreaGrad_lipschitz`, `TauCeti.truncAreaGrad_strong_monotone`,
  `TauCeti.truncAreaIntegrand_midpoint_strong_convex`,
  `TauCeti.truncAreaIntegrand_quadratic_bounds`,
  `TauCeti.matrixBilinearForm_truncAreaHessMatrix_exists_lipschitzWith`.
-/

public section

open Filter Set Topology MeasureTheory
open scoped ContDiff Gradient Matrix NNReal RealInnerProductSpace

namespace TauCeti

section ScalarProfile

/-- Smooth antitone cutoff equal to `1` on `(-∞, M²]` and `0` on `[M² + 1, ∞)`. -/
noncomputable def truncRho (M t : ℝ) : ℝ :=
  Real.smoothTransition (M ^ 2 + 1 - t)

/-- Smooth integral `ψ_M(s) = ∫_0^s ρ_M(t) dt`, equal to `s` on `(-∞, M²]` and bounded by
`M² + 1` on `[0, ∞)`. -/
noncomputable def truncPsi (M s : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..s, truncRho M t

/-- Smooth radial gradient weight `g_M(s) = (1 + ψ_M(s))^(-1/2)`. -/
noncomputable def truncG (M s : ℝ) : ℝ :=
  (1 + truncPsi M s) ^ (-(1 / 2 : ℝ))

/-- Smooth radial area profile `φ_M(s) = 1 + (1 / 2) ∫_0^s g_M(t) dt`. -/
noncomputable def truncPhi (M s : ℝ) : ℝ :=
  1 + (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..s, truncG M t

/-- Explicit uniform ellipticity lower bound `(M² + 2)^(-3/2)` for the truncated area integrand. -/
noncomputable def truncEllipticityConst (M : ℝ) : ℝ :=
  (M ^ 2 + 2) ^ (-(3 / 2 : ℝ))

theorem truncRho_contDiff (M : ℝ) : ContDiff ℝ ∞ (truncRho M) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem truncRho_continuous (M : ℝ) : Continuous (truncRho M) :=
  (truncRho_contDiff M).continuous

theorem truncRho_antitone (M : ℝ) : Antitone (truncRho M) := by
  intro a b hab
  exact Real.smoothTransition.monotone (by linarith)

theorem truncRho_nonneg (M t : ℝ) : 0 ≤ truncRho M t :=
  Real.smoothTransition.nonneg _

theorem truncRho_le_one (M t : ℝ) : truncRho M t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem truncRho_eq_one_of_le {M t : ℝ} (ht : t ≤ M ^ 2) : truncRho M t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem truncRho_eq_zero_of_ge {M t : ℝ} (ht : M ^ 2 + 1 ≤ t) : truncRho M t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

@[simp] theorem truncPsi_zero (M : ℝ) : truncPsi M 0 = 0 := by
  simp [truncPsi]

theorem hasDerivAt_truncPsi (M s : ℝ) : HasDerivAt (truncPsi M) (truncRho M s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((truncRho_continuous M).intervalIntegrable 0 s)
    ((truncRho_continuous M).stronglyMeasurableAtFilter volume (𝓝 s))
    (truncRho_continuous M).continuousAt

theorem deriv_truncPsi (M s : ℝ) : deriv (truncPsi M) s = truncRho M s :=
  (hasDerivAt_truncPsi M s).deriv

theorem truncPsi_contDiff (M : ℝ) : ContDiff ℝ ∞ (truncPsi M) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_truncPsi M s).differentiableAt, ?_⟩
  have h : deriv (truncPsi M) = truncRho M := funext (deriv_truncPsi M)
  rw [h]
  exact truncRho_contDiff M

theorem truncPsi_eq_self {M s : ℝ} (hs : s ≤ M ^ 2) : truncPsi M s = s := by
  unfold truncPsi
  have hcongr : ∀ t ∈ uIcc (0 : ℝ) s, truncRho M t = 1 := by
    intro t ht
    apply truncRho_eq_one_of_le
    rcases le_total 0 s with h0s | hs0
    · rw [uIcc_of_le h0s] at ht; linarith [ht.2]
    · rw [uIcc_of_ge hs0] at ht; nlinarith [ht.2]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const]
  simp

theorem truncPsi_nonneg {M s : ℝ} (hs : 0 ≤ s) : 0 ≤ truncPsi M s :=
  intervalIntegral.integral_nonneg hs fun t _ ↦ truncRho_nonneg M t

theorem truncPsi_le {M s : ℝ} (hs : 0 ≤ s) : truncPsi M s ≤ M ^ 2 + 1 := by
  by_cases hle : s ≤ M ^ 2 + 1
  · calc truncPsi M s
        = ∫ t in (0 : ℝ)..s, truncRho M t := rfl
      _ ≤ ∫ _t in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs
            ((truncRho_continuous M).intervalIntegrable 0 s)
            intervalIntegrable_const (fun t _ ↦ truncRho_le_one M t)
      _ = s := by simp
      _ ≤ M ^ 2 + 1 := hle
  · push Not at hle
    have hsplit : truncPsi M s =
        (∫ t in (0 : ℝ)..(M ^ 2 + 1), truncRho M t) +
        (∫ t in (M ^ 2 + 1)..s, truncRho M t) := by
      unfold truncPsi
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((truncRho_continuous M).intervalIntegrable 0 (M ^ 2 + 1))
        ((truncRho_continuous M).intervalIntegrable (M ^ 2 + 1) s)).symm
    have hzero : ∫ t in (M ^ 2 + 1)..s, truncRho M t = 0 := by
      have hcongr : ∀ t ∈ uIcc (M ^ 2 + 1) s, truncRho M t = 0 := by
        intro t ht
        rw [uIcc_of_le hle.le] at ht
        exact truncRho_eq_zero_of_ge ht.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    have hbound : ∫ t in (0 : ℝ)..(M ^ 2 + 1), truncRho M t ≤ M ^ 2 + 1 := by
      calc ∫ t in (0 : ℝ)..(M ^ 2 + 1), truncRho M t
          ≤ ∫ _t in (0 : ℝ)..(M ^ 2 + 1), (1 : ℝ) :=
            intervalIntegral.integral_mono_on (by positivity)
              ((truncRho_continuous M).intervalIntegrable 0 (M ^ 2 + 1))
              intervalIntegrable_const (fun t _ ↦ truncRho_le_one M t)
        _ = M ^ 2 + 1 := by simp
    linarith

theorem truncPsi_eq_const_of_ge {M s : ℝ} (hs : M ^ 2 + 1 ≤ s) :
    truncPsi M s = truncPsi M (M ^ 2 + 1) := by
  have hsplit : truncPsi M s =
      truncPsi M (M ^ 2 + 1) + ∫ t in (M ^ 2 + 1)..s, truncRho M t := by
    unfold truncPsi
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((truncRho_continuous M).intervalIntegrable 0 (M ^ 2 + 1))
      ((truncRho_continuous M).intervalIntegrable (M ^ 2 + 1) s)).symm
  have hzero : ∫ t in (M ^ 2 + 1)..s, truncRho M t = 0 := by
    have hcongr : ∀ t ∈ uIcc (M ^ 2 + 1) s, truncRho M t = 0 := by
      intro t ht
      rw [uIcc_of_le hs] at ht
      exact truncRho_eq_zero_of_ge ht.1
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  linarith

theorem mul_truncRho_le_truncPsi {M s : ℝ} (hs : 0 ≤ s) :
    s * truncRho M s ≤ truncPsi M s := by
  calc s * truncRho M s
      = ∫ _t in (0 : ℝ)..s, truncRho M s := by simp
    _ ≤ ∫ t in (0 : ℝ)..s, truncRho M t :=
        intervalIntegral.integral_mono_on hs
          intervalIntegrable_const
          ((truncRho_continuous M).intervalIntegrable 0 s)
          (fun t ht ↦ truncRho_antitone M ht.2)
    _ = truncPsi M s := rfl

theorem one_add_truncPsi_pos {M s : ℝ} (hs : -1 < s) : 0 < 1 + truncPsi M s := by
  rcases le_or_gt s 0 with hle | hgt
  · rw [truncPsi_eq_self (hle.trans (sq_nonneg M))]; linarith
  · linarith [truncPsi_nonneg (M := M) hgt.le]

theorem truncG_eq_of_le {M s : ℝ} (hs : s ≤ M ^ 2) :
    truncG M s = (1 + s) ^ (-(1 / 2 : ℝ)) := by
  rw [truncG, truncPsi_eq_self hs]

theorem truncG_eq_inv_sqrt {M s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ M ^ 2) :
    truncG M s = (√(1 + s))⁻¹ := by
  rw [truncG_eq_of_le hs, Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]

theorem truncG_pos {M s : ℝ} (hs : -1 < s) : 0 < truncG M s :=
  Real.rpow_pos_of_pos (one_add_truncPsi_pos hs) _

theorem truncG_le_one {M s : ℝ} (hs : 0 ≤ s) : truncG M s ≤ 1 := by
  unfold truncG
  have h1 : (1 : ℝ) ≤ 1 + truncPsi M s := by linarith [truncPsi_nonneg (M := M) hs]
  have := Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  simpa using this

theorem truncG_eq_const_of_ge {M s : ℝ} (hs : M ^ 2 + 1 ≤ s) :
    truncG M s = truncG M (M ^ 2 + 1) := by
  simp only [truncG, truncPsi_eq_const_of_ge hs]

theorem hasDerivAt_truncG {M s : ℝ} (hs : -1 < s) :
    HasDerivAt (truncG M)
      (-(1 / 2 : ℝ) * (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) * truncRho M s) s := by
  have hpos : 0 < 1 + truncPsi M s := one_add_truncPsi_pos hs
  have h1 : HasDerivAt (fun t ↦ 1 + truncPsi M t) (truncRho M s) s := by
    simpa using (hasDerivAt_const s (1 : ℝ)).fun_add (hasDerivAt_truncPsi M s)
  have h2 := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne')).comp s h1
  dsimp only [Function.comp_def] at h2
  have hval : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
  rw [hval] at h2
  exact h2

theorem deriv_truncG {M s : ℝ} (hs : -1 < s) :
    deriv (truncG M) s = -(1 / 2 : ℝ) * (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) * truncRho M s :=
  (hasDerivAt_truncG hs).deriv

theorem deriv_truncG_nonpos {M s : ℝ} (hs : -1 < s) : deriv (truncG M) s ≤ 0 := by
  rw [deriv_truncG hs]
  have h1 : 0 < (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos (one_add_truncPsi_pos hs) _
  have h2 : 0 ≤ truncRho M s := truncRho_nonneg M s
  nlinarith

theorem deriv_truncG_eq_zero_of_ge {M s : ℝ} (hs : M ^ 2 + 1 ≤ s) :
    deriv (truncG M) s = 0 := by
  have hgt : -1 < s := by nlinarith
  rw [deriv_truncG hgt, truncRho_eq_zero_of_ge hs, mul_zero]

theorem truncG_contDiffOn (M : ℝ) : ContDiffOn ℝ ∞ (truncG M) (Ioi (-1 : ℝ)) := by
  intro s hs
  have hpos : 0 < 1 + truncPsi M s := one_add_truncPsi_pos hs
  have hinner : ContDiffAt ℝ ∞ (fun t ↦ 1 + truncPsi M t) s :=
    contDiffAt_const.add (truncPsi_contDiff M).contDiffAt
  have hcomp : ContDiffAt ℝ ∞ (truncG M) s := by
    change ContDiffAt ℝ ∞ ((fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) ∘ fun t ↦ 1 + truncPsi M t) s
    exact (Real.contDiffAt_rpow_const_of_ne (p := -(1 / 2 : ℝ)) hpos.ne').comp s hinner
  exact hcomp.contDiffWithinAt

theorem truncEllipticityConst_pos (M : ℝ) : 0 < truncEllipticityConst M :=
  Real.rpow_pos_of_pos (by positivity) _

theorem truncEllipticityConst_le_one (M : ℝ) : truncEllipticityConst M ≤ 1 := by
  unfold truncEllipticityConst
  have h1 : (1 : ℝ) ≤ M ^ 2 + 2 := by nlinarith
  have := Real.rpow_le_rpow_of_nonpos zero_lt_one h1 (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  simpa using this

theorem truncEllipticityConst_le_radial_deriv {M s : ℝ} (hs : 0 ≤ s) :
    truncEllipticityConst M ≤ truncG M s + 2 * s * deriv (truncG M) s := by
  have hs1 : -1 < s := by linarith
  have hpos : 0 < 1 + truncPsi M s := one_add_truncPsi_pos hs1
  have hle : 1 + truncPsi M s ≤ M ^ 2 + 2 := by linarith [truncPsi_le (M := M) hs]
  have hpow_ge : truncEllipticityConst M ≤ (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have hpow_split : (1 + truncPsi M s) ^ (-(1 / 2 : ℝ)) =
      (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) * (1 + truncPsi M s) := by
    conv_rhs => arg 2; rw [← Real.rpow_one (1 + truncPsi M s)]
    rw [← Real.rpow_add hpos]
    norm_num
  have hfactor : truncG M s + 2 * s * deriv (truncG M) s =
      (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) * (1 + truncPsi M s - s * truncRho M s) := by
    rw [truncG, deriv_truncG hs1, hpow_split]; ring
  have hge1 : 1 ≤ 1 + truncPsi M s - s * truncRho M s := by
    linarith [mul_truncRho_le_truncPsi (M := M) hs]
  have hpow_pos : 0 < (1 + truncPsi M s) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hpos _
  rw [hfactor]
  nlinarith

@[simp] theorem truncPhi_zero (M : ℝ) : truncPhi M 0 = 1 := by
  simp [truncPhi]

theorem hasDerivAt_truncPhi {M s : ℝ} (hs : -1 < s) :
    HasDerivAt (truncPhi M) ((1 / 2 : ℝ) * truncG M s) s := by
  have hcont_on : ContinuousOn (truncG M) (Ioi (-1 : ℝ)) := (truncG_contDiffOn M).continuousOn
  have hsub : uIcc (0 : ℝ) s ⊆ Ioi (-1 : ℝ) := by
    intro t ht
    rcases le_total 0 s with h0s | hs0
    · rw [uIcc_of_le h0s] at ht; change -1 < t; linarith [ht.1]
    · rw [uIcc_of_ge hs0] at ht; change -1 < t; linarith [ht.1]
  have hint : IntervalIntegrable (truncG M) volume 0 s :=
    (hcont_on.mono hsub).intervalIntegrable
  have hcont_at : ContinuousAt (truncG M) s :=
    hcont_on.continuousAt (isOpen_Ioi.mem_nhds hs)
  have hmeas : StronglyMeasurableAtFilter (truncG M) (𝓝 s) volume :=
    hcont_on.stronglyMeasurableAtFilter isOpen_Ioi s hs
  have hd_int := intervalIntegral.integral_hasDerivAt_right hint hmeas hcont_at
  have hmul := hd_int.const_mul (1 / 2 : ℝ)
  have hadd := (hasDerivAt_const s (1 : ℝ)).fun_add hmul
  unfold truncPhi
  simpa only [zero_add] using hadd

theorem deriv_truncPhi {M s : ℝ} (hs : -1 < s) :
    deriv (truncPhi M) s = (1 / 2 : ℝ) * truncG M s :=
  (hasDerivAt_truncPhi hs).deriv

theorem truncPhi_contDiffOn (M : ℝ) : ContDiffOn ℝ ∞ (truncPhi M) (Ioi (-1 : ℝ)) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun s hs ↦ (hasDerivAt_truncPhi hs).differentiableAt.differentiableWithinAt, ?_⟩
  refine ((contDiffOn_const (c := (1 / 2 : ℝ))).mul (truncG_contDiffOn M)).congr fun s hs ↦ ?_
  exact deriv_truncPhi hs

theorem truncPhi_eq_sqrt_of_le {M s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ M ^ 2) :
    truncPhi M s = √(1 + s) := by
  let f : ℝ → ℝ := fun t ↦ truncPhi M t - √(1 + t)
  have hdiff : ∀ t ∈ Icc (0 : ℝ) s, HasDerivAt f 0 t := by
    intro t ht
    have ht1 : -1 < t := by linarith [ht.1]
    have hpos : 0 < 1 + t := by linarith [ht.1]
    have hd1 : HasDerivAt (truncPhi M) ((1 / 2 : ℝ) * truncG M t) t := hasDerivAt_truncPhi ht1
    have hd2 : HasDerivAt (fun x ↦ √(1 + x)) (1 / (2 * √(1 + t))) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp t hlin
      dsimp only [Function.comp_def] at hcomp
      simpa using hcomp
    have hsub_d := hd1.sub hd2
    convert hsub_d using 1
    rw [truncG_eq_inv_sqrt ht.1 (ht.2.trans hs)]
    have hsq_pos : 0 < √(1 + t) := Real.sqrt_pos.mpr hpos
    field_simp [hsq_pos.ne']; ring
  have hf_eq : f s = f 0 := by
    rcases eq_or_lt_of_le hs0 with rfl | hlt
    · rfl
    · obtain ⟨c, hc_mem, hc⟩ := exists_deriv_eq_slope f hlt
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      have hdc : deriv f c = 0 := (hdiff c (Ioo_subset_Icc_self hc_mem)).deriv
      rw [hdc] at hc
      have hne : s - 0 ≠ 0 := by linarith
      have hnum : f s - f 0 = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hne
      linarith
  have hf0 : f 0 = 0 := by simp [f]
  linarith [show truncPhi M s - √(1 + s) = 0 by linarith]

theorem truncPhi_le_one_add_half {M s : ℝ} (hs : 0 ≤ s) :
    truncPhi M s ≤ 1 + (1 / 2 : ℝ) * s := by
  have hcont_on : ContinuousOn (truncG M) (Ioi (-1 : ℝ)) := (truncG_contDiffOn M).continuousOn
  have hsub : uIcc (0 : ℝ) s ⊆ Ioi (-1 : ℝ) := by
    intro t ht; rw [uIcc_of_le hs] at ht; change -1 < t; linarith [ht.1]
  have hint : IntervalIntegrable (truncG M) volume 0 s := (hcont_on.mono hsub).intervalIntegrable
  have hmono : ∫ t in (0 : ℝ)..s, truncG M t ≤ s := by
    calc ∫ t in (0 : ℝ)..s, truncG M t
        ≤ ∫ _t in (0 : ℝ)..s, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hs hint intervalIntegrable_const
            fun t ht ↦ truncG_le_one ht.1
      _ = s := by simp
  unfold truncPhi; linarith

end ScalarProfile

section VectorIntegrand

variable {n : ℕ}

/-- Smooth uniformly elliptic truncation `F_M(p) = φ_M(‖p‖²)` of the area integrand on `ℝⁿ`. -/
noncomputable def truncAreaIntegrand (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  truncPhi M (‖p‖ ^ 2)

/-- Gradient vector `∇ F_M(p) = g_M(‖p‖²) • p` of the truncated area integrand on `ℝⁿ`. -/
noncomputable def truncAreaGrad (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  truncG M (‖p‖ ^ 2) • p

/-- Hessian matrix `D² F_M(p)_{ij} = g_M(‖p‖²) δ_{ij} + 2 g_M'(‖p‖²) p_i p_j` on `ℝⁿ`. -/
noncomputable def truncAreaHessMatrix (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then truncG M (‖p‖ ^ 2) else 0) +
      2 * deriv (truncG M) (‖p‖ ^ 2) * p i * p j

@[simp] theorem truncAreaIntegrand_zero (M : ℝ) :
    truncAreaIntegrand (n := n) M 0 = 1 := by
  simp [truncAreaIntegrand]

@[simp] theorem truncAreaGrad_zero (M : ℝ) :
    truncAreaGrad (n := n) M 0 = 0 := by
  simp [truncAreaGrad]

theorem truncAreaHessMatrix_apply (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    truncAreaHessMatrix M p i j =
      (if i = j then truncG M (‖p‖ ^ 2) else 0) +
        2 * deriv (truncG M) (‖p‖ ^ 2) * p i * p j := by
  rw [truncAreaHessMatrix]; rfl

theorem truncAreaHessMatrix_isSymm (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    (truncAreaHessMatrix M p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, truncAreaHessMatrix_apply, eq_comm]
  ring

private lemma contDiff_norm_sq_euc :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖ ^ 2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) ↦ ‖p‖ ^ 2) = fun p ↦ ∑ i : Fin n, p i ^ 2 := by
    ext p; exact EuclideanSpace.real_norm_sq_eq p
  rw [heq]
  exact ContDiff.sum fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.pow 2

private lemma hasFDerivAt_norm_sq_euc (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ ‖q‖ ^ 2) (innerSL ℝ ((2 : ℝ) • p)) p := by
  have h := (hasFDerivAt_id p).inner ℝ (hasFDerivAt_id p)
  dsimp only [id_eq] at h
  have heq : (fun q : EuclideanSpace ℝ (Fin n) ↦ ⟪q, q⟫) = fun q ↦ ‖q‖ ^ 2 := by
    ext q; exact real_inner_self_eq_norm_sq q
  rw [heq] at h
  refine h.congr_fderiv ?_
  ext ξ
  simp [real_inner_comm]; ring

theorem truncAreaIntegrand_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (truncAreaIntegrand (n := n) M) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hmem : ‖p‖ ^ 2 ∈ Ioi (-1 : ℝ) := by
    change -1 < ‖p‖ ^ 2; linarith [sq_nonneg ‖p‖]
  change ContDiffAt ℝ ∞ (truncPhi M ∘ fun q : EuclideanSpace ℝ (Fin n) ↦ ‖q‖ ^ 2) p
  exact ((truncPhi_contDiffOn M).contDiffAt (isOpen_Ioi.mem_nhds hmem)).comp p
    contDiff_norm_sq_euc.contDiffAt

theorem truncAreaGrad_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (truncAreaGrad (n := n) M) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hmem : ‖p‖ ^ 2 ∈ Ioi (-1 : ℝ) := by
    change -1 < ‖p‖ ^ 2; linarith [sq_nonneg ‖p‖]
  have hg : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ↦ truncG M (‖q‖ ^ 2)) p := by
    change ContDiffAt ℝ ∞ (truncG M ∘ fun q : EuclideanSpace ℝ (Fin n) ↦ ‖q‖ ^ 2) p
    exact ((truncG_contDiffOn M).contDiffAt (isOpen_Ioi.mem_nhds hmem)).comp p
      contDiff_norm_sq_euc.contDiffAt
  exact hg.smul contDiffAt_id

theorem truncAreaHessMatrix_entry_contDiff (M : ℝ) (i j : Fin n) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦ truncAreaHessMatrix M p i j) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  have hmem : ‖p‖ ^ 2 ∈ Ioi (-1 : ℝ) := by
    change -1 < ‖p‖ ^ 2; linarith [sq_nonneg ‖p‖]
  have hg : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ↦ truncG M (‖q‖ ^ 2)) p := by
    change ContDiffAt ℝ ∞ (truncG M ∘ fun q : EuclideanSpace ℝ (Fin n) ↦ ‖q‖ ^ 2) p
    exact ((truncG_contDiffOn M).contDiffAt (isOpen_Ioi.mem_nhds hmem)).comp p
      contDiff_norm_sq_euc.contDiffAt
  have hdg_on : ContDiffOn ℝ ∞ (deriv (truncG M)) (Ioi (-1 : ℝ)) :=
    (truncG_contDiffOn M).deriv_of_isOpen isOpen_Ioi (by simp)
  have hdg : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) ↦ deriv (truncG M) (‖q‖ ^ 2)) p := by
    change ContDiffAt ℝ ∞ (deriv (truncG M) ∘ fun q : EuclideanSpace ℝ (Fin n) ↦ ‖q‖ ^ 2) p
    exact (hdg_on.contDiffAt (isOpen_Ioi.mem_nhds hmem)).comp p contDiff_norm_sq_euc.contDiffAt
  have h1 : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) ↦ if i = j then truncG M (‖q‖ ^ 2) else 0) p := by
    by_cases hij : i = j
    · simpa [hij] using hg
    · simpa [hij] using contDiffAt_const
  have h2 : ContDiffAt ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin n) ↦
        2 * deriv (truncG M) (‖q‖ ^ 2) * q i * q j) p :=
    (((contDiffAt_const.mul hdg).mul
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt).mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt)
  exact h1.add h2

theorem hasFDerivAt_truncAreaIntegrand (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (truncAreaIntegrand M) (innerSL ℝ (truncAreaGrad M p)) p := by
  have hmem : -1 < ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p‖]
  have hcomp := (hasDerivAt_truncPhi (M := M) hmem).comp_hasFDerivAt p (hasFDerivAt_norm_sq_euc p)
  refine hcomp.congr_fderiv ?_
  ext ξ
  simp [truncAreaGrad, smul_eq_mul]; ring

theorem hasGradientAt_truncAreaIntegrand (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (truncAreaIntegrand M) (truncAreaGrad M p) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (hasFDerivAt_truncAreaIntegrand M p).congr_fderiv (by ext ξ; rfl)

theorem gradient_truncAreaIntegrand (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ∇ (truncAreaIntegrand M) p = truncAreaGrad M p :=
  (hasGradientAt_truncAreaIntegrand M p).gradient

theorem hasFDerivAt_truncAreaGrad (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (truncAreaGrad M)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p)) p := by
  have hmem : -1 < ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p‖]
  have hg_d : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ truncG M (‖q‖ ^ 2))
      (deriv (truncG M) (‖p‖ ^ 2) • innerSL ℝ ((2 : ℝ) • p)) p := by
    have hdg : HasDerivAt (truncG M) (deriv (truncG M) (‖p‖ ^ 2)) (‖p‖ ^ 2) := by
      rw [deriv_truncG hmem]; exact hasDerivAt_truncG hmem
    exact hdg.comp_hasFDerivAt p (hasFDerivAt_norm_sq_euc p)
  have hsmul := hg_d.smul (hasFDerivAt_id p)
  refine hsmul.congr_fderiv ?_
  ext ξ i
  have hmul : (Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) ξ) i =
      ∑ j : Fin n, truncAreaHessMatrix M p i j * ξ j := by
    change (truncAreaHessMatrix M p *ᵥ ξ.ofLp) i = _
    rfl
  rw [hmul]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, inner_smul_left, PiLp.inner_apply,
    RCLike.conj_to_real, RCLike.inner_apply, id_eq]
  have hsplit : ∑ j : Fin n, truncAreaHessMatrix M p i j * ξ j =
      truncG M (‖p‖ ^ 2) * ξ i +
      2 * deriv (truncG M) (‖p‖ ^ 2) * p i * ∑ j : Fin n, ξ j * p j := by
    have h1 : ∑ j : Fin n, truncAreaHessMatrix M p i j * ξ j =
        (∑ j : Fin n, if i = j then truncG M (‖p‖ ^ 2) * ξ j else 0) +
        ∑ j : Fin n, (2 * deriv (truncG M) (‖p‖ ^ 2) * p i) * (ξ j * p j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [truncAreaHessMatrix_apply]
      split_ifs <;> ring
    rw [h1, Finset.sum_ite_eq, ← Finset.mul_sum]
    simp
  rw [hsplit]; ring

theorem truncAreaIntegrand_eq_sqrt {M : ℝ} {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ^ 2 ≤ M ^ 2) :
    truncAreaIntegrand M p = √(1 + ‖p‖ ^ 2) :=
  truncPhi_eq_sqrt_of_le (sq_nonneg ‖p‖) hp

theorem truncAreaGrad_eq {M : ℝ} {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ^ 2 ≤ M ^ 2) :
    truncAreaGrad M p = (√(1 + ‖p‖ ^ 2))⁻¹ • p := by
  rw [truncAreaGrad, truncG_eq_inv_sqrt (sq_nonneg ‖p‖) hp]

theorem truncAreaHessMatrix_eq {M : ℝ} {p : EuclideanSpace ℝ (Fin n)} (hp : ‖p‖ ^ 2 ≤ M ^ 2) :
    truncAreaHessMatrix M p = (√(1 + ‖p‖ ^ 2))⁻¹ • invGraphMetricMatrix p := by
  ext i j
  have hpos : 0 < 1 + ‖p‖ ^ 2 := by positivity
  have hm : -1 < ‖p‖ ^ 2 := by linarith
  rw [truncAreaHessMatrix_apply, Matrix.smul_apply, smul_eq_mul, invGraphMetricMatrix_apply,
    truncG_eq_inv_sqrt (sq_nonneg ‖p‖) hp, deriv_truncG hm, truncPsi_eq_self hp,
    truncRho_eq_one_of_le hp]
  have hpow : (1 + ‖p‖ ^ 2) ^ (-(3 / 2 : ℝ)) = (√(1 + ‖p‖ ^ 2))⁻¹ / (1 + ‖p‖ ^ 2) := by
    conv_rhs =>
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le, div_eq_mul_inv,
        ← Real.rpow_neg_one (1 + ‖p‖ ^ 2), ← Real.rpow_add hpos]
    norm_num
  rw [hpow]
  split_ifs <;> ring

theorem truncAreaHessMatrix_dot_mulVec (M : ℝ) (p η ξ : EuclideanSpace ℝ (Fin n)) :
    η.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ ξ.ofLp) =
      truncG M (‖p‖ ^ 2) * ⟪η, ξ⟫ +
        2 * deriv (truncG M) (‖p‖ ^ 2) * ⟪p, η⟫ * ⟪p, ξ⟫ := by
  have hinner (a b : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n, a i * b i = ⟪a, b⟫ := by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  have hrow (i : Fin n) : η i * (truncAreaHessMatrix M p *ᵥ ξ.ofLp) i =
      truncG M (‖p‖ ^ 2) * (η i * ξ i) +
      (2 * deriv (truncG M) (‖p‖ ^ 2) * ⟪p, ξ⟫) * (p i * η i) := by
    change η i * (∑ j : Fin n, truncAreaHessMatrix M p i j * ξ j) = _
    rw [Finset.mul_sum]
    have h1 : ∑ j : Fin n, η i * (truncAreaHessMatrix M p i j * ξ j) =
        (∑ j : Fin n, if i = j then truncG M (‖p‖ ^ 2) * (η i * ξ j) else 0) +
        (2 * deriv (truncG M) (‖p‖ ^ 2) * (p i * η i)) * ∑ j : Fin n, p j * ξ j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [truncAreaHessMatrix_apply]; split_ifs <;> ring
    rw [h1, hinner p ξ, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  change ∑ i : Fin n, η i * (truncAreaHessMatrix M p *ᵥ ξ.ofLp) i = _
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hinner η ξ, hinner p η]
  ring

theorem truncAreaHessMatrix_quad_bounds (M : ℝ) (p ξ : EuclideanSpace ℝ (Fin n)) :
    truncEllipticityConst M * ‖ξ‖ ^ 2 ≤ ξ.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ ξ.ofLp) ∧
      ξ.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ ξ.ofLp) ≤ ‖ξ‖ ^ 2 := by
  rw [truncAreaHessMatrix_dot_mulVec, real_inner_self_eq_norm_sq]
  have hm : -1 < ‖p‖ ^ 2 := by linarith [sq_nonneg ‖p‖]
  have hdg : deriv (truncG M) (‖p‖ ^ 2) ≤ 0 := deriv_truncG_nonpos hm
  have hg1 : truncG M (‖p‖ ^ 2) ≤ 1 := truncG_le_one (sq_nonneg ‖p‖)
  constructor
  · have hcs : ⟪p, ξ⟫ ^ 2 ≤ ‖p‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm p ξ
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      simpa [sq_abs, mul_pow] using h2
    have hrad := truncEllipticityConst_le_radial_deriv (M := M) (sq_nonneg ‖p‖)
    have hstep : (truncG M (‖p‖ ^ 2) + 2 * ‖p‖ ^ 2 * deriv (truncG M) (‖p‖ ^ 2)) * ‖ξ‖ ^ 2 ≤
        truncG M (‖p‖ ^ 2) * ‖ξ‖ ^ 2 +
          2 * deriv (truncG M) (‖p‖ ^ 2) * ⟪p, ξ⟫ * ⟪p, ξ⟫ := by
      nlinarith [sq_nonneg ‖ξ‖]
    nlinarith [sq_nonneg ‖ξ‖]
  · nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ⟪p, ξ⟫]

theorem truncAreaHessMatrix_abs_dot_mulVec_le (M : ℝ) (p η ξ : EuclideanSpace ℝ (Fin n)) :
    |η.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ ξ.ofLp)| ≤ ‖η‖ * ‖ξ‖ := by
  let B (x y : EuclideanSpace ℝ (Fin n)) : ℝ := x.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ y.ofLp)
  have hquad_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ B x x := by
    have h := (truncAreaHessMatrix_quad_bounds M p x).1
    exact le_trans (mul_nonneg (truncEllipticityConst_pos M).le (sq_nonneg _)) h
  have hB_lin (t : ℝ) : B (t • η + ξ) (t • η + ξ) =
      t ^ 2 * B η η + 2 * t * B η ξ + B ξ ξ := by
    simp only [B, truncAreaHessMatrix_dot_mulVec, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm ξ η]
    ring
  have hcs : B η ξ ^ 2 ≤ B η η * B ξ ξ := by
    by_cases h0 : B η η = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B η ξ + B ξ ξ := by
        intro t
        have h := hquad_nonneg (t • η + ξ)
        rw [hB_lin t, h0, mul_zero, zero_add] at h
        exact h
      have hzero : B η ξ = 0 := by
        by_contra hne
        have := hlin (-(B ξ ξ + 1) / (2 * B η ξ))
        have hcalc : 2 * (-(B ξ ξ + 1) / (2 * B η ξ)) * B η ξ + B ξ ξ = -1 := by
          field_simp [hne]; ring
        linarith
      rw [hzero, h0]; norm_num
    · have hpos : 0 < B η η := lt_of_le_of_ne (hquad_nonneg η) (Ne.symm h0)
      have h := hquad_nonneg ((-(B η ξ) / B η η) • η + ξ)
      rw [hB_lin] at h
      have hexp : (-(B η ξ) / B η η) ^ 2 * B η η +
          2 * (-(B η ξ) / B η η) * B η ξ + B ξ ξ =
          B ξ ξ - B η ξ ^ 2 / B η η := by
        field_simp [hpos.ne']; ring
      have hsub : B η ξ ^ 2 / B η η ≤ B ξ ξ := by linarith
      have hmul := (div_le_iff₀ hpos).mp hsub
      linarith [mul_comm (B η η) (B ξ ξ)]
  have hsq : |B η ξ| ^ 2 ≤ (‖η‖ * ‖ξ‖) ^ 2 := by
    rw [sq_abs, mul_pow]
    exact hcs.trans (mul_le_mul (truncAreaHessMatrix_quad_bounds M p η).2
      (truncAreaHessMatrix_quad_bounds M p ξ).2 (hquad_nonneg ξ) (sq_nonneg ‖η‖))
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))

theorem truncAreaHessMatrix_uniformlyEllipticOn {X : Type*} (Ω : Set X) (M : ℝ)
    (P : X → EuclideanSpace ℝ (Fin n)) :
    PDE.UniformlyEllipticOn Ω (fun x ↦ truncAreaHessMatrix M (P x))
      (truncEllipticityConst M) 1 := by
  rw [PDE.uniformlyEllipticOn_iff]
  refine ⟨truncEllipticityConst_pos M, truncEllipticityConst_le_one M, fun x _ ↦ ⟨?_, ?_⟩⟩
  · intro ξ
    rw [Matrix.toQuadraticForm'_apply]
    exact (truncAreaHessMatrix_quad_bounds M (P x) ξ).1
  · intro η ξ
    simpa using truncAreaHessMatrix_abs_dot_mulVec_le M (P x) η ξ

theorem norm_fderiv_truncAreaGrad_le_one (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (truncAreaGrad M) p‖ ≤ 1 := by
  rw [(hasFDerivAt_truncAreaGrad M p).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul]
  let w : EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanCLM (𝕜 := ℝ) (truncAreaHessMatrix M p) ξ
  have hw_sq : ‖w‖ ^ 2 = w.ofLp ⬝ᵥ (truncAreaHessMatrix M p *ᵥ ξ.ofLp) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin n, w i ^ 2 = ∑ i : Fin n, w i * w i
    exact Finset.sum_congr rfl fun i _ ↦ sq (w i)
  have hle := truncAreaHessMatrix_abs_dot_mulVec_le M p w ξ
  have hsq_le : ‖w‖ ^ 2 ≤ ‖w‖ * ‖ξ‖ := by
    rw [hw_sq]; exact (le_abs_self _).trans hle
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact norm_nonneg ξ
  · exact le_of_mul_le_mul_left (by nlinarith) (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0))

theorem truncAreaGrad_lipschitz (M : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    ‖truncAreaGrad M p - truncAreaGrad M q‖ ≤ ‖p - q‖ := by
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (s := Set.univ) (f := truncAreaGrad M) (C := 1)
    (fun x _ ↦ (hasFDerivAt_truncAreaGrad M x).differentiableAt)
    (fun x _ ↦ norm_fderiv_truncAreaGrad_le_one M x)
    convex_univ (mem_univ q) (mem_univ p)
  simpa using h

theorem truncAreaGrad_norm_le (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    ‖truncAreaGrad M p‖ ≤ ‖p‖ := by
  simpa using truncAreaGrad_lipschitz M p 0

theorem truncAreaGrad_strong_monotone (M : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    truncEllipticityConst M * ‖p - q‖ ^ 2 ≤ ⟪truncAreaGrad M p - truncAreaGrad M q, p - q⟫ := by
  let v : EuclideanSpace ℝ (Fin n) := p - q
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ q + t • v
  let h : ℝ → ℝ := fun t ↦ ⟪truncAreaGrad M (γ t), v⟫
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add q
  have hh (t : ℝ) : HasDerivAt h (v.ofLp ⬝ᵥ (truncAreaHessMatrix M (γ t) *ᵥ v.ofLp)) t := by
    have hcomp := (hasFDerivAt_truncAreaGrad M (γ t)).comp_hasDerivAt t (hγ t)
    have hin := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hcomp
    dsimp only [Function.comp_def] at hin
    have heq : (fun s ↦ innerSL ℝ v (truncAreaGrad M (γ s))) = h := by
      ext s; exact real_inner_comm _ v
    rw [heq] at hin
    convert hin using 1
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.conj_to_real, RCLike.inner_apply]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm]; rfl
  have hmvt : ∃ c ∈ Ioo (0 : ℝ) 1, deriv h c = (h 1 - h 0) / (1 - 0) :=
    exists_deriv_eq_slope h zero_lt_one
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt)
  rcases hmvt with ⟨c, _, hc⟩
  rw [sub_zero, div_one, (hh c).deriv] at hc
  have hdiff : h 1 - h 0 = ⟪truncAreaGrad M p - truncAreaGrad M q, p - q⟫ := by
    simp only [h, γ, v, one_smul, zero_smul, add_zero, add_sub_cancel, inner_sub_left]
  rw [← hdiff, ← hc]
  exact (truncAreaHessMatrix_quad_bounds M (γ c) v).1

theorem truncAreaIntegrand_sub_taylor (M : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    truncAreaIntegrand M p + ⟪truncAreaGrad M p, q - p⟫ +
        (truncEllipticityConst M / 2) * ‖q - p‖ ^ 2 ≤
      truncAreaIntegrand M q := by
  let v : EuclideanSpace ℝ (Fin n) := q - p
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • v
  let k : ℝ → ℝ := fun t ↦
    truncAreaIntegrand M (γ t) - truncAreaIntegrand M p -
      t * ⟪truncAreaGrad M p, v⟫ - (truncEllipticityConst M / 2) * t ^ 2 * ‖v‖ ^ 2
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add p
  have hk (t : ℝ) : HasDerivAt k
      (⟪truncAreaGrad M (γ t) - truncAreaGrad M p, v⟫ -
        truncEllipticityConst M * t * ‖v‖ ^ 2) t := by
    have h1 := (hasFDerivAt_truncAreaIntegrand M (γ t)).comp_hasDerivAt t (hγ t)
    dsimp only [Function.comp_def] at h1
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪truncAreaGrad M p, v⟫)
        ⟪truncAreaGrad M p, v⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪truncAreaGrad M p, v⟫
    have h3 : HasDerivAt (fun s : ℝ ↦ (truncEllipticityConst M / 2) * s ^ 2 * ‖v‖ ^ 2)
        (truncEllipticityConst M * t * ‖v‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
        simpa [pow_one] using (hasDerivAt_id t).fun_pow 2
      have hp := (hsq.const_mul (truncEllipticityConst M / 2)).mul_const (‖v‖ ^ 2)
      convert hp using 1
      ring
    have htot := ((h1.fun_sub (hasDerivAt_const t (truncAreaIntegrand M p))).fun_sub h2).fun_sub h3
    convert htot using 1
    simp [inner_sub_left]
  have hk_nonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv k t := by
    intro t ht
    rw [(hk t).deriv]
    have hmono := truncAreaGrad_strong_monotone M (γ t) p
    have hsub : γ t - p = t • v := by simp [γ]
    rw [hsub, inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, mul_pow] at hmono
    have : 0 ≤ t * (⟪truncAreaGrad M (γ t) - truncAreaGrad M p, v⟫ -
        truncEllipticityConst M * t * ‖v‖ ^ 2) := by linarith
    exact nonneg_of_mul_nonneg_right this ht.1
  have hmvt : ∃ c ∈ Ioo (0 : ℝ) 1, deriv k c = (k 1 - k 0) / (1 - 0) :=
    exists_deriv_eq_slope k zero_lt_one
      (fun t _ ↦ (hk t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hk t).differentiableAt.differentiableWithinAt)
  rcases hmvt with ⟨c, hc_mem, hc⟩
  have hk0 : k 0 = 0 := by simp [k, γ]
  have hk1_nonneg : 0 ≤ k 1 := by
    have := hk_nonneg c hc_mem
    rw [hc, hk0, sub_zero, sub_zero, div_one] at this
    exact this
  have hk1_eq : k 1 = truncAreaIntegrand M q - truncAreaIntegrand M p -
      ⟪truncAreaGrad M p, q - p⟫ - (truncEllipticityConst M / 2) * ‖q - p‖ ^ 2 := by
    simp [k, γ, v]
  linarith

theorem truncAreaIntegrand_midpoint_strong_convex (M : ℝ) (p q : EuclideanSpace ℝ (Fin n)) :
    truncAreaIntegrand M ((1 / 2 : ℝ) • (p + q)) +
        (truncEllipticityConst M / 8) * ‖p - q‖ ^ 2 ≤
      (truncAreaIntegrand M p + truncAreaIntegrand M q) / 2 := by
  set m : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • (p + q)
  have h1 := truncAreaIntegrand_sub_taylor M m p
  have h2 := truncAreaIntegrand_sub_taylor M m q
  have hpm : p - m = (1 / 2 : ℝ) • (p - q) := by
    ext i; simp only [m, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hqm : q - m = (-(1 / 2 : ℝ)) • (p - q) := by
    ext i; simp only [m, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hsum_in : ⟪truncAreaGrad M m, p - m⟫ + ⟪truncAreaGrad M m, q - m⟫ = 0 := by
    rw [hpm, hqm, inner_smul_right, inner_smul_right]; ring
  have hnp : ‖p - m‖ ^ 2 = (1 / 4 : ℝ) * ‖p - q‖ ^ 2 := by
    rw [hpm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_pow]
    ring
  have hnq : ‖q - m‖ ^ 2 = (1 / 4 : ℝ) * ‖p - q‖ ^ 2 := by
    rw [hqm, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      mul_pow]
    ring
  rw [hnp] at h1
  rw [hnq] at h2
  linarith

theorem truncAreaIntegrand_quadratic_bounds (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    1 + (truncEllipticityConst M / 2) * ‖p‖ ^ 2 ≤ truncAreaIntegrand M p ∧
      truncAreaIntegrand M p ≤ 1 + (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  constructor
  · simpa using truncAreaIntegrand_sub_taylor M 0 p
  · exact truncPhi_le_one_add_half (sq_nonneg ‖p‖)

theorem truncAreaIntegrand_comp_linearIsometry (M : ℝ)
    (T : EuclideanSpace ℝ (Fin n) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) :
    truncAreaIntegrand M (T p) = truncAreaIntegrand M p := by
  simp [truncAreaIntegrand, T.norm_map]

theorem truncAreaIntegrand_neg (M : ℝ) (p : EuclideanSpace ℝ (Fin n)) :
    truncAreaIntegrand M (-p) = truncAreaIntegrand M p := by
  simp [truncAreaIntegrand]

theorem truncAreaHessMatrix_eq_const_of_ge {M : ℝ} {p : EuclideanSpace ℝ (Fin n)}
    (hp : M ^ 2 + 1 ≤ ‖p‖ ^ 2) :
    truncAreaHessMatrix M p = truncG M (M ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  rw [truncAreaHessMatrix_apply, truncG_eq_const_of_ge hp, deriv_truncG_eq_zero_of_ge hp]
  simp [Matrix.one_apply]

theorem matrixBilinearForm_truncAreaHessMatrix_contDiff (M : ℝ) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin n) ↦
      PDE.matrixBilinearForm (truncAreaHessMatrix M p)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) ↦
      PDE.matrixBilinearForm (truncAreaHessMatrix M p)) =
      fun p ↦ ∑ i : Fin n, ∑ j : Fin n,
        truncAreaHessMatrix M p i j •
          (EuclideanSpace.proj (𝕜 := ℝ) i).smulRight (EuclideanSpace.proj (𝕜 := ℝ) j) := by
    ext p η ξ
    rw [PDE.matrixBilinearForm_apply, dotProduct]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change η i * (∑ j : Fin n, truncAreaHessMatrix M p i j * ξ j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change η i * (truncAreaHessMatrix M p i j * ξ j) =
      truncAreaHessMatrix M p i j * (η i * ξ j)
    ring
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (truncAreaHessMatrix_entry_contDiff M i j).smul contDiff_const

theorem matrixBilinearForm_truncAreaHessMatrix_exists_lipschitzWith (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L (fun p : EuclideanSpace ℝ (Fin n) ↦
      PDE.matrixBilinearForm (truncAreaHessMatrix M p)) := by
  let Φ : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    fun p ↦ PDE.matrixBilinearForm (truncAreaHessMatrix M p)
  set R : ℝ := √(M ^ 2 + 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hcd : ContDiff ℝ 1 Φ := (matrixBilinearForm_truncAreaHessMatrix_contDiff M).of_le (by simp)
  have hcont_fd : Continuous (fun p ↦ ‖fderiv ℝ Φ p‖) :=
    (hcd.continuous_fderiv one_ne_zero).norm
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨p₀, _, hp₀_max⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMaxOn hne hcont_fd.continuousOn
  set C : ℝ := ‖fderiv ℝ Φ p₀‖
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have hfd_le : ∀ p : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ Φ p‖ ≤ C := by
    intro p
    by_cases hp : ‖p‖ ≤ R
    · exact hp₀_max (by simpa [Metric.mem_closedBall] using hp)
    · push Not at hp
      have hsq_gt : M ^ 2 + 1 < ‖p‖ ^ 2 := by
        have hsq : R ^ 2 = M ^ 2 + 2 := Real.sq_sqrt (by positivity)
        nlinarith [sq_nonneg ‖p‖]
      have hopen : IsOpen {q : EuclideanSpace ℝ (Fin n) | M ^ 2 + 1 < ‖q‖ ^ 2} :=
        isOpen_lt continuous_const (continuous_norm.pow 2)
      have hev : Φ =ᶠ[𝓝 p]
          fun _ ↦ PDE.matrixBilinearForm
            (truncG M (M ^ 2 + 1) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
        filter_upwards [hopen.mem_nhds hsq_gt] with q hq
        simp only [Φ, truncAreaHessMatrix_eq_const_of_ge hq.le]
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
      exact hC_nonneg
  refine ⟨C.toNNReal, LipschitzWith.of_dist_le_mul fun p q ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal C hC_nonneg]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun x _ ↦ hcd.differentiable one_ne_zero x) (fun x _ ↦ hfd_le x)
    convex_univ (mem_univ q) (mem_univ p)

end VectorIntegrand

end TauCeti
