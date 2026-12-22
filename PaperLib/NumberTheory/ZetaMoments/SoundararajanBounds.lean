module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.NumberTheory.ZetaMoments.PrimeTailMarkov

import PaperLib.NumberTheory.ZetaMoments.SoundararajanMoment
import PaperLib.NumberTheory.ZetaMoments.SoundararajanTail

/-!
# Soundararajan Conditional Dyadic Moment Bounds

Assembles Soundararajan's upper-tail measure estimates from
`PaperLib.NumberTheory.ZetaMoments.SoundararajanTail` with the layer-cake identity and
regime-by-regime Gaussian–`erf` bounds of `PaperLib.NumberTheory.ZetaMoments.SoundararajanMoment`
to establish the regime-splitting upper bound and Soundararajan's `(log T)^{k^2 + s}` dyadic
moment bound under `RiemannHypothesis`.

## Main declarations

- `RiemannZeta.integral_zeta_rpow_split_le`: four-regime layer-cake split upper bound isolating
  the Regime 2 interval integral.
- `RiemannZeta.exists_zetaDyadicMoment_le_of_rh_of_pos`: Soundararajan's conditional moment bound
  `∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ D₃ * T * (Real.log T) ^ (k ^ 2 + s)`
  for all `k ≥ 1` and `s > 0`.
- `RiemannZeta.soundararajan_bounds_nonvacuous`: intended-domain non-vacuity check at
  `(k = 1, s = 1)`.

## References

* Tingyu Tao, *Optimization of the Implicit Constant for Upper Bounds for Moments of the Riemann
  zeta Function*, arXiv:2407.20023 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory
open scoped Topology ENNReal

namespace RiemannZeta

private lemma exp_ge_self_of_ge {M : ℝ} (hM : 100 ≤ M) : 100 ≤ Real.exp M :=
  (by linarith : (100 : ℝ) ≤ M + 1).trans (Real.add_one_le_exp M)

private lemma log_ge_of_exp_exp_exp_le {M T : ℝ} (hM : 1 ≤ M)
    (hT : Real.exp (Real.exp (Real.exp M)) ≤ T) :
    M ≤ Real.log (Real.log (Real.log T)) ∧
      Real.exp M ≤ Real.log (Real.log T) ∧
      Real.exp (Real.exp M) ≤ Real.log T ∧
      Real.exp (Real.exp 1) < T := by
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have h1 : Real.exp (Real.exp M) ≤ Real.log T :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hT)
  have h2 : Real.exp M ≤ Real.log (Real.log T) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
  have h3 : M ≤ Real.log (Real.log (Real.log T)) :=
    (Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) h2)
  have h4 : Real.exp (Real.exp 1) < Real.exp (Real.exp (Real.exp M)) := by
    apply Real.exp_lt_exp.mpr
    apply Real.exp_lt_exp.mpr
    have h2m : (2 : ℝ) ≤ M + 1 := by linarith
    exact lt_of_lt_of_le one_lt_two (h2m.trans (Real.add_one_le_exp M))
  exact ⟨h3, h2, h1, h4.trans_le hT⟩

/-- Four-regime layer-cake decomposition bound for `∫ t in T..(2 * T), ‖ζ(1/2 + it)‖^(2k)` given
three-regime upper-tail measure estimates on `zetaLargeValueSet T V`. -/
theorem integral_zeta_rpow_split_le
    {b₁ b₂ b₃ T_tail k T : ℝ} (hb₁ : 0 < b₁) (hb₃ : 0 < b₃)
    (hT_tail_gt : Real.exp (Real.exp 1) < T_tail)
    (hbound : ∀ T : ℝ, T_tail ≤ T → ∀ V : ℝ, 3 ≤ V →
      let L₂ := Real.log (Real.log T)
      let L₃ := Real.log L₂
      (10 * Real.sqrt L₂ ≤ V → V ≤ L₂ →
        (volume (zetaLargeValueSet T V)).toReal ≤
          b₁ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃))) ∧
      (L₂ < V → V ≤ (1 / 2 : ℝ) * L₂ * L₃ →
        (volume (zetaLargeValueSet T V)).toReal ≤
          b₂ * T * (V / Real.sqrt L₂) *
            Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ∧
      ((1 / 2 : ℝ) * L₂ * L₃ < V →
        (volume (zetaLargeValueSet T V)).toReal ≤
          b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V)))
    (hk : 1 ≤ k) (hT : T_tail ≤ T)
    (hL₂ : Real.exp (99 * k) ≤ Real.log (Real.log T))
    (hL₃ : 99 * k ≤ Real.log (Real.log (Real.log T)))
    (hL₂_100 : 100 ≤ Real.log (Real.log T))
    (hL₃_8 : 8 ≤ Real.log (Real.log (Real.log T))) :
    ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
      T * Real.exp (20 * k * Real.sqrt (Real.log (Real.log T))) +
      2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * Real.log (Real.log T) *
        Real.exp (k ^ 2 * Real.log (Real.log T) / (1 - 4 / Real.log (Real.log (Real.log T)))) +
      2 * k * (∫ V in (Real.log (Real.log T))..
          ((1 / 2 : ℝ) * Real.log (Real.log T) * Real.log (Real.log (Real.log T))),
        Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt (Real.log (Real.log T))) *
            Real.exp (-(V ^ 2 / Real.log (Real.log T)) *
              (1 - 7 * V / (4 * Real.log (Real.log T) * Real.log (Real.log (Real.log T)))) ^ 2))) +
      2 * b₃ * k * T := by
  let L₂ : ℝ := Real.log (Real.log T)
  let L₃ : ℝ := Real.log L₂
  change _ ≤ T * Real.exp (20 * k * Real.sqrt L₂) +
      2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * L₂ *
        Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) +
      2 * k * (∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
        (b₂ * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2))) +
      2 * b₃ * k * T
  have hk_pos : 0 < k := by linarith
  have hT_gt_e2 : Real.exp (Real.exp 1) < T := hT_tail_gt.trans_le hT
  have hT_pos : 0 < T := lt_trans (Real.exp_pos _) hT_gt_e2
  have hL₂_pos : 0 < L₂ := by linarith
  let V₀ : ℝ := 10 * Real.sqrt L₂
  let T₃ : ℝ := (1 / 2 : ℝ) * L₂ * L₃
  have hsqrt_ge10 : 10 ≤ Real.sqrt L₂ := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hV₀_ge3 : 3 ≤ V₀ := by dsimp [V₀]; linarith
  have hV₀_L₂ : V₀ ≤ L₂ := by
    dsimp [V₀]
    calc 10 * Real.sqrt L₂ ≤ Real.sqrt L₂ * Real.sqrt L₂ :=
          mul_le_mul_of_nonneg_right hsqrt_ge10 (Real.sqrt_nonneg _)
      _ = L₂ := Real.mul_self_sqrt hL₂_pos.le
  have hL₂_ge3 : 3 ≤ L₂ := by linarith
  have hL₂_T₃ : L₂ ≤ T₃ := by dsimp [T₃]; nlinarith only [hL₂_pos, hL₃_8]
  let g : ℝ → ℝ := fun V ↦ Real.exp (2 * k * V) *
    (volume {t ∈ Set.Icc T (2 * T) |
      Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖}).toReal
  have hg_eq : ∀ V : ℝ, g V = Real.exp (2 * k * V) * (volume (zetaLargeValueSet T V)).toReal :=
    fun V ↦ by dsimp [g]; rw [zetaLargeValueSet_def]
  have hg_nn : ∀ V : ℝ, 0 ≤ g V := fun _ ↦
    mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg
  obtain ⟨hg_int, hlayer⟩ :=
    PaperLib.NumberTheory.ZetaMoments.integral_norm_riemannZeta_rpow_eq_layercake hk_pos hT_pos
  have hg_int' : Integrable g := hg_int
  have hsplit1 : ∫ V : ℝ, g V = (∫ V in Set.Iic V₀, g V) + ∫ V in Set.Ioi V₀, g V := by
    have hdisj : Disjoint (Set.Iic V₀) (Set.Ioi V₀) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁ hx₂
    have hu := setIntegral_union hdisj measurableSet_Ioi
      hg_int'.integrableOn hg_int'.integrableOn
    rw [Set.Iic_union_Ioi, setIntegral_univ] at hu
    exact hu
  have hsplit2 : ∫ V in Set.Ioi V₀, g V =
      (∫ V in Set.Ioc V₀ L₂, g V) + ∫ V in Set.Ioi L₂, g V := by
    have hdisj : Disjoint (Set.Ioc V₀ L₂) (Set.Ioi L₂) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
    have hunion : Set.Ioc V₀ L₂ ∪ Set.Ioi L₂ = Set.Ioi V₀ := by
      ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ hV₀_L₂.trans_lt h₂),
        fun h ↦ (le_or_gt x L₂).imp (fun hle ↦ ⟨h, hle⟩) id⟩
    have hu := setIntegral_union hdisj measurableSet_Ioi
      hg_int'.integrableOn hg_int'.integrableOn
    rw [hunion] at hu
    exact hu
  have hsplit3 : ∫ V in Set.Ioi L₂, g V =
      (∫ V in Set.Ioc L₂ T₃, g V) + ∫ V in Set.Ioi T₃, g V := by
    have hdisj : Disjoint (Set.Ioc L₂ T₃) (Set.Ioi T₃) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_lt_of_ge hx₁.2 hx₂
    have hunion : Set.Ioc L₂ T₃ ∪ Set.Ioi T₃ = Set.Ioi L₂ := by
      ext x; simp only [Set.mem_union, Set.mem_Ioc, Set.mem_Ioi]
      exact ⟨fun h ↦ h.elim (fun h₁ ↦ h₁.1) (fun h₂ ↦ hL₂_T₃.trans_lt h₂),
        fun h ↦ (le_or_gt x T₃).imp (fun hle ↦ ⟨h, hle⟩) id⟩
    have hu := setIntegral_union hdisj measurableSet_Ioi
      hg_int'.integrableOn hg_int'.integrableOn
    rw [hunion] at hu
    exact hu
  have hS_lt_top : ∀ V : ℝ, volume (zetaLargeValueSet T V) < ⊤ := fun V ↦
    (measure_mono (zetaLargeValueSet_subset_Icc T V)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  have h0 : 2 * k * ∫ V in Set.Iic V₀, g V ≤ T * Real.exp (20 * k * Real.sqrt L₂) := by
    have hl0 := PaperLib.NumberTheory.ZetaMoments.lintegral_regime0_le hk_pos hT_pos.le V₀
    have hofReal : ENNReal.ofReal (2 * k * ∫ V in Set.Iic V₀, g V) =
        ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Iic V₀,
          ENNReal.ofReal (Real.exp (2 * k * V)) *
            volume {t ∈ Set.Icc T (2 * T) |
              Real.exp V ≤ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖} := by
      rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * k),
        ofReal_integral_eq_lintegral_ofReal hg_int'.integrableOn (ae_of_all _ hg_nn)]
      congr 1
      refine lintegral_congr fun V ↦ ?_
      change ENNReal.ofReal (Real.exp (2 * k * V) * (volume (zetaLargeValueSet T V)).toReal) = _
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (hS_lt_top V).ne,
        zetaLargeValueSet_def]
    have hle := hofReal.trans_le hl0
    rw [show 2 * k * V₀ = 20 * k * Real.sqrt L₂ by dsimp [V₀]; ring] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have h1 : 2 * k * ∫ V in Set.Ioc V₀ L₂, g V ≤
      2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * L₂ *
        Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) := by
    let rhs₁ : ℝ → ℝ := fun V ↦ Real.exp (2 * k * V) *
      (b₁ * T * (V / Real.sqrt L₂) * Real.exp (-(V ^ 2 / L₂) * (1 - 4 / L₃)))
    have hrhs₁_int : IntegrableOn rhs₁ (Set.Ioc V₀ L₂) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ V in Set.Ioc V₀ L₂, g V ≤ ∫ V in Set.Ioc V₀ L₂, rhs₁ V := by
      refine setIntegral_mono_on hg_int'.integrableOn hrhs₁_int measurableSet_Ioc fun V hV ↦ ?_
      rw [hg_eq V]
      have hV3 : 3 ≤ V := hV₀_ge3.trans hV.1.le
      have hbd := (hbound T hT V hV3).1 hV.1.le hV.2
      exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    have hIoc_eq : ∫ V in Set.Ioc V₀ L₂, rhs₁ V = ∫ V in V₀..L₂, rhs₁ V :=
      (intervalIntegral.integral_of_le hV₀_L₂).symm
    have hα_lo : (1 / 2 : ℝ) ≤ 1 - 4 / L₃ := by
      have : (4 / L₃ : ℝ) ≤ 4 / 8 :=
        div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) (by norm_num) hL₃_8
      linarith
    have hα_pos : 0 < 1 - 4 / L₃ := by linarith
    have hreg1_raw := PaperLib.NumberTheory.ZetaMoments.integral_regime1_bound_le
      hb₁.le hk_pos.le hT_pos.le (by linarith : (1 : ℝ) ≤ L₂) hα_pos V₀ L₂
    have hpref₁ : 1 / (2 * (1 - 4 / L₃)) ≤ k := by
      have : 1 / (2 * (1 - 4 / L₃)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact this.trans hk
    have hpref₂ : k * Real.sqrt Real.pi / ((1 - 4 / L₃) * Real.sqrt (1 - 4 / L₃)) ≤
        2 * Real.sqrt (2 * Real.pi) * k := by
      have hinv1 : 1 / (1 - 4 / L₃) ≤ 2 := by
        rw [div_le_iff₀ hα_pos]; linarith
      have hsqrt_half : Real.sqrt (1 / 2 : ℝ) ≤ Real.sqrt (1 - 4 / L₃) :=
        Real.sqrt_le_sqrt hα_lo
      have hinv2 : 1 / Real.sqrt (1 - 4 / L₃) ≤ Real.sqrt 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hα_pos)]
        calc (1 : ℝ) = Real.sqrt (2 * (1 / 2 : ℝ)) := by norm_num
          _ = Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) := Real.sqrt_mul (by norm_num) (1 / 2)
          _ ≤ Real.sqrt 2 * Real.sqrt (1 - 4 / L₃) :=
              mul_le_mul_of_nonneg_left hsqrt_half (Real.sqrt_nonneg 2)
      have hsq2pi : Real.sqrt 2 * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) :=
        (Real.sqrt_mul (by norm_num) Real.pi).symm
      calc k * Real.sqrt Real.pi / ((1 - 4 / L₃) * Real.sqrt (1 - 4 / L₃))
          = (k * Real.sqrt Real.pi) *
              ((1 / (1 - 4 / L₃)) * (1 / Real.sqrt (1 - 4 / L₃))) := by
              rw [div_eq_mul_inv, mul_inv, one_div, one_div, mul_assoc]
        _ ≤ (k * Real.sqrt Real.pi) * (2 * Real.sqrt 2) := by gcongr
        _ = 2 * (Real.sqrt 2 * Real.sqrt Real.pi) * k := by ring
        _ = 2 * Real.sqrt (2 * Real.pi) * k := by rw [hsq2pi]
    have hreg1 : ∫ V in V₀..L₂, rhs₁ V ≤
        b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k * T * L₂ *
          Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) := by
      have hbound1 : b₁ * T * L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) *
            (1 / (2 * (1 - 4 / L₃)) +
              k * Real.sqrt Real.pi / ((1 - 4 / L₃) * Real.sqrt (1 - 4 / L₃))) ≤
          b₁ * T * L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) *
            ((1 + 2 * Real.sqrt (2 * Real.pi)) * k) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
      exact hreg1_raw.trans (hbound1.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (hmono.trans (hIoc_eq ▸ hreg1))
      (by linarith : 0 ≤ 2 * k)).trans_eq (by ring)
  have h2 : 2 * k * ∫ V in Set.Ioc L₂ T₃, g V ≤
      2 * k * ∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
        (b₂ * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) := by
    let rhs₂ : ℝ → ℝ := fun V ↦ Real.exp (2 * k * V) *
      (b₂ * T * (V / Real.sqrt L₂) *
        Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2))
    have hrhs₂_int : IntegrableOn rhs₂ (Set.Ioc L₂ T₃) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hmono : ∫ V in Set.Ioc L₂ T₃, g V ≤ ∫ V in Set.Ioc L₂ T₃, rhs₂ V := by
      refine setIntegral_mono_on hg_int'.integrableOn hrhs₂_int measurableSet_Ioc fun V hV ↦ ?_
      rw [hg_eq V]
      have hV3 : 3 ≤ V := hL₂_ge3.trans hV.1.le
      have hbd := (hbound T hT V hV3).2.1 hV.1 hV.2
      exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    have hIoc_eq : ∫ V in Set.Ioc L₂ T₃, rhs₂ V = ∫ V in L₂..T₃, rhs₂ V :=
      (intervalIntegral.integral_of_le hL₂_T₃).symm
    exact mul_le_mul_of_nonneg_left (hmono.trans_eq hIoc_eq) (by linarith : 0 ≤ 2 * k)
  have h3 : 2 * k * ∫ V in Set.Ioi T₃, g V ≤ 2 * b₃ * k * T := by
    have hT₃_ge : Real.exp ((2 * k + 1) / (1 / 33 : ℝ)) ≤ T₃ := by
      have h99 : (2 * k + 1) / (1 / 33 : ℝ) ≤ 99 * k := by linarith
      have hL₃_ge2 : (2 : ℝ) ≤ L₃ := by linarith
      calc Real.exp ((2 * k + 1) / (1 / 33 : ℝ)) ≤ Real.exp (99 * k) := Real.exp_le_exp.mpr h99
        _ ≤ L₂ := hL₂
        _ ≤ T₃ := by dsimp [T₃]; nlinarith [(Real.exp_pos (99 * k)).trans_le hL₂]
    have hl3 := PaperLib.NumberTheory.ZetaMoments.lintegral_regime3_bound_le
      hb₃.le hk_pos hT_pos.le (by norm_num : (0 : ℝ) < 1 / 33) hT₃_ge
    have hofReal : ENNReal.ofReal (2 * k * ∫ V in Set.Ioi T₃, g V) =
        ENNReal.ofReal (2 * k) * ∫⁻ V in Set.Ioi T₃, ENNReal.ofReal (g V) := by
      rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * k),
        ofReal_integral_eq_lintegral_ofReal hg_int'.integrableOn (ae_of_all _ hg_nn)]
    have hlint_mono : ∫⁻ V in Set.Ioi T₃, ENNReal.ofReal (g V) ≤
        ∫⁻ V in Set.Ioi T₃,
          ENNReal.ofReal (Real.exp (2 * k * V) *
            (b₃ * T * Real.exp (-(1 / 33 : ℝ) * V * Real.log V))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun V hV ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hg_eq V]
      have hV3 : 3 ≤ V := (hL₂_ge3.trans hL₂_T₃).trans hV.le
      have hbd := (hbound T hT V hV3).2.2 hV
      exact mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    have hle := hofReal.trans_le ((mul_le_mul_of_nonneg_left hlint_mono (by positivity)).trans hl3)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  have hsplit_eq : ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) =
      2 * k * (∫ V in Set.Iic V₀, g V) + 2 * k * (∫ V in Set.Ioc V₀ L₂, g V) +
      2 * k * (∫ V in Set.Ioc L₂ T₃, g V) + 2 * k * (∫ V in Set.Ioi T₃, g V) := by
    change _ = 2 * k * ∫ V : ℝ, g V at hlayer
    rw [hlayer, hsplit1, hsplit2, hsplit3, mul_add, mul_add, mul_add, ← add_assoc, ← add_assoc]
  rw [hsplit_eq]
  exact add_le_add (add_le_add (add_le_add h0 h1) h2) h3

/-- **Soundararajan conditional dyadic moment bound**: assuming `RiemannHypothesis`, for any
`k ≥ 1` and `s > 0`, there exist constants `D₃ > 0` and `T₀ ≥ exp(exp 1)` such that for all
    `T ≥ T₀`,
    `∫ t in T..(2 * T), ‖riemannZeta (1 / 2 + t * I)‖ ^ (2 * k) ≤ D₃ * T * (log T) ^ (k^2 + s)`.
-/
theorem exists_zetaDyadicMoment_le_of_rh_of_pos (hRH : RiemannHypothesis)
    {k s : ℝ} (hk : 1 ≤ k) (hs : 0 < s) :
    ∃ D₃ : ℝ, 0 < D₃ ∧ ∃ T₀ : ℝ, Real.exp (Real.exp 1) ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∫ t in T..(2 * T), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * k) ≤
          D₃ * T * (Real.log T) ^ (k ^ 2 + s) := by
  obtain ⟨b₁, b₂, b₃, T_tail, hb₁, hb₂, hb₃, hT_tail_gt, hbound⟩ :=
    exists_soundararajan_tail_measure_bound_of_rh hRH
  let M₀ : ℝ := max (max 100 (99 * k))
    (max (max (80 * k / s) (8 / s ^ 2 + 8 * k ^ 2 / s + 8))
      ((128 * k + 64) / min (1 / 4 : ℝ) (s / (7 * (2 * k ^ 2 + s)))))
  let T₀ : ℝ := max T_tail (Real.exp (Real.exp (Real.exp M₀)))
  let D₃ : ℝ := 1 + 2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 +
    2 * k * b₂ * (2 + 16 * Real.sqrt Real.pi * k) + 2 * k * b₂ + 2 * b₃ * k
  have hM₀_ge100 : 100 ≤ M₀ := (le_max_left 100 _).trans (le_max_left _ _)
  have hD₃_pos : 0 < D₃ := by positivity
  refine ⟨D₃, hD₃_pos, T₀, hT_tail_gt.le.trans (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT_tail : T_tail ≤ T := (le_max_left _ _).trans hT
  have hT_exp3 : Real.exp (Real.exp (Real.exp M₀)) ≤ T := (le_max_right _ _).trans hT
  obtain ⟨hL₃_M₀, hL₂_expM₀, hlogT_exp2, hT_gt_e2⟩ :=
    log_ge_of_exp_exp_exp_le (by linarith) hT_exp3
  let L₂ : ℝ := Real.log (Real.log T)
  let L₃ : ℝ := Real.log L₂
  have hT_pos : 0 < T := lt_trans (Real.exp_pos _) hT_gt_e2
  have hlogT_gt1 : 1 < Real.log T :=
    lt_of_lt_of_le (Real.one_lt_exp_iff.mpr (Real.exp_pos M₀)) hlogT_exp2
  have hlogT_pos : 0 < Real.log T := zero_lt_one.trans hlogT_gt1
  have hlogT_eq : Real.log T = Real.exp L₂ := (Real.exp_log hlogT_pos).symm
  have hL₂_exp99 : Real.exp (99 * k) ≤ L₂ :=
    (Real.exp_le_exp.mpr ((le_max_right 100 (99 * k)).trans (le_max_left _ _))).trans hL₂_expM₀
  have hL₃_99 : 99 * k ≤ L₃ :=
    ((le_max_right 100 (99 * k)).trans (le_max_left _ _)).trans hL₃_M₀
  have hL₂_100 : 100 ≤ L₂ := (exp_ge_self_of_ge hM₀_ge100).trans hL₂_expM₀
  have hL₃_8 : 8 ≤ L₃ := (by linarith : (8 : ℝ) ≤ 100).trans (hM₀_ge100.trans hL₃_M₀)
  have hsplit := integral_zeta_rpow_split_le hb₁ hb₃ hT_tail_gt hbound hk hT_tail
    hL₂_exp99 hL₃_99 hL₂_100 hL₃_8
  have hL₂_pos : 0 < L₂ := by linarith
  have hL₃_pos : 0 < L₃ := by linarith
  have hL₃_s : 80 * k / s ≤ L₃ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL₃_M₀)
  have hL₂_s_ge : 40 * k / s ≤ Real.sqrt L₂ := by
    have h1 : (1 / 2 : ℝ) * L₃ ≤ Real.sqrt L₂ := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL₂_pos)
      rw [Real.sqrt_eq_rpow, Real.log_rpow hL₂_pos, ← Real.sqrt_eq_rpow] at h
      have h2 : (1 / 2 : ℝ) * L₃ = (1 / 2 : ℝ) * Real.log L₂ := rfl
      linarith only [h, h2]
    calc 40 * k / s = (1 / 2 : ℝ) * (80 * k / s) := by ring
      _ ≤ (1 / 2 : ℝ) * L₃ := mul_le_mul_of_nonneg_left hL₃_s (by norm_num)
      _ ≤ Real.sqrt L₂ := h1
  have h0_exp : Real.exp (20 * k * Real.sqrt L₂) ≤ (Real.log T) ^ (k ^ 2 + s) := by
    have hmul : 20 * k * Real.sqrt L₂ ≤ (s / 2) * L₂ := by
      have h1 : 40 * k ≤ Real.sqrt L₂ * s := (div_le_iff₀ hs).mp hL₂_s_ge
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L₂)
      have h3 : Real.sqrt L₂ * s * Real.sqrt L₂ = s * L₂ := by
        calc Real.sqrt L₂ * s * Real.sqrt L₂
            = s * (Real.sqrt L₂ * Real.sqrt L₂) := by ring
          _ = s * L₂ := by rw [Real.mul_self_sqrt hL₂_pos.le]
      rw [h3] at h2
      linarith
    rw [Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg k, hL₂_pos])
  have hL₂_le_exp_half_s : L₂ ≤ Real.exp ((s / 2) * L₂) := by
    have hM_8 : 8 / s ^ 2 + 8 * k ^ 2 / s + 8 ≤ M₀ :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    have hL₂_8 : 8 / s ^ 2 ≤ L₂ := by
      have h1 : M₀ ≤ Real.exp M₀ := by linarith [Real.add_one_le_exp M₀]
      have h2 : 8 / s ^ 2 ≤ M₀ := by
        have : 0 ≤ 8 * k ^ 2 / s := by positivity
        linarith
      exact h2.trans (h1.trans hL₂_expM₀)
    have hquad : L₂ ≤ ((s / 2) * L₂) ^ 2 / 2 := by
      have h8 : 8 ≤ s ^ 2 * L₂ :=
        ((div_le_iff₀ (sq_pos_of_pos hs)).mp hL₂_8).trans_eq (mul_comm _ _)
      calc L₂ = 8 * L₂ / 8 := by ring
        _ ≤ (s ^ 2 * L₂) * L₂ / 8 := by gcongr
        _ = ((s / 2) * L₂) ^ 2 / 2 := by ring
    have hqe := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (s / 2) * L₂)
    have hq' : (s / 2 * L₂) ^ 2 / 2 ≤ 1 + s / 2 * L₂ + (s / 2 * L₂) ^ 2 / 2 := by
      have : 0 ≤ s / 2 * L₂ := by positivity
      linarith
    exact hquad.trans (hq'.trans hqe)
  have h1_exp : L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) ≤ (Real.log T) ^ (k ^ 2 + s) := by
    have hL₃_k2s : 8 * k ^ 2 / s + 8 ≤ L₃ := by
      have h1 : 8 / s ^ 2 + 8 * k ^ 2 / s + 8 ≤ L₃ :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans ((le_max_right _ _).trans hL₃_M₀)
      have h2 : 0 ≤ 8 / s ^ 2 := by positivity
      linarith
    have hfrac : k ^ 2 / (1 - 4 / L₃) ≤ k ^ 2 + s / 2 := by
      have hpos1 : 0 < 1 - 4 / L₃ := by rw [sub_pos, div_lt_one hL₃_pos]; linarith
      rw [div_le_iff₀ hpos1]
      have h4L₃ : 4 * (k ^ 2 + s / 2) ≤ (s / 2) * L₃ := by
        have h1 : 8 * k ^ 2 + 4 * s ≤ s * L₃ := by
          have := (div_le_iff₀ hs).mp (by linarith : 8 * k ^ 2 / s ≤ L₃ - 8)
          nlinarith
        linarith
      have hdiv_4 : 4 * (k ^ 2 + s / 2) / L₃ ≤ s / 2 := (div_le_iff₀ hL₃_pos).mpr h4L₃
      have hid : (k ^ 2 + s / 2) * (1 - 4 / L₃) = k ^ 2 + s / 2 - 4 * (k ^ 2 + s / 2) / L₃ := by
        ring
      linarith
    have hexp_mul : L₂ * Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) ≤
        Real.exp ((s / 2) * L₂) * Real.exp ((k ^ 2 + s / 2) * L₂) := by
      refine mul_le_mul hL₂_le_exp_half_s (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
        (Real.exp_pos _).le
      rw [show k ^ 2 * L₂ / (1 - 4 / L₃) = (k ^ 2 / (1 - 4 / L₃)) * L₂ by ring]
      exact mul_le_mul_of_nonneg_right hfrac hL₂_pos.le
    refine hexp_mul.trans_eq ?_
    rw [← Real.exp_add, Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp]
    congr 1; ring
  let δ₂ : ℝ := min (1 / 4 : ℝ) (s / (7 * (2 * k ^ 2 + s)))
  let W₂ : ℝ := δ₂ * L₂ * L₃
  have hδ₂_pos : 0 < δ₂ := lt_min (by norm_num) (by positivity)
  have hL₃_δ₂ : (128 * k + 64) / δ₂ ≤ L₃ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hL₃_M₀)
  have hδ₂L₃ : 128 * k + 64 ≤ δ₂ * L₃ :=
    ((div_le_iff₀ hδ₂_pos).mp hL₃_δ₂).trans_eq (mul_comm _ _)
  have hL₂_1 : 1 ≤ L₂ := (by norm_num : (1 : ℝ) ≤ 100).trans hL₂_100
  have hL₂_W₂ : L₂ ≤ W₂ := by
    have : 1 ≤ δ₂ * L₃ := by linarith only [hk, hδ₂L₃]
    calc L₂ = 1 * L₂ := (one_mul L₂).symm
      _ ≤ (δ₂ * L₃) * L₂ := mul_le_mul_of_nonneg_right this hL₂_pos.le
      _ = W₂ := by dsimp [W₂]; ring
  have hW₂_d : W₂ ≤ (1 / 2 : ℝ) * L₂ * L₃ := by
    have hδ₂_le : δ₂ ≤ 1 / 4 := min_le_left _ _
    have hL₂₃ : 0 < L₂ * L₃ := mul_pos hL₂_pos hL₃_pos
    calc W₂ = δ₂ * (L₂ * L₃) := by dsimp [W₂]; ring
      _ ≤ (1 / 4 : ℝ) * (L₂ * L₃) := mul_le_mul_of_nonneg_right hδ₂_le hL₂₃.le
      _ ≤ (1 / 2 : ℝ) * L₂ * L₃ := by
          rw [mul_assoc (1 / 2 : ℝ) L₂ L₃]
          exact mul_le_mul_of_nonneg_right (by norm_num) hL₂₃.le
  have hd_hi : (7 / 4 : ℝ) * ((1 / 2 : ℝ) * L₂ * L₃) < L₂ * L₃ := by
    calc (7 / 4 : ℝ) * ((1 / 2 : ℝ) * L₂ * L₃) = (7 / 8 : ℝ) * (L₂ * L₃) := by ring
      _ < 1 * (L₂ * L₃) := mul_lt_mul_of_pos_right (by norm_num) (mul_pos hL₂_pos hL₃_pos)
      _ = L₂ * L₃ := one_mul _
  have hW₂_lo : (2 * k + 1) * L₂ /
      (1 - (7 / 4 : ℝ) * ((1 / 2 : ℝ) * L₂ * L₃) / (L₂ * L₃)) ^ 2 ≤ W₂ := by
    have hden : 1 - (7 / 4 : ℝ) * ((1 / 2 : ℝ) * L₂ * L₃) / (L₂ * L₃) = 1 / 8 := by
      field_simp [hL₂_pos.ne', hL₃_pos.ne']; ring
    rw [hden]
    calc (2 * k + 1) * L₂ / (1 / 8 : ℝ) ^ 2 = (128 * k + 64) * L₂ := by ring
      _ ≤ (δ₂ * L₃) * L₂ := mul_le_mul_of_nonneg_right hδ₂L₃ hL₂_pos.le
      _ = W₂ := by dsimp [W₂]; ring
  have hW₂_hi : (7 / 4 : ℝ) * W₂ / (L₂ * L₃) ≤ s / (2 * (2 * k ^ 2 + s)) := by
    have hδ₂_s : δ₂ ≤ s / (7 * (2 * k ^ 2 + s)) := min_le_right _ _
    have hmul : (7 / 4 : ℝ) * W₂ / (L₂ * L₃) = (7 / 4 : ℝ) * δ₂ := by
      dsimp [W₂]; field_simp [hL₂_pos.ne', hL₃_pos.ne']
    have hdiv_eq : (7 / 4 : ℝ) * (s / (7 * (2 * k ^ 2 + s))) = s / (4 * (2 * k ^ 2 + s)) := by
      have : 2 * k ^ 2 + s ≠ 0 := by positivity
      field_simp
    rw [hmul]
    calc (7 / 4 : ℝ) * δ₂ ≤ (7 / 4 : ℝ) * (s / (7 * (2 * k ^ 2 + s))) :=
          mul_le_mul_of_nonneg_left hδ₂_s (by norm_num)
      _ = s / (4 * (2 * k ^ 2 + s)) := hdiv_eq
      _ ≤ s / (2 * (2 * k ^ 2 + s)) :=
          div_le_div_of_nonneg_left hs.le (by positivity) (by linarith only [sq_nonneg k, hs])
  have hr2 := PaperLib.NumberTheory.ZetaMoments.integral_regime2_split_bound_le hb₂.le
    (by linarith only [hk] : 0 ≤ k) hs hT_pos.le hL₂_1 hL₃_pos (by norm_num : (0 : ℝ) < 7 / 4)
    hL₂_W₂ hW₂_d hd_hi hW₂_lo hW₂_hi
  have h2_exp : L₂ * Real.exp ((k ^ 2 + s / 2) * L₂) ≤ (Real.log T) ^ (k ^ 2 + s) := by
    calc L₂ * Real.exp ((k ^ 2 + s / 2) * L₂)
        ≤ Real.exp ((s / 2) * L₂) * Real.exp ((k ^ 2 + s / 2) * L₂) :=
          mul_le_mul_of_nonneg_right hL₂_le_exp_half_s (Real.exp_pos _).le
      _ = Real.exp ((k ^ 2 + s) * L₂) := by rw [← Real.exp_add]; congr 1; ring
      _ = (Real.log T) ^ (k ^ 2 + s) := by
          rw [Real.rpow_def_of_pos hlogT_pos, hlogT_eq, Real.log_exp, mul_comm]
  have hlogT_pow_ge1 : 1 ≤ (Real.log T) ^ (k ^ 2 + s) :=
    Real.one_le_rpow hlogT_gt1.le (by positivity)
  have h_T0 : T * Real.exp (20 * k * Real.sqrt L₂) ≤ T * (Real.log T) ^ (k ^ 2 + s) :=
    mul_le_mul_of_nonneg_left h0_exp hT_pos.le
  have h_T1 : 2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * L₂ *
        Real.exp (k ^ 2 * L₂ / (1 - 4 / L₃)) ≤
      2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T * (Real.log T) ^ (k ^ 2 + s) := by
    rw [mul_assoc (2 * b₁ * (1 + 2 * Real.sqrt (2 * Real.pi)) * k ^ 2 * T)]
    exact mul_le_mul_of_nonneg_left h1_exp (by positivity)
  have h_T2 : 2 * k * (∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
        (b₂ * T * (V / Real.sqrt L₂) *
          Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2))) ≤
      (2 * k * b₂ * (2 + 16 * Real.sqrt Real.pi * k) + 2 * k * b₂) *
        T * (Real.log T) ^ (k ^ 2 + s) := by
    have h_b₂T : b₂ * T ≤ b₂ * T * (Real.log T) ^ (k ^ 2 + s) :=
      le_mul_of_one_le_right (by positivity) hlogT_pow_ge1
    have h_mul : b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T *
          (L₂ * Real.exp ((k ^ 2 + s / 2) * L₂)) ≤
        b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T * (Real.log T) ^ (k ^ 2 + s) :=
      mul_le_mul_of_nonneg_left h2_exp (by positivity)
    have hr2'' : ∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt L₂) *
            Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ≤
        b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T *
          (L₂ * Real.exp ((k ^ 2 + s / 2) * L₂)) + b₂ * T := by
      have hr2_rew : ∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
            (b₂ * T * (V / Real.sqrt L₂) *
              Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)) ≤
          b₂ * (2 + 8 * Real.sqrt Real.pi * k) * T * L₂ *
            Real.exp ((k ^ 2 + s / 2) * L₂) + b₂ * T := by
        refine le_trans (le_of_eq (intervalIntegral.integral_congr fun V _ ↦ ?_)) hr2
        rw [show 7 * V / (4 * L₂ * L₃) = (7 / 4 : ℝ) * V / (L₂ * L₃) by ring]
      have hweak : b₂ * (2 + 8 * Real.sqrt Real.pi * k) * T * L₂ *
            Real.exp ((k ^ 2 + s / 2) * L₂) + b₂ * T ≤
          b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T *
            (L₂ * Real.exp ((k ^ 2 + s / 2) * L₂)) + b₂ * T := by
        have h1 : 0 ≤ b₂ * Real.sqrt Real.pi * k * T * L₂ *
            Real.exp ((k ^ 2 + s / 2) * L₂) := by positivity
        linarith only [h1]
      exact hr2_rew.trans hweak
    calc 2 * k * (∫ V in L₂..((1 / 2 : ℝ) * L₂ * L₃), Real.exp (2 * k * V) *
          (b₂ * T * (V / Real.sqrt L₂) *
            Real.exp (-(V ^ 2 / L₂) * (1 - 7 * V / (4 * L₂ * L₃)) ^ 2)))
        ≤ 2 * k * (b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T *
            (L₂ * Real.exp ((k ^ 2 + s / 2) * L₂)) + b₂ * T) :=
          mul_le_mul_of_nonneg_left hr2'' (by linarith)
      _ ≤ 2 * k * (b₂ * (2 + 16 * Real.sqrt Real.pi * k) * T * (Real.log T) ^ (k ^ 2 + s) +
            b₂ * T * (Real.log T) ^ (k ^ 2 + s)) :=
          mul_le_mul_of_nonneg_left (add_le_add h_mul h_b₂T) (by linarith)
      _ = _ := by ring
  have h_T3 : 2 * b₃ * k * T ≤ 2 * b₃ * k * T * (Real.log T) ^ (k ^ 2 + s) :=
    le_mul_of_one_le_right (by positivity) hlogT_pow_ge1
  have h_sum := add_le_add (add_le_add (add_le_add h_T0 h_T1) h_T2) h_T3
  dsimp only [L₂, L₃] at h_sum
  exact hsplit.trans (h_sum.trans_eq (by dsimp [D₃]; ring))

/-- Intended-domain non-vacuity witness instantiating Soundararajan's conditional dyadic moment
bound at `k = 1` and `s = 1`. -/
theorem soundararajan_bounds_nonvacuous (hRH : RiemannHypothesis) :
    ∃ D₃ > 0, ∃ T₀ ≥ Real.exp (Real.exp 1),
      ∫ t in T₀..(2 * T₀), ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ (2 * (1 : ℝ)) ≤
        D₃ * T₀ * (Real.log T₀) ^ ((1 : ℝ) ^ 2 + 1) := by
  obtain ⟨D₃, hD₃, T₁, hT₁, hb₁⟩ := exists_zetaDyadicMoment_le_of_rh_of_pos hRH (k := 1) (s := 1)
    le_rfl zero_lt_one
  exact ⟨D₃, hD₃, T₁, hT₁, hb₁ T₁ le_rfl⟩

end RiemannZeta
