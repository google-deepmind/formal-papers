module

public import PaperLib.InformationTheory.VectorQuantization.CubeApproximation
public import PaperLib.InformationTheory.VectorQuantization.Defs
public import PaperLib.InformationTheory.VectorQuantization.HypercubeConstant
public import PaperLib.InformationTheory.VectorQuantization.Pierce
public import Mathlib.Order.LiminfLimsup

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Graf–Luschgy Regular Zador Theorem: Universal `liminf` Lower Bound

Proves the unconditional `liminf` asymptotic lower bound of Graf–Luschgy's regular Zador theorem
for any finite Borel measure `P` on `ℝ^d` (`1 ≤ d`), any positive-definite seminorm `N`, and any
order `r > 0`, in both `ℝ≥0∞`-valued and guarded real-valued forms.

## Main declarations

- `InformationTheory.le_liminf_optQuantizationDistortion_zador`
- `InformationTheory.le_liminf_optQuantizationError_zador`
- `InformationTheory.le_liminf_realOptQuantizationDistortion_zador`
- `InformationTheory.le_liminf_realOptQuantizationError_zador`

## References

- P. L. Zador, *Asymptotic quantization error of continuous signals and the quantization dimension*,
  IEEE Trans. Inform. Theory **28** (1982), 139–149.
- S. Graf and H. Luschgy, *Foundations of Quantization for Probability Distributions*,
  Lecture Notes in Math. **1730**, Springer, 2000, Section 6.2 (Theorem 6.2).
* Guillaume Boutoille, Gilles Pagès, *Zador Theorem for optimal quantization with respect to
  Bregman divergences*, arXiv:2604.02354 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

namespace InformationTheory

section ZadorLowerBound

private lemma rnDeriv_eq_ofReal_toReal_ae {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    (fun ξ ↦ ENNReal.ofReal (P.rnDeriv volume ξ).toReal) =ᵐ[volume] P.rnDeriv volume := by
  have hlt : ∀ᵐ ξ ∂volume, P.rnDeriv volume ξ < ⊤ := Measure.rnDeriv_lt_top P volume
  filter_upwards [hlt] with ξ hξ
  exact ENNReal.ofReal_toReal hξ.ne

private lemma integrable_toReal_rnDeriv_volume {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    Integrable (fun ξ ↦ (P.rnDeriv volume ξ).toReal) volume := by
  refine integrable_toReal_of_lintegral_ne_top
    (Measure.measurable_rnDeriv P volume).aemeasurable ?_
  exact (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top P Set.univ)).ne

private lemma integrable_rnDeriv_rpow_of_lt_top {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) {p : ℝ} (hp : 0 ≤ p)
    (hint : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤) :
    Integrable (fun ξ ↦ (P.rnDeriv volume ξ).toReal ^ p) volume := by
  refine ⟨Measurable.aestronglyMeasurable
    (((Measure.measurable_rnDeriv P volume).ennreal_toReal).pow_const p), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖(P.rnDeriv volume ξ).toReal ^ p‖ₑ ≤ (P.rnDeriv volume ξ) ^ p := fun ξ ↦ by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp]
    exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp
  exact (lintegral_mono hle).trans_lt hint

private lemma lintegral_rnDeriv_rpow_eq_ofReal_integral {d : ℕ}
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] {p : ℝ} (hp : 0 ≤ p)
    (hint : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤) :
    ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) := by
  have h_ae : (fun ξ ↦ (P.rnDeriv volume ξ) ^ p) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal ((P.rnDeriv volume ξ).toReal ^ p) := by
    filter_upwards [rnDeriv_eq_ofReal_toReal_ae P] with ξ hξ
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp, hξ]
  rw [lintegral_congr_ae h_ae]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_rnDeriv_rpow_of_lt_top P hp hint)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p)).symm

private lemma measurable_finset_inf'_seminormDist_rpow {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d)))
    (Γ : Finset (EuclideanSpace ℝ (Fin d))) (hΓ : Γ.Nonempty) (r : ℝ) :
    Measurable fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r := by
  have hmeas_a : ∀ a : EuclideanSpace ℝ (Fin d),
      Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ seminormDist N ξ a) := fun a ↦
    ((continuous_seminorm N).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
  have hmeas_inf : Measurable fun ξ ↦ Γ.inf' hΓ fun a ↦ seminormDist N ξ a := by
    classical
    induction hΓ using Finset.Nonempty.cons_induction with
    | singleton a => simpa using hmeas_a a
    | cons a s _ hs ih =>
      simp_rw [Finset.inf'_cons hs]
      exact (hmeas_a a).min ih
  exact hmeas_inf.pow_const r

private lemma ennreal_le_liminf_of_eventually_le_add {u : ℕ → ℝ≥0∞} {c err : ℝ≥0∞}
    (herr : err ≠ ⊤) (hev : ∀ᶠ n : ℕ in atTop, c ≤ u n + err) :
    c ≤ Filter.liminf u atTop + err := by
  by_contra hlt
  push Not at hlt
  have hlim_top : Filter.liminf u atTop ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hlt
    exact not_top_lt hlt
  obtain ⟨b, hb1, hb2⟩ := exists_between hlt
  let δ : ℝ≥0∞ := (b - (Filter.liminf u atTop + err)) / 2
  have hdiff_pos : 0 < b - (Filter.liminf u atTop + err) := tsub_pos_of_lt hb1
  have hdiff_top : b - (Filter.liminf u atTop + err) ≠ ⊤ :=
    (tsub_le_self.trans_lt hb2.lt_top).ne
  have hδ_pos : 0 < δ := ENNReal.half_pos hdiff_pos.ne'
  have hlim_lt : Filter.liminf u atTop < Filter.liminf u atTop + δ :=
    ENNReal.lt_add_right hlim_top hδ_pos.ne'
  have hfreq : ∃ᶠ n : ℕ in atTop, u n < Filter.liminf u atTop + δ :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hlim_lt
  obtain ⟨n, hn_lt, hn_le⟩ := (hfreq.and_eventually hev).exists
  have h_sum_lt : Filter.liminf u atTop + err + δ < b := by
    calc Filter.liminf u atTop + err + δ
      _ < Filter.liminf u atTop + err + (b - (Filter.liminf u atTop + err)) :=
          ENNReal.add_lt_add_left (ENNReal.add_ne_top.mpr ⟨hlim_top, herr⟩)
            (ENNReal.half_lt_self hdiff_pos.ne' hdiff_top)
      _ = b := add_tsub_cancel_of_le hb1.le
  have h_chain : c < c := calc
    c ≤ u n + err := hn_le
    _ ≤ (Filter.liminf u atTop + δ) + err := add_le_add hn_lt.le le_rfl
    _ = Filter.liminf u atTop + err + δ := by rw [add_assoc, add_comm δ err, ← add_assoc]
    _ < b := h_sum_lt
    _ < c := hb2
  exact lt_irrefl c h_chain

/-- **Graf–Luschgy Regular Zador Theorem** (`thm:vq-zador(b)` universal `liminf` lower bound):
for any `d ≥ 1`, positive-definite seminorm `N`, `r > 0`, and finite Borel measure `P`,
`Q_r([0, 1]^d, N) * (∫ (dP^a / dλ_d)^{d/(d+r)})^{(d+r)/d} ≤
  liminf_{n→∞} n^{r/d} e_{r,n}(P, N)^r`. -/
theorem le_liminf_optQuantizationDistortion_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop := by
  classical
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp_pos : 0 < p := by positivity
  have hp_le1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hq_pos : 0 < q := by positivity
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ (P.rnDeriv volume ξ).toReal
  have hh_nn : ∀ ξ, 0 ≤ h ξ := fun _ ↦ ENNReal.toReal_nonneg
  have hh_int : Integrable h volume := integrable_toReal_rnDeriv_volume P
  have hae_h : (fun ξ ↦ ENNReal.ofReal (h ξ)) =ᵐ[volume] P.rnDeriv volume :=
    rnDeriv_eq_ofReal_toReal_ae P
  let u : ℕ → ℝ≥0∞ := fun n ↦
    ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
      optQuantizationDistortion (seminormDist N) P Set.univ r n
  obtain ⟨C_g, hCg_nn, hgrid⟩ := cubeMidpointGrid_seminorm_le N
  have h_box_bound : ∀ (R : ℝ), 0 < R →
      hypercubeConstantENNReal d N r *
        ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q) ≤
      Filter.liminf u atTop := by
    intro R hR
    let x0 : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun _ ↦ -R
    let L : ℝ := 2 * R
    have hL : 0 < L := by positivity
    have hbox_eq : boxClosed x0 L = symmBox d R := (symmBox_eq_boxClosed d R).symm
    have h_theta_bound : ∀ (θ ε : ℝ), θ ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        ε ∈ Set.Ioo (0 : ℝ) 1 → ∀ k : ℕ, 1 ≤ k →
        ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) *
          ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q) ≤
        Filter.liminf u atTop +
          ENNReal.ofReal ((2 * (C_g * Real.sqrt (d : ℝ) * R)) ^ r * ε ^ (-r / (d : ℝ)) *
            ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) := by
      intro θ ε hθ hε k hk
      obtain ⟨M, _, hstep⟩ := localized_cube_step_lower_bound hd N hN hθ
      let c : (Fin d → Fin k) → ℝ := fun j ↦
        ((L / k) ^ d)⁻¹ * ∫ y in boxCell x0 L k j, h y
      have hc_nn : ∀ j, 0 ≤ c j := fun j ↦ mul_nonneg
        (inv_nonneg.mpr (pow_nonneg (div_nonneg hL.le (Nat.cast_nonneg k)) d))
        (setIntegral_nonneg (measurableSet_boxCell x0 L k j) fun y _ ↦ hh_nn y)
      have h_avg_rpow_eq : ∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p =
          ∑ j : Fin d → Fin k, c j ^ p * (L / k) ^ d := by
        rw [← hbox_eq]
        exact setIntegral_boxClosed_cubeAverage_rpow_eq_sum x0 hL hk hp_pos
      let κ : ℝ := C_g * Real.sqrt (d : ℝ) * R
      have hκ_nn : 0 ≤ κ := by positivity
      let err_real : ℝ := (2 * κ) ^ r * ε ^ (-r / (d : ℝ)) *
        ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|
      let err : ℝ≥0∞ := ENNReal.ofReal err_real
      have hε_pos : 0 < ε := hε.1
      let c_low : ℝ≥0∞ :=
        ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) *
          ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q)
      have h_ev_bound : ∀ᶠ n : ℕ in atTop, c_low ≤ u n + err := by
        obtain ⟨N₁, hN₁⟩ := exists_nat_ge (1 / ε)
        obtain ⟨N₂, hN₂⟩ := exists_nat_ge (((k ^ d : ℝ) * (M : ℝ)) / ε)
        filter_upwards [eventually_ge_atTop (max 1 (max N₁ N₂))] with n hn
        have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
        have hn_N1 : N₁ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
        have hn_N2 : N₂ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have h_eps_n_ge1 : 1 ≤ ε * (n : ℝ) := by
          rw [← div_le_iff₀' hε_pos]
          exact hN₁.trans (by exact_mod_cast hn_N1)
        have h_kM_le : (k ^ d : ℝ) * (M : ℝ) ≤ ε * (n : ℝ) := by
          rw [← div_le_iff₀' hε_pos]
          exact hN₂.trans (by exact_mod_cast hn_N2)
        let m_n : ℕ := Nat.floor ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
        have hm_ge1 : 1 ≤ m_n :=
          Nat.le_floor (by exact_mod_cast Real.one_le_rpow h_eps_n_ge1 (one_div_pos.mpr hd_pos).le)
        have hm_pos : (0 : ℝ) < m_n := by exact_mod_cast hm_ge1
        have hm_le : (m_n : ℝ) ^ d ≤ ε * (n : ℝ) := by
          calc (m_n : ℝ) ^ d
            _ = (m_n : ℝ) ^ (d : ℝ) := (Real.rpow_natCast _ d).symm
            _ ≤ ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ))) ^ (d : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg m_n) (Nat.floor_le (by positivity)) hd_pos.le
            _ = ε * (n : ℝ) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have hm_ge_half : (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / 2 ≤ m_n := by
          have hlt := Nat.lt_floor_add_one ((ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)))
          have h2m : (m_n : ℝ) + 1 ≤ 2 * (m_n : ℝ) := by
            linarith [show (1 : ℝ) ≤ m_n by exact_mod_cast hm_ge1]
          linarith
        let Δ_n : Finset (EuclideanSpace ℝ (Fin d)) := cubeMidpointGrid x0 L m_n
        have hΔ_card : Δ_n.card ≤ Nat.floor (ε * (n : ℝ)) :=
          (card_cubeMidpointGrid_le x0 L m_n).trans (Nat.le_floor (by exact_mod_cast hm_le))
        let N_pts : ℕ := n + Nat.floor (ε * (n : ℝ))
        have h_n_le_Npts : (N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ) ≤ (1 + 2 * ε) * (n : ℝ) := by
          have hfl : (Nat.floor (ε * (n : ℝ)) : ℝ) ≤ ε * (n : ℝ) :=
            Nat.floor_le (by positivity)
          dsimp [N_pts]
          push_cast
          linarith
        have h_n_factor : (1 + 2 * ε) ^ (-r / (d : ℝ)) ≤
            ((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ)) *
              (n : ℝ) ^ (r / (d : ℝ)) := by
          have hpos_sum : 0 < (N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ) := by positivity
          have hpow : ((1 + 2 * ε) * (n : ℝ)) ^ (-r / (d : ℝ)) ≤
              ((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ)) :=
            Real.rpow_le_rpow_of_nonpos hpos_sum h_n_le_Npts (by
              rw [neg_div, neg_nonpos]; exact (div_pos hr hd_pos).le)
          rw [Real.mul_rpow (by positivity) hn_pos.le] at hpow
          have hmul := mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hn_pos.le (r / (d : ℝ)))
          rw [mul_assoc, ← Real.rpow_add hn_pos, neg_div, neg_add_cancel,
            Real.rpow_zero, mul_one] at hmul
          simpa [neg_div] using hmul
        have h_mn_factor : (n : ℝ) ^ (r / (d : ℝ)) * (κ / (m_n : ℝ)) ^ r ≤
            (2 * κ) ^ r * ε ^ (-r / (d : ℝ)) := by
          have hinv : (m_n : ℝ)⁻¹ ≤ 2 * (ε * (n : ℝ)) ^ (-(1 : ℝ) / (d : ℝ)) := by
            have h1 : (m_n : ℝ)⁻¹ ≤ 2 / (ε * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) := by
              rw [inv_eq_one_div, div_le_div_iff₀ hm_pos (by positivity)]
              linarith
            refine h1.trans_eq ?_
            rw [div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_div]
          have hκ_div : κ / (m_n : ℝ) ≤ 2 * κ * ε ^ (-(1 : ℝ) / (d : ℝ)) *
              (n : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
            rw [div_eq_mul_inv]
            refine (mul_le_mul_of_nonneg_left hinv hκ_nn).trans_eq ?_
            rw [Real.mul_rpow hε_pos.le hn_pos.le]
            ring
          have hrpow := Real.rpow_le_rpow (div_nonneg hκ_nn hm_pos.le) hκ_div hr.le
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hε_pos.le, ← Real.rpow_mul hn_pos.le,
            show (-(1 : ℝ) / (d : ℝ)) * r = -r / (d : ℝ) by ring] at hrpow
          have h_n_cancel : (n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ)) = 1 := by
            rw [← Real.rpow_add hn_pos, neg_div, add_neg_cancel, Real.rpow_zero]
          calc (n : ℝ) ^ (r / (d : ℝ)) * (κ / (m_n : ℝ)) ^ r
            _ ≤ (n : ℝ) ^ (r / (d : ℝ)) *
                ((2 * κ) ^ r * ε ^ (-r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ))) :=
              mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hn_pos.le _)
            _ = (2 * κ) ^ r * ε ^ (-r / (d : ℝ)) *
                ((n : ℝ) ^ (r / (d : ℝ)) * (n : ℝ) ^ (-r / (d : ℝ))) := by ring
            _ = (2 * κ) ^ r * ε ^ (-r / (d : ℝ)) := by rw [h_n_cancel, mul_one]
        dsimp [u]
        rw [optQuantizationDistortion_def, ENNReal.mul_iInf_of_ne
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne' ENNReal.ofReal_ne_top,
          ENNReal.iInf_add]
        refine le_iInf fun Γ ↦ ?_
        rw [ENNReal.mul_iInf_of_ne
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne' ENNReal.ofReal_ne_top,
          ENNReal.iInf_add]
        refine le_iInf fun _ ↦ ?_
        rw [ENNReal.mul_iInf_of_ne
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne' ENNReal.ofReal_ne_top,
          ENNReal.iInf_add]
        refine le_iInf fun hΓ ↦ ?_
        rw [ENNReal.mul_iInf_of_ne
          (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn_pos _)).ne' ENNReal.ofReal_ne_top,
          ENNReal.iInf_add]
        refine le_iInf fun hcard ↦ ?_
        let Γ_tilde : Finset (EuclideanSpace ℝ (Fin d)) := Γ ∪ Δ_n
        have hΓt_ne : Γ_tilde.Nonempty := hΓ.mono Finset.subset_union_left
        have hΓt_card : Γ_tilde.card ≤ N_pts :=
          (Finset.card_union_le Γ Δ_n).trans (Nat.add_le_add hcard hΔ_card)
        have hstep_Γt := hstep hr x0 hL hk c hc_nn N_pts Γ_tilde hΓt_ne hΓt_card
        let g_t : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ :=
          fun ξ ↦ (Γ_tilde.inf' hΓt_ne fun a ↦ seminormDist N ξ a) ^ r
        have hg_t_meas : Measurable g_t :=
          measurable_finset_inf'_seminormDist_rpow N Γ_tilde hΓt_ne r
        have hg_t_le_Γ : ∀ ξ, g_t ξ ≤ (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r := fun ξ ↦
          ENNReal.rpow_le_rpow (Finset.inf'_mono _ Finset.subset_union_left hΓ) hr.le
        have hg_t_le_Δ : ∀ ξ ∈ symmBox d R, g_t ξ ≤ ENNReal.ofReal ((κ / (m_n : ℝ)) ^ r) := by
          intro ξ hξ
          have hξ_closed : ∀ i : Fin d, ξ i ∈ Set.Icc (x0 i) (x0 i + L) := fun i ↦ by
            have := hξ i
            simpa [x0, L, show -R + 2 * R = R by ring] using this
          obtain ⟨b, hb_Δ, hb_dist⟩ := hgrid x0 hL.le hm_ge1 ξ hξ_closed
          have hb_t : b ∈ Γ_tilde := Finset.mem_union_right Γ hb_Δ
          have hinf_le : (Γ_tilde.inf' hΓt_ne fun a ↦ seminormDist N ξ a) ≤
              ENNReal.ofReal (κ / (m_n : ℝ)) := by
            refine (Finset.inf'_le (fun a ↦ seminormDist N ξ a) hb_t).trans ?_
            rw [seminormDist_apply]
            refine ENNReal.ofReal_le_ofReal (hb_dist.trans_eq ?_)
            dsimp [κ, L]
            field_simp [hm_pos.ne']
          rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hκ_nn hm_pos.le) hr.le]
          exact ENNReal.rpow_le_rpow hinf_le hr.le
        have hsum_cells : (∑ j : Fin d → Fin k, ENNReal.ofReal (c j) *
            ∫⁻ ξ in boxCell x0 L k j, g_t ξ ∂volume) =
            ∫⁻ ξ in symmBox d R, ENNReal.ofReal (cubeAverage h x0 L k ξ) * g_t ξ ∂volume := by
          have heach : ∀ j : Fin d → Fin k,
              ENNReal.ofReal (c j) * ∫⁻ ξ in boxCell x0 L k j, g_t ξ ∂volume =
              ∫⁻ ξ in boxCell x0 L k j,
                ENNReal.ofReal (cubeAverage h x0 L k ξ) * g_t ξ ∂volume := fun j ↦ by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun (measurableSet_boxCell x0 L k j) fun ξ hξ ↦ ?_
            rw [cubeAverage_eq_of_mem_boxCell h x0 L k hξ]
          simp_rw [heach]
          have hdisj : ((Finset.univ : Finset (Fin d → Fin k)) :
              Set (Fin d → Fin k)).PairwiseDisjoint (boxCell x0 L k) := fun j₁ _ j₂ _ hne ↦
                pairwiseDisjoint_boxCell x0 L k (Set.mem_univ j₁) (Set.mem_univ j₂) hne
          rw [← lintegral_biUnion_finset hdisj (fun j _ ↦ measurableSet_boxCell x0 L k j)]
          rw [show (⋃ j ∈ (Finset.univ : Finset (Fin d → Fin k)), boxCell x0 L k j) =
            box x0 L from by
              simpa only [Finset.mem_univ, Set.iUnion_true] using iUnion_boxCell_eq x0 hL hk,
            ← hbox_eq, Measure.restrict_congr_set (box_ae_eq_boxClosed x0 L)]
        have h_split_avg :
            ∫⁻ ξ in symmBox d R, ENNReal.ofReal (cubeAverage h x0 L k ξ) * g_t ξ ∂volume ≤
            (∫⁻ ξ in symmBox d R, ENNReal.ofReal (h ξ) * g_t ξ ∂volume) +
              ∫⁻ ξ in symmBox d R,
                ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| * g_t ξ ∂volume := by
          have hmeas1 : Measurable fun ξ ↦ ENNReal.ofReal (h ξ) * g_t ξ :=
            ((Measure.measurable_rnDeriv P volume).ennreal_toReal.ennreal_ofReal).mul hg_t_meas
          rw [← lintegral_add_left hmeas1]
          refine lintegral_mono fun ξ ↦ ?_
          rw [← add_mul]
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_add (hh_nn ξ) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          linarith [le_abs_self (cubeAverage h x0 L k ξ - h ξ)]
        have h_main_le : ∫⁻ ξ in symmBox d R, ENNReal.ofReal (h ξ) * g_t ξ ∂volume ≤
            quantizationDistortion (seminormDist N) P r Γ := by
          calc ∫⁻ ξ in symmBox d R, ENNReal.ofReal (h ξ) * g_t ξ ∂volume
            _ ≤ ∫⁻ ξ, ENNReal.ofReal (h ξ) * g_t ξ ∂volume :=
                lintegral_mono' Measure.restrict_le_self le_rfl
            _ = ∫⁻ ξ, P.rnDeriv volume ξ * g_t ξ ∂volume :=
                lintegral_congr_ae (hae_h.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ])
            _ = ∫⁻ ξ, g_t ξ ∂(volume.withDensity (P.rnDeriv volume)) :=
                (lintegral_withDensity_eq_lintegral_mul volume
                  (Measure.measurable_rnDeriv P volume) hg_t_meas).symm
            _ ≤ ∫⁻ ξ, g_t ξ ∂P :=
                lintegral_mono' (Measure.withDensity_rnDeriv_le P volume) le_rfl
            _ ≤ ∫⁻ ξ, (Γ.inf' hΓ fun a ↦ seminormDist N ξ a) ^ r ∂P :=
                lintegral_mono hg_t_le_Γ
            _ = quantizationDistortion (seminormDist N) P r Γ :=
                (quantizationDistortion_of_nonempty _ _ _ hΓ).symm
        have h_err_le : ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            ∫⁻ ξ in symmBox d R,
              ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| * g_t ξ ∂volume ≤ err := by
          have hmeas_symm : MeasurableSet (symmBox d R) := by
            rw [← hbox_eq]; exact measurableSet_boxClosed x0 L
          have hint_abs : IntegrableOn (fun ξ ↦ |cubeAverage h x0 L k ξ - h ξ|)
              (symmBox d R) volume :=
            ((integrable_cubeAverage h x0 L k).sub hh_int).abs.integrableOn
          have h_lint_abs : ∫⁻ ξ in symmBox d R,
              ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| ∂volume =
              ENNReal.ofReal (∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) :=
            (ofReal_integral_eq_lintegral_ofReal hint_abs
              (ae_of_all _ fun _ ↦ abs_nonneg _)).symm
          calc ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                ∫⁻ ξ in symmBox d R,
                  ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| * g_t ξ ∂volume
            _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                ∫⁻ ξ in symmBox d R, ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| *
                  ENNReal.ofReal ((κ / (m_n : ℝ)) ^ r) ∂volume := by
              refine mul_le_mul_right (setLIntegral_mono' hmeas_symm fun ξ hξ ↦ ?_) _
              exact mul_le_mul_right (hg_t_le_Δ ξ hξ) _
            _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ)) * (κ / (m_n : ℝ)) ^ r) *
                ∫⁻ ξ in symmBox d R, ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| ∂volume := by
              rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, mul_comm _ (ENNReal.ofReal _),
                ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
            _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ)) * (κ / (m_n : ℝ)) ^ r *
                ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) := by
              rw [h_lint_abs, ← ENNReal.ofReal_mul (mul_nonneg
                (Real.rpow_nonneg (Nat.cast_nonneg n) _)
                (Real.rpow_nonneg (div_nonneg hκ_nn hm_pos.le) r))]
            _ ≤ err := by
              refine ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_right h_mn_factor
                (setIntegral_nonneg hmeas_symm fun _ _ ↦ abs_nonneg _)
        have hstep_combined : c_low ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
            (∑ j : Fin d → Fin k,
              ENNReal.ofReal (c j) * ∫⁻ ξ in boxCell x0 L k j, g_t ξ ∂volume) := by
          have h_n_split : ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) ≤
              ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                ENNReal.ofReal (((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ))) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
            exact ENNReal.ofReal_le_ofReal (h_n_factor.trans_eq (by ring))
          calc c_low
            _ = (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
                ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q)) *
                ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) := by
              dsimp [c_low]; ring
            _ ≤ (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
                ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p) ^ q)) *
                (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                  ENNReal.ofReal (((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ)))) :=
              mul_le_mul_right h_n_split _
            _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
                  ENNReal.ofReal (((N_pts : ℝ) + (k ^ d : ℝ) * (M : ℝ)) ^ (-r / (d : ℝ))) *
                  ENNReal.ofReal ((∑ j, c j ^ p * (L / k) ^ d) ^ q)) := by
              rw [← h_avg_rpow_eq]; ring
            _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                (∑ j : Fin d → Fin k, ENNReal.ofReal (c j) *
                  ∫⁻ ξ in boxCell x0 L k j, g_t ξ ∂volume) :=
              mul_le_mul_right hstep_Γt _
        calc c_low
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
              ((∫⁻ ξ in symmBox d R, ENNReal.ofReal (h ξ) * g_t ξ ∂volume) +
                ∫⁻ ξ in symmBox d R,
                  ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| * g_t ξ ∂volume) :=
            hstep_combined.trans (mul_le_mul_right (hsum_cells ▸ h_split_avg) _)
          _ = ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                (∫⁻ ξ in symmBox d R, ENNReal.ofReal (h ξ) * g_t ξ ∂volume) +
              ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
                ∫⁻ ξ in symmBox d R,
                  ENNReal.ofReal |cubeAverage h x0 L k ξ - h ξ| * g_t ξ ∂volume := mul_add _ _ _
          _ ≤ ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
              quantizationDistortion (seminormDist N) P r Γ + err :=
            add_le_add (mul_le_mul_right h_main_le _) h_err_le
      exact ennreal_le_liminf_of_eventually_le_add ENNReal.ofReal_ne_top h_ev_bound
    have h_no_k : ∀ (θ ε : ℝ), θ ∈ Set.Ioo (0 : ℝ) (1 / 2) → ε ∈ Set.Ioo (0 : ℝ) 1 →
        ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) *
          ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q) ≤
        Filter.liminf u atTop := by
      intro θ ε hθ hε
      have hh_box : IntegrableOn h (boxClosed x0 L) volume := hh_int.integrableOn
      have htend_l1 : Tendsto (fun k : ℕ ↦
          ∫ ξ in symmBox d R, |cubeAverage h x0 L k ξ - h ξ|) atTop (𝓝 0) := by
        rw [← hbox_eq]; exact tendsto_integral_abs_sub_cubeAverage x0 hL hh_box
      have htend_rp : Tendsto (fun k : ℕ ↦
          ∫ ξ in symmBox d R, (cubeAverage h x0 L k ξ) ^ p)
          atTop (𝓝 (∫ ξ in symmBox d R, (h ξ) ^ p)) := by
        rw [← hbox_eq]; exact tendsto_integral_cubeAverage_rpow hd hr x0 hL hh_nn hh_box
      have htend_lhs : Tendsto (fun k : ℕ ↦
          ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
            ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) *
            ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L (k + 1) ξ) ^ p) ^ q))
          atTop (𝓝 (ENNReal.ofReal ((1 - 2 * θ) ^ ((d : ℝ) + r)) *
            hypercubeConstantENNReal d N r * ENNReal.ofReal ((1 + 2 * ε) ^ (-r / (d : ℝ))) *
            ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q))) := by
        have h_rpow : Tendsto (fun k : ℕ ↦
            ENNReal.ofReal ((∫ ξ in symmBox d R, (cubeAverage h x0 L (k + 1) ξ) ^ p) ^ q))
            atTop (𝓝 (ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q))) := by
          simpa [Function.comp_def] using (ENNReal.continuous_ofReal.comp
            (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hq_pos.le)).tendsto _ |>.comp
              (htend_rp.comp (tendsto_add_atTop_nat 1))
        exact ENNReal.Tendsto.const_mul h_rpow (Or.inr (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hypercubeConstantENNReal_lt_top N hr).ne)
          ENNReal.ofReal_ne_top))
      have htend_rhs : Tendsto (fun k : ℕ ↦ Filter.liminf u atTop +
          ENNReal.ofReal ((2 * (C_g * Real.sqrt (d : ℝ) * R)) ^ r * ε ^ (-r / (d : ℝ)) *
            ∫ ξ in symmBox d R, |cubeAverage h x0 L (k + 1) ξ - h ξ|))
          atTop (𝓝 (Filter.liminf u atTop)) := by
        have h_err0 : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
            ((2 * (C_g * Real.sqrt (d : ℝ) * R)) ^ r * ε ^ (-r / (d : ℝ)) *
              ∫ ξ in symmBox d R, |cubeAverage h x0 L (k + 1) ξ - h ξ|)) atTop (𝓝 0) := by
          have hmul0 : Tendsto (fun k : ℕ ↦
              (2 * (C_g * Real.sqrt (d : ℝ) * R)) ^ r * ε ^ (-r / (d : ℝ)) *
                ∫ ξ in symmBox d R, |cubeAverage h x0 L (k + 1) ξ - h ξ|) atTop (𝓝 0) := by
            simpa using (htend_l1.comp (tendsto_add_atTop_nat 1)).const_mul _
          simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hmul0
        simpa using tendsto_const_nhds.add h_err0
      exact le_of_tendsto_of_tendsto' htend_lhs htend_rhs
        (fun k ↦ h_theta_bound θ ε hθ hε (k + 1) (Nat.succ_pos k))
    let θ_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 4)
    let ε_seq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
    have hθ_mem : ∀ m : ℕ, θ_seq m ∈ Set.Ioo (0 : ℝ) (1 / 2) := fun m ↦
      ⟨by dsimp [θ_seq]; positivity, by
        dsimp [θ_seq]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith⟩
    have hε_mem : ∀ m : ℕ, ε_seq m ∈ Set.Ioo (0 : ℝ) 1 := fun m ↦
      ⟨by dsimp [ε_seq]; positivity, by
        dsimp [ε_seq]; rw [div_lt_one (by positivity)]; linarith⟩
    have htend_θ : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((1 - 2 * θ_seq m) ^ ((d : ℝ) + r))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 - 2 * θ_seq m) atTop (𝓝 1) := by
        have h0 : Tendsto θ_seq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)
      have h2 : Tendsto (fun m : ℕ ↦ (1 - 2 * θ_seq m) ^ ((d : ℝ) + r)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using ((Continuous.rpow_const continuous_id
          fun _ ↦ Or.inr (add_pos hd_pos hr).le).tendsto 1).comp h1
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h2
    have htend_ε : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((1 + 2 * ε_seq m) ^ (-r / (d : ℝ)))) atTop (𝓝 1) := by
      have h1 : Tendsto (fun m : ℕ ↦ 1 + 2 * ε_seq m) atTop (𝓝 1) := by
        have h0 : Tendsto ε_seq atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
      have h2 : Tendsto (fun m : ℕ ↦ (1 + 2 * ε_seq m) ^ (-r / (d : ℝ))) atTop (𝓝 1) := by
        have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (-r / (d : ℝ))) 1 :=
          ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl one_ne_zero)
        simpa [Function.comp_def] using hcont.tendsto.comp h1
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 1).comp h2
    have htend_prod : Tendsto (fun m : ℕ ↦
        ENNReal.ofReal ((1 - 2 * θ_seq m) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
          ENNReal.ofReal ((1 + 2 * ε_seq m) ^ (-r / (d : ℝ))) *
          ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q))
        atTop (𝓝 (hypercubeConstantENNReal d N r *
          ENNReal.ofReal ((∫ ξ in symmBox d R, (h ξ) ^ p) ^ q))) := by
      have hmul1 : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal ((1 - 2 * θ_seq m) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r)
          atTop (𝓝 (1 * hypercubeConstantENNReal d N r)) :=
        ENNReal.Tendsto.mul_const htend_θ (Or.inr (hypercubeConstantENNReal_lt_top N hr).ne)
      have hmul2 : Tendsto (fun m : ℕ ↦
          ENNReal.ofReal ((1 - 2 * θ_seq m) ^ ((d : ℝ) + r)) * hypercubeConstantENNReal d N r *
            ENNReal.ofReal ((1 + 2 * ε_seq m) ^ (-r / (d : ℝ))))
          atTop (𝓝 (hypercubeConstantENNReal d N r * 1)) :=
        ENNReal.Tendsto.mul (by simpa using hmul1) (Or.inr ENNReal.one_ne_top) htend_ε
          (Or.inr (hypercubeConstantENNReal_lt_top N hr).ne)
      exact ENNReal.Tendsto.mul_const (by simpa using hmul2) (Or.inr ENNReal.ofReal_ne_top)
    exact le_of_tendsto htend_prod (Eventually.of_forall fun m ↦ h_no_k _ _ (hθ_mem m) (hε_mem m))
  have h_box_enn : ∀ R : ℕ,
      hypercubeConstantENNReal d N r *
        (∫⁻ ξ in symmBox d ((R : ℝ) + 1), (P.rnDeriv volume ξ) ^ p ∂volume) ^ q ≤
      Filter.liminf u atTop := by
    intro R
    have hR : (0 : ℝ) < (R : ℝ) + 1 := by positivity
    have hfin_box : IsFiniteMeasure
        ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (symmBox d ((R : ℝ) + 1))) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_symmBox d hR.le]; exact ENNReal.ofReal_lt_top⟩
    have hint_box : IntegrableOn (fun ξ ↦ (h ξ) ^ p) (symmBox d ((R : ℝ) + 1)) volume :=
      integrable_rpow_of_integrable hp_pos.le hp_le1 hh_int.integrableOn hh_nn
    have h_eq_int : (∫⁻ ξ in symmBox d ((R : ℝ) + 1), (P.rnDeriv volume ξ) ^ p ∂volume) ^ q =
        ENNReal.ofReal ((∫ ξ in symmBox d ((R : ℝ) + 1), (h ξ) ^ p) ^ q) := by
      have h_ae : (fun ξ ↦ (P.rnDeriv volume ξ) ^ p) =ᵐ[volume.restrict (symmBox d ((R : ℝ) + 1))]
          fun ξ ↦ ENNReal.ofReal ((h ξ) ^ p) := by
        filter_upwards [ae_restrict_of_ae hae_h] with ξ hξ
        rw [← ENNReal.ofReal_rpow_of_nonneg (hh_nn ξ) hp_pos.le, hξ]
      rw [lintegral_congr_ae h_ae, ← ofReal_integral_eq_lintegral_ofReal hint_box
        (ae_of_all _ fun ξ ↦ Real.rpow_nonneg (hh_nn ξ) p),
        ENNReal.ofReal_rpow_of_nonneg (setIntegral_nonneg
          (by rw [symmBox_eq_boxClosed]; exact measurableSet_boxClosed _ _)
          fun ξ _ ↦ Real.rpow_nonneg (hh_nn ξ) p) hq_pos.le]
    rw [h_eq_int]
    exact h_box_bound ((R : ℝ) + 1) hR
  have htend_vol : Tendsto (fun R : ℕ ↦
      ∫⁻ ξ in symmBox d ((R : ℝ) + 1), (P.rnDeriv volume ξ) ^ p ∂volume)
      atTop (𝓝 (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume)) := by
    let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun R ξ ↦
      (symmBox d ((R : ℝ) + 1)).indicator (fun x ↦ (P.rnDeriv volume x) ^ p) ξ
    have hF_meas : ∀ R : ℕ, Measurable (F R) := fun R ↦
      ((Measure.measurable_rnDeriv P volume).pow_const p).indicator
        (by rw [symmBox_eq_boxClosed]; exact measurableSet_boxClosed _ _)
    have hF_mono : ∀ᵐ ξ ∂volume, Monotone (fun R ↦ F R ξ) := by
      refine ae_of_all _ fun ξ R₁ R₂ hR ↦ ?_
      by_cases hξ : ξ ∈ symmBox d ((R₁ : ℝ) + 1)
      · have hξ2 : ξ ∈ symmBox d ((R₂ : ℝ) + 1) := fun i ↦ by
          have := hξ i
          have hle : (R₁ : ℝ) + 1 ≤ (R₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hR 1
          exact ⟨by linarith [this.1], by linarith [this.2]⟩
        simp [F, hξ, hξ2]
      · simp [F, hξ]
    have hF_tend : ∀ᵐ ξ ∂volume, Tendsto (fun R ↦ F R ξ) atTop (𝓝 ((P.rnDeriv volume ξ) ^ p)) := by
      refine ae_of_all _ fun ξ ↦ ?_
      obtain ⟨R₀, hR₀⟩ := exists_nat_ge ‖ξ‖
      refine tendsto_atTop_of_eventually_const (i₀ := R₀) fun R hR ↦ ?_
      have hξ_mem : ξ ∈ symmBox d ((R : ℝ) + 1) := fun i ↦ by
        have hpi : |ξ i| ≤ ‖ξ‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
        have habs : |ξ i| ≤ (R : ℝ) + 1 :=
          hpi.trans (hR₀.trans (by exact_mod_cast hR.trans (Nat.le_succ R)))
        exact abs_le.mp habs
      simp [F, hξ_mem]
    have hlim := lintegral_tendsto_of_tendsto_of_monotone
      (fun R ↦ (hF_meas R).aemeasurable) hF_mono hF_tend
    refine hlim.congr fun R ↦ ?_
    rw [lintegral_indicator (by rw [symmBox_eq_boxClosed]; exact measurableSet_boxClosed _ _)]
  have htend_final : Tendsto (fun R : ℕ ↦
      hypercubeConstantENNReal d N r *
        (∫⁻ ξ in symmBox d ((R : ℝ) + 1), (P.rnDeriv volume ξ) ^ p ∂volume) ^ q)
      atTop (𝓝 (hypercubeConstantENNReal d N r *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q)) := by
    have hrpow_tend : Tendsto (fun R : ℕ ↦
        (∫⁻ ξ in symmBox d ((R : ℝ) + 1), (P.rnDeriv volume ξ) ^ p ∂volume) ^ q)
        atTop (𝓝 ((∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q)) :=
      ((ENNReal.continuous_rpow_const (y := q)).tendsto _).comp htend_vol
    exact ENNReal.Tendsto.const_mul hrpow_tend
      (Or.inr (hypercubeConstantENNReal_lt_top N hr).ne)
  exact le_of_tendsto htend_final (Eventually.of_forall h_box_enn)

/-- **Graf–Luschgy Regular Zador Theorem** (`thm:vq-zador(b)` universal `liminf` lower bound,
`L^r`-error form in `ℝ≥0∞`). -/
theorem le_liminf_optQuantizationError_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P] :
    hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ ((d : ℝ) / ((d : ℝ) + r)) ∂volume) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) ≤
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (seminormDist N) P Set.univ r n) atTop := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let e : ℝ≥0∞ ≃o ℝ≥0∞ :=
    { toFun := fun x ↦ x ^ (1 / r)
      invFun := fun x ↦ x ^ r
      left_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]
      right_inv := fun x ↦ by
        dsimp only; rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
      map_rel_iff' := fun {_ _} ↦ ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hr) }
  have hlow := e.monotone (le_liminf_optQuantizationDistortion_zador hd N hN hr P)
  have hlim_eq : e (Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop) =
      Filter.liminf (fun n : ℕ ↦
        ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
          optQuantizationError (seminormDist N) P Set.univ r n) atTop := by
    rw [e.liminf_apply]
    refine Filter.liminf_congr (Eventually.of_forall fun n ↦ ?_)
    dsimp [e]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (one_div_nonneg.mpr hr.le),
      ← Real.rpow_mul (Nat.cast_nonneg n),
      show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
      ← optQuantizationError_def]
  rw [hlim_eq] at hlow
  refine le_trans ?_ hlow
  dsimp [e]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le), ← ENNReal.rpow_mul,
    show (((d : ℝ) + r) / (d : ℝ)) * (1 / r) = ((d : ℝ) + r) / ((d : ℝ) * r) by ring]

private lemma isFinite_and_frequently_lt_of_liminf_lt_top {d : ℕ}
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (P : Measure (EuclideanSpace ℝ (Fin d)))
    (hlim : Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop < ⊤) :
    (∀ᶠ n : ℕ in atTop, optQuantizationDistortion (seminormDist N) P Set.univ r n < ⊤) ∧
      ∃ M : ℝ, 0 < M ∧ ∃ᶠ n : ℕ in atTop,
        ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
          optQuantizationDistortion (seminormDist N) P Set.univ r n < ENNReal.ofReal M := by
  obtain ⟨M, _, hM_lim, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp hlim
  have hM_real : 0 < M := ENNReal.ofReal_pos.mp ((bot_le : (0 : ℝ≥0∞) ≤ _).trans_lt hM_lim)
  have hfreq : ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n < ENNReal.ofReal M :=
    Filter.frequently_lt_of_liminf_lt (by isBoundedDefault) hM_lim
  obtain ⟨n₀, hn₀_lt, hn₀_1⟩ := (hfreq.and_eventually (eventually_ge_atTop 1)).exists
  have hn₀_pos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀_1
  have hopt_n₀ : optQuantizationDistortion (seminormDist N) P Set.univ r n₀ < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hn₀_pos _)).ne']
      at hn₀_lt
    exact (hn₀_lt.trans ENNReal.ofReal_lt_top).false
  refine ⟨?_, M, hM_real, hfreq⟩
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact (optQuantizationDistortion_antitone_card (seminormDist N) P Set.univ r hn).trans_lt hopt_n₀

private lemma real_le_liminf_of_ennreal_le_liminf {u_real : ℕ → ℝ} {u_enn : ℕ → ℝ≥0∞}
    {L_real : ℝ} {L_enn : ℝ≥0∞} (hL_nn : 0 ≤ L_real) (hL_eq : ENNReal.ofReal L_real = L_enn)
    (hu_nn : ∀ n, 0 ≤ u_real n) (hev_eq : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (u_real n) = u_enn n)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop u_real)
    (hle : L_enn ≤ Filter.liminf u_enn atTop) :
    L_real ≤ Filter.liminf u_real atTop := by
  by_cases h0 : L_real = 0
  · rw [h0]; exact Filter.le_liminf_of_le hcobdd (Eventually.of_forall hu_nn)
  · have hL_pos : 0 < L_real := lt_of_le_of_ne hL_nn (Ne.symm h0)
    refine le_of_forall_lt fun a ha ↦ ?_
    let b : ℝ := (a + L_real) / 2
    have hab : a < b := by dsimp [b]; linarith
    have hbL : b < L_real := by dsimp [b]; linarith
    have hb_lt : ENNReal.ofReal b < Filter.liminf u_enn atTop :=
      lt_of_lt_of_le (hL_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr hbL) hle
    have hev_b : ∀ᶠ n : ℕ in atTop, b ≤ u_real n := by
      filter_upwards [Filter.eventually_lt_of_lt_liminf hb_lt, hev_eq] with n hlt heq
      rw [← heq] at hlt
      exact (ENNReal.ofReal_le_ofReal_iff (hu_nn n)).mp hlt.le
    exact hab.trans_le (Filter.le_liminf_of_le hcobdd hev_b)

/-- Real-valued **Graf–Luschgy Regular Zador Theorem** (`thm:vq-zador(b)` `liminf` lower bound
for distortion, guarded against `⊤`-truncation collapse by `liminf < ⊤`). -/
theorem le_liminf_realOptQuantizationDistortion_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hlim : Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop < ⊤) :
    hypercubeConstant d N r *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / (d : ℝ)) ≤
      Filter.liminf (fun n : ℕ ↦
        (n : ℝ) ^ (r / (d : ℝ)) *
          realOptQuantizationDistortion (seminormDist N) P Set.univ r n) atTop := by
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q : ℝ := ((d : ℝ) + r) / (d : ℝ)
  have hp_nn : 0 ≤ p := by positivity
  have hq_nn : 0 ≤ q := by positivity
  have hlow_enn := (le_liminf_optQuantizationDistortion_zador hd N hN hr P).trans_lt hlim
  have hQ_pos : 0 < hypercubeConstantENNReal d N r := hypercubeConstantENNReal_pos hd N hN hr
  have hI_top : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hQ_pos.ne'] at hlow_enn
    exact hlow_enn.false
  have hI_eq : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) :=
    lintegral_rnDeriv_rpow_eq_ofReal_integral P hp_nn hI_top
  have hI_real_nn : 0 ≤ ∫ ξ, (P.rnDeriv volume ξ).toReal ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  have hQ_real_nn : 0 ≤ hypercubeConstant d N r := by
    rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
  have hLHS_nn : 0 ≤ hypercubeConstant d N r *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) ^ q :=
    mul_nonneg hQ_real_nn (Real.rpow_nonneg hI_real_nn q)
  have hLHS_enn : ENNReal.ofReal (hypercubeConstant d N r *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) ^ q) =
      hypercubeConstantENNReal d N r * (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q := by
    rw [ENNReal.ofReal_mul hQ_real_nn, ofReal_hypercubeConstant N hr,
      ← ENNReal.ofReal_rpow_of_nonneg hI_real_nn hq_nn, hI_eq]
  obtain ⟨hev_fin, M, hM_pos, hfreq_M⟩ := isFinite_and_frequently_lt_of_liminf_lt_top N r P hlim
  have hfreq_real : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (seminormDist N) P Set.univ r n ≤ M := by
    refine (hfreq_M.and_eventually hev_fin).mono fun n ⟨hn_lt, hn_fin⟩ ↦ ?_
    rw [← ENNReal.ofReal_toReal hn_fin.ne,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _)] at hn_lt
    exact ((ENNReal.ofReal_lt_ofReal_iff hM_pos).mp hn_lt).le
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ)) *
        realOptQuantizationDistortion (seminormDist N) P Set.univ r n) =
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n := by
    filter_upwards [hev_fin] with n hn_fin
    rw [realOptQuantizationDistortion_def,
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _), ENNReal.ofReal_toReal hn_fin.ne]
  exact real_le_liminf_of_ennreal_le_liminf hLHS_nn hLHS_enn
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realOptQuantizationDistortion_nonneg _ _ _ _ _))
    hev_eq (Filter.IsCoboundedUnder.of_frequently_le hfreq_real)
    (le_liminf_optQuantizationDistortion_zador hd N hN hr P)

/-- Real-valued **Graf–Luschgy Regular Zador Theorem** (`thm:vq-zador(b)` `liminf` lower bound
for `L^r` quantization error, guarded against `⊤`-truncation collapse by `liminf < ⊤`). -/
theorem le_liminf_realOptQuantizationError_zador {d : ℕ} (hd : 1 ≤ d)
    (N : Seminorm ℝ (EuclideanSpace ℝ (Fin d))) (hN : ∀ x, N x = 0 → x = 0)
    {r : ℝ} (hr : 0 < r) (P : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure P]
    (hlim : Filter.liminf (fun n : ℕ ↦
      ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) atTop < ⊤) :
    (hypercubeConstant d N r) ^ (1 / r) *
        (∫ ξ, (P.rnDeriv volume ξ).toReal ^ ((d : ℝ) / ((d : ℝ) + r))) ^
          (((d : ℝ) + r) / ((d : ℝ) * r)) ≤
      Filter.liminf (fun n : ℕ ↦
        (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          realOptQuantizationError (seminormDist N) P Set.univ r n) atTop := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  let p : ℝ := (d : ℝ) / ((d : ℝ) + r)
  let q_err : ℝ := ((d : ℝ) + r) / ((d : ℝ) * r)
  have hp_nn : 0 ≤ p := by positivity
  have hq_err_nn : 0 ≤ q_err := by positivity
  have hlow_enn := (le_liminf_optQuantizationDistortion_zador hd N hN hr P).trans_lt hlim
  have hQ_pos : 0 < hypercubeConstantENNReal d N r := hypercubeConstantENNReal_pos hd N hN hr
  have hI_top : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity), ENNReal.mul_top hQ_pos.ne'] at hlow_enn
    exact hlow_enn.false
  have hI_eq : ∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume =
      ENNReal.ofReal (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) :=
    lintegral_rnDeriv_rpow_eq_ofReal_integral P hp_nn hI_top
  have hI_real_nn : 0 ≤ ∫ ξ, (P.rnDeriv volume ξ).toReal ^ p :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  have hQ_real_nn : 0 ≤ hypercubeConstant d N r := by
    rw [hypercubeConstant_def]; exact ENNReal.toReal_nonneg
  have hLHS_nn : 0 ≤ (hypercubeConstant d N r) ^ (1 / r) *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) ^ q_err :=
    mul_nonneg (Real.rpow_nonneg hQ_real_nn _) (Real.rpow_nonneg hI_real_nn q_err)
  have hLHS_enn : ENNReal.ofReal ((hypercubeConstant d N r) ^ (1 / r) *
      (∫ ξ, (P.rnDeriv volume ξ).toReal ^ p) ^ q_err) =
      hypercubeConstantENNReal d N r ^ (1 / r) *
        (∫⁻ ξ, (P.rnDeriv volume ξ) ^ p ∂volume) ^ q_err := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hQ_real_nn _),
      ← ENNReal.ofReal_rpow_of_nonneg hQ_real_nn (one_div_nonneg.mpr hr.le),
      ofReal_hypercubeConstant N hr,
      ← ENNReal.ofReal_rpow_of_nonneg hI_real_nn hq_err_nn, hI_eq]
  obtain ⟨hev_fin, M, hM_pos, hfreq_M⟩ := isFinite_and_frequently_lt_of_liminf_lt_top N r P hlim
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (seminormDist N) P Set.univ r n) =
      ENNReal.ofReal ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) *
        optQuantizationError (seminormDist N) P Set.univ r n := by
    filter_upwards [hev_fin] with n hn_fin
    have herr_fin : optQuantizationError (seminormDist N) P Set.univ r n ≠ ⊤ := by
      rw [optQuantizationError_def]
      exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr.le) hn_fin.ne
    rw [realOptQuantizationError_def, ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ENNReal.ofReal_toReal herr_fin]
  have hfreq_real : ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
        realOptQuantizationError (seminormDist N) P Set.univ r n ≤ M ^ (1 / r) := by
    refine (hfreq_M.and_eventually hev_eq).mono fun n ⟨hn_lt, heq⟩ ↦ ?_
    have hn_rpow_lt : (ENNReal.ofReal ((n : ℝ) ^ (r / (d : ℝ))) *
        optQuantizationDistortion (seminormDist N) P Set.univ r n) ^ (1 / r) ≤
        ENNReal.ofReal M ^ (1 / r) :=
      ENNReal.rpow_le_rpow hn_lt.le (one_div_nonneg.mpr hr.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        (one_div_nonneg.mpr hr.le), ← Real.rpow_mul (Nat.cast_nonneg n),
      show (r / (d : ℝ)) * (1 / r) = (1 : ℝ) / (d : ℝ) by field_simp [hr.ne', hd_pos.ne'],
      ← optQuantizationError_def, ← heq,
      ENNReal.ofReal_rpow_of_nonneg hM_pos.le (one_div_nonneg.mpr hr.le)] at hn_rpow_lt
    exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hM_pos.le _)).mp hn_rpow_lt
  exact real_le_liminf_of_ennreal_le_liminf hLHS_nn hLHS_enn
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (realOptQuantizationError_nonneg _ _ _ _ _))
    hev_eq (Filter.IsCoboundedUnder.of_frequently_le hfreq_real)
    (le_liminf_optQuantizationError_zador hd N hN hr P)

end ZadorLowerBound

end InformationTheory

end
