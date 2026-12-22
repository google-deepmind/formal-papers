module

public import PaperLib.Geometry.Euclidean.FedererReach
public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Projection

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Colombo–Thibault Hypomonotonicity Equivalence and Euclidean Witnesses

Full characterization of uniform $\rho$-prox-regularity via $(1/\rho)$-hypomonotonicity of the
truncated proximal normal map (Colombo–Thibault Theorem 16) in complete real inner product spaces,
together with concrete non-degenerate witnesses in `EuclideanSpace ℝ (Fin 2)` (in the
`PaperLib.Optimization` namespace):

1. **Hypomonotonicity implies uniform prox-regularity**
   (`PaperLib.Optimization.isUniformlyProxRegular_of_hypomonotone`): proved via
   - local `((ρ⁻¹).toReal + ε)`-prox-regularity on small neighborhoods obtained by integrating the
     tubular squared-distance derivative `t ↦ ⟪y t - π_S(y t), x' - x⟫_ℝ` along
     `y t = x + θ • v + t • (x' - x)` with `θ = √‖x' - x‖`,
   - ray persistence `Metric.nearestPointProj S (x + t • v) = x` for all `0 ≤ t` with
     `ENNReal.ofReal t < ρ` via closedness and supremum continuation along `[0, t]`, and
   - taking `t ↑ ρ` to recover `⟪v, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2`.
2. **Colombo–Thibault characterization**
   (`PaperLib.Optimization.isUniformlyProxRegular_iff_hypomonotone`):
   closed `S ⊆ H` is uniformly `ρ`-prox-regular (`0 < ρ : ℝ≥0∞`) if and only if
   `x ↦ proximalNormalCone S x ∩ Metric.closedBall 0 1` is `(ρ⁻¹).toReal`-hypomonotone.
3. **Concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   - the complement `(Metric.ball 0 r)ᶜ` (`0 < r`) is `ENNReal.ofReal r`-uniformly prox-regular and
     fails `ENNReal.ofReal (2 * r)`-uniform prox-regularity;
   - the planar corner `Metric.planarCornerSet` fails uniform `ρ`-prox-regularity for every `0 < ρ`.

## Main declarations

- `PaperLib.Optimization.nearestPointProj_add_smul_eq_of_hypomonotone`,
  `PaperLib.Optimization.isUniformlyProxRegular_of_hypomonotone`,
  `PaperLib.Optimization.isUniformlyProxRegular_iff_hypomonotone`.
- `PaperLib.Optimization.isUniformlyProxRegular_compl_ball_eucl2`,
  `PaperLib.Optimization.not_isUniformlyProxRegular_compl_ball_two_mul_eucl2`,
  `PaperLib.Optimization.not_isUniformlyProxRegular_planarCornerSet`.

## References

* Emilio Vilches, *Well-posedness for integro-differential sweeping processes of Volterra type*,
  arXiv:2404.07279 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set MeasureTheory
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.Optimization

section ColomboThibault

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_small_radius {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ ENNReal.ofReal R₀ < ρ ∧ (ρ⁻¹).toReal * R₀ ≤ 1 / 2 := by
  by_cases htop : ρ = ⊤
  · subst htop
    exact ⟨1, zero_lt_one, ENNReal.ofReal_lt_top, by simp⟩
  · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    refine ⟨ρ.toReal / 2, half_pos hρ_pos, ?_, ?_⟩
    · conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      rw [ENNReal.ofReal_lt_ofReal_iff hρ_pos]
      linarith
    · rw [ENNReal.toReal_inv, inv_mul_eq_div, div_le_iff₀ hρ_pos]
      linarith

private lemma one_sub_inv_toReal_mul_pos' {ρ : ℝ≥0∞} {θ : ℝ} (hρ : 0 < ρ)
    (hθ : ENNReal.ofReal θ < ρ) : 0 < 1 - (ρ⁻¹).toReal * θ := by
  by_cases htop : ρ = ⊤
  · subst htop
    simp
  · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    have hlt : θ < ρ.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hρ_pos]
      conv_rhs => rw [ENNReal.ofReal_toReal htop]
      exact hθ
    have hdiv : (ρ⁻¹).toReal * θ < 1 := by
      rw [ENNReal.toReal_inv, inv_mul_eq_div, div_lt_one hρ_pos]
      exact hlt
    linarith

private lemma local_prox_regular_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {x v : H} (hx : x ∈ S) (hv : v ∈ proximalNormalCone S x) (hv_norm : ‖v‖ = 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x' ∈ S, ‖x' - x‖ < δ →
      2 * ⟪v, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal + ε) * ‖x' - x‖ ^ 2 := by
  obtain ⟨_, σ, hσ, hle_σ⟩ := mem_proximalNormalCone_iff.mp hv
  obtain ⟨R₀, hR₀_pos, hR₀_lt, hR₀_mul⟩ := exists_small_radius hρ
  let K : ℝ := 2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ :=
    min 1 (min ((1 / (2 * σ + 1)) ^ 2) (min ((R₀ / 2) ^ 2) ((ε / K) ^ 2)))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ_pos, fun x' hx' hx'_norm ↦ ?_⟩
  by_cases hx'x : x' = x
  · subst hx'x
    simp
  · have hnorm_pos : 0 < ‖x' - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx'x)
    let θ : ℝ := Real.sqrt ‖x' - x‖
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr hnorm_pos
    have hθ_sq : θ ^ 2 = ‖x' - x‖ := Real.sq_sqrt hnorm_pos.le
    have hx'_1 : ‖x' - x‖ < 1 := hx'_norm.trans_le (min_le_left _ _)
    have hθ_lt_1 : θ < 1 := by
      dsimp [θ]
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt hnorm_pos.le hx'_1
    have hθ_le_σ : θ ≤ 1 / (2 * σ + 1) := by
      have h1 : ‖x' - x‖ ≤ (1 / (2 * σ + 1)) ^ 2 :=
        hx'_norm.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      dsimp [θ]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * σ + 1))]
      exact Real.sqrt_le_sqrt h1
    have hθ_le_R₀ : θ ≤ R₀ / 2 := by
      have h1 : ‖x' - x‖ ≤ (R₀ / 2) ^ 2 :=
        hx'_norm.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      dsimp [θ]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ R₀ / 2)]
      exact Real.sqrt_le_sqrt h1
    have hθ_le_ε : θ ≤ ε / K := by
      have h1 : ‖x' - x‖ ≤ (ε / K) ^ 2 :=
        hx'_norm.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      dsimp [θ]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ ε / K)]
      exact Real.sqrt_le_sqrt h1
    let r_max : ℝ := θ + ‖x' - x‖
    have hr_max_eq : r_max = θ * (1 + θ) := by
      dsimp [r_max]
      rw [← hθ_sq]
      ring
    have hr_max_le_2θ : r_max ≤ 2 * θ := by
      dsimp [r_max]
      nlinarith
    have hr_max_le_R₀ : r_max ≤ R₀ := by linarith
    have hr_max_lt : ENNReal.ofReal r_max < ρ :=
      (ENNReal.ofReal_le_ofReal hr_max_le_R₀).trans_lt hR₀_lt
    have ha_le : (ρ⁻¹).toReal * r_max ≤ 1 / 2 := by
      have hnn : 0 ≤ (ρ⁻¹).toReal := ENNReal.toReal_nonneg
      exact (mul_le_mul_of_nonneg_left hr_max_le_R₀ hnn).trans hR₀_mul
    have hc_pos : 0 < 1 - (ρ⁻¹).toReal * r_max :=
      one_sub_inv_toReal_mul_pos' hρ hr_max_lt
    let L : ℝ := (1 - (ρ⁻¹).toReal * r_max)⁻¹
    let y : ℝ → H := fun t ↦ x + θ • v + t • (x' - x)
    have hy_cont : Continuous y := by dsimp [y]; fun_prop
    have hy_inf_le : ∀ t ∈ Icc (0 : ℝ) 1, Metric.infDist (y t) S ≤ r_max := fun t ht ↦ by
      have h1 : Metric.infDist (y t) S ≤ dist (y t) x := Metric.infDist_le_dist_of_mem hx
      rw [dist_eq_norm, show y t - x = θ • v + t • (x' - x) by dsimp [y]; abel] at h1
      have htri : ‖θ • v + t • (x' - x)‖ ≤ ‖θ • v‖ + ‖t • (x' - x)‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_of_nonneg hθ_pos.le, hv_norm, mul_one,
        norm_smul, Real.norm_of_nonneg ht.1] at htri
      have hmul : t * ‖x' - x‖ ≤ ‖x' - x‖ := mul_le_of_le_one_left (norm_nonneg _) ht.2
      exact h1.trans (htri.trans (by dsimp [r_max]; linarith))
    have hx_proj0 : x ∈ Metric.metricProjSet S (y 0) := by
      rw [Metric.mem_metricProjSet_iff_inner_le_norm_sq]
      refine ⟨hx, fun q hq ↦ ?_⟩
      have h0 : y 0 - x = θ • v := by simp [y]
      rw [h0, real_inner_smul_left]
      have h2σ : 2 * θ * σ ≤ 1 := by
        have h1 : 2 * θ * σ ≤ 2 * (1 / (2 * σ + 1)) * σ := by
          gcongr
        have h2 : 2 * (1 / (2 * σ + 1)) * σ ≤ 1 := by
          rw [mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
          linarith
        exact h1.trans h2
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hle_σ q hq) (by positivity : 0 ≤ 2 * θ)).trans
        (by rw [← mul_assoc]
            simpa only [one_mul] using mul_le_mul_of_nonneg_right h2σ (sq_nonneg ‖q - x‖))
    have hy0_unp : y 0 ∈ Metric.unpSet S :=
      mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo
        ((ENNReal.ofReal_le_ofReal (hy_inf_le 0 ⟨le_rfl, zero_le_one⟩)).trans_lt hr_max_lt)
    have hproj_y0 : Metric.nearestPointProj S (y 0) = x :=
      (Metric.eq_nearestPointProj_of_mem_unpSet hy0_unp hx_proj0).symm
    let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Metric.infDist (y t) S ^ 2
    let φ' : ℝ → ℝ := fun t ↦ ⟪y t - Metric.nearestPointProj S (y t), x' - x⟫_ℝ
    have hφ_0 : φ 0 = (1 / 2 : ℝ) * θ ^ 2 := by
      have hd0 : Metric.infDist (y 0) S = θ := by
        rw [← Metric.dist_nearestPointProj_of_mem_unpSet hy0_unp, hproj_y0, dist_eq_norm,
          show y 0 - x = θ • v by simp [y], norm_smul, Real.norm_of_nonneg hθ_pos.le, hv_norm,
          mul_one]
      simp [φ, hd0]
    have hφ_1 : φ 1 ≤ (1 / 2 : ℝ) * θ ^ 2 := by
      have hd1 : Metric.infDist (y 1) S ≤ θ := by
        have hle := Metric.infDist_le_dist_of_mem (x := y 1) hx'
        rw [dist_eq_norm, show y 1 - x' = θ • v by dsimp [y]; rw [one_smul]; abel,
          norm_smul, Real.norm_of_nonneg hθ_pos.le, hv_norm, mul_one] at hle
        exact hle
      have hsq : Metric.infDist (y 1) S ^ 2 ≤ θ ^ 2 := by
        have hd_nn := Metric.infDist_nonneg (x := y 1) (s := S)
        gcongr
      dsimp [φ]
      linarith
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hyt_lt : ENNReal.ofReal (Metric.infDist (y t) S) < ρ :=
        (ENNReal.ofReal_le_ofReal (hy_inf_le t ht)).trans_lt hr_max_lt
      have hfd := hasFDerivAt_infDist_sq_of_hypomonotone hS_ne hS_cl hρ hhypo hyt_lt
      have hy_deriv : HasDerivAt y (x' - x) t := by
        simpa [y] using ((hasDerivAt_id t).smul_const (x' - x)).const_add (x + θ • v)
      have hcomp := (hfd.comp_hasDerivAt t hy_deriv).const_mul (1 / 2 : ℝ)
      have hφ'_eq :
          (1 / 2 : ℝ) * (((2 : ℝ) • innerSL ℝ (y t - Metric.nearestPointProj S (y t)))
            (x' - x)) = φ' t := by
        dsimp [φ']
        simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]
        ring
      exact hφ'_eq ▸ hcomp
    have hproj_cont : ContinuousOn (fun t ↦ Metric.nearestPointProj S (y t)) (Icc 0 1) := by
      have hlip := (lipschitzOnWith_nearestPointProj_of_hypomonotone hS_ne hS_cl hρ hhypo
        hr_max_lt).continuousOn
      exact hlip.comp hy_cont.continuousOn fun t ht ↦ hy_inf_le t ht
    have hφ'_cont : ContinuousOn φ' (Icc 0 1) :=
      ((hy_cont.continuousOn.sub hproj_cont).inner continuousOn_const)
    have hint_φ' : IntervalIntegrable φ' volume 0 1 :=
      hφ'_cont.intervalIntegrable_of_Icc zero_le_one
    have hftc : ∫ t in (0 : ℝ)..1, φ' t = φ 1 - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_φ'
    let lhs : ℝ → ℝ := fun t ↦ θ * ⟪v, x' - x⟫_ℝ + ((1 - L) * ‖x' - x‖ ^ 2) * t
    have hle_on : ∀ t ∈ Icc (0 : ℝ) 1, lhs t ≤ φ' t := fun t ht ↦ by
      have hp_lip : ‖Metric.nearestPointProj S (y t) - x‖ ≤ L * t * ‖x' - x‖ := by
        conv_lhs => rw [← hproj_y0]
        have hbd := norm_nearestPointProj_sub_le_of_hypomonotone hS_ne hS_cl hρ hhypo hr_max_lt
          (hy_inf_le t ht) (hy_inf_le 0 ⟨le_rfl, zero_le_one⟩)
        have hyt_sub : y t - y 0 = t • (x' - x) := by dsimp [y]; simp
        rw [hyt_sub, norm_smul, Real.norm_of_nonneg ht.1] at hbd
        simpa [L, mul_assoc] using hbd
      have hcs : ⟪Metric.nearestPointProj S (y t) - x, x' - x⟫_ℝ ≤ L * t * ‖x' - x‖ ^ 2 := by
        calc
          ⟪Metric.nearestPointProj S (y t) - x, x' - x⟫_ℝ
              ≤ ‖Metric.nearestPointProj S (y t) - x‖ * ‖x' - x‖ := real_inner_le_norm _ _
          _ ≤ (L * t * ‖x' - x‖) * ‖x' - x‖ :=
              mul_le_mul_of_nonneg_right hp_lip (norm_nonneg _)
          _ = L * t * ‖x' - x‖ ^ 2 := by ring
      have hsplit : y t - Metric.nearestPointProj S (y t) =
          θ • v + t • (x' - x) - (Metric.nearestPointProj S (y t) - x) := by
        dsimp [y]
        abel
      dsimp [φ', lhs]
      rw [hsplit, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      linarith
    have hint_lhs : IntervalIntegrable lhs volume 0 1 :=
      (by dsimp [lhs]; fun_prop : Continuous lhs).continuousOn.intervalIntegrable_of_Icc
        zero_le_one
    have hlhs_int : ∫ t in (0 : ℝ)..1, lhs t =
        θ * ⟪v, x' - x⟫_ℝ + ((1 - L) / 2) * ‖x' - x‖ ^ 2 := by
      let F : ℝ → ℝ := fun t ↦
        (θ * ⟪v, x' - x⟫_ℝ) * t + (((1 - L) * ‖x' - x‖ ^ 2) / 2) * t ^ 2
      have hF : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt F (lhs t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ (θ * ⟪v, x' - x⟫_ℝ) * s) (θ * ⟪v, x' - x⟫_ℝ) t := by
          simpa using (hasDerivAt_id t).const_mul (θ * ⟪v, x' - x⟫_ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ (((1 - L) * ‖x' - x‖ ^ 2) / 2) * s ^ 2)
            (((1 - L) * ‖x' - x‖ ^ 2) * t) t := by
          have hp := (hasDerivAt_pow 2 t).const_mul (((1 - L) * ‖x' - x‖ ^ 2) / 2)
          have hpow_eq :
              (((1 - L) * ‖x' - x‖ ^ 2) / 2) * ((2 : ℕ) * t ^ (2 - 1)) =
                ((1 - L) * ‖x' - x‖ ^ 2) * t := by
            norm_num
            ring
          exact hpow_eq ▸ hp
        convert h1.add h2 using 1
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_lhs]
      dsimp [F]
      ring
    have hint_le := intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_φ' hle_on
    rw [hlhs_int, hftc] at hint_le
    have hmul_θ : 2 * θ * ⟪v, x' - x⟫_ℝ ≤ (L - 1) * ‖x' - x‖ ^ 2 := by linarith
    have hL_sub : (L - 1) / θ ≤ (ρ⁻¹).toReal + ε := by
      let a : ℝ := (ρ⁻¹).toReal * r_max
      have h1a_ge : 1 / 2 ≤ 1 - a := by linarith [ha_le]
      have hL_eq : L - 1 = a / (1 - a) := by
        dsimp [L, a]
        field_simp [hc_pos.ne']
        ring
      have hdiv_eq : (L - 1) / θ = ((ρ⁻¹).toReal * (1 + θ)) / (1 - a) := by
        rw [hL_eq]
        dsimp [a]
        rw [hr_max_eq]
        field_simp [hc_pos.ne', hθ_pos.ne']
      have hdiff_eq : (L - 1) / θ - (ρ⁻¹).toReal =
          ((ρ⁻¹).toReal * (θ + a)) / (1 - a) := by
        rw [hdiv_eq]
        field_simp [hc_pos.ne']
        ring
      have hnum_le : (ρ⁻¹).toReal * (θ + a) ≤
          (ρ⁻¹).toReal * (θ + 2 * (ρ⁻¹).toReal * θ) := by
        have hnn : 0 ≤ (ρ⁻¹).toReal := ENNReal.toReal_nonneg
        have ha_bd : a ≤ 2 * (ρ⁻¹).toReal * θ := by
          dsimp [a]
          calc
            (ρ⁻¹).toReal * r_max ≤ (ρ⁻¹).toReal * (2 * θ) :=
              mul_le_mul_of_nonneg_left hr_max_le_2θ hnn
            _ = 2 * (ρ⁻¹).toReal * θ := by ring
        gcongr
      have hquo_le : ((ρ⁻¹).toReal * (θ + a)) / (1 - a) ≤
          2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) * θ := by
        rw [div_le_iff₀ hc_pos]
        calc
          (ρ⁻¹).toReal * (θ + a) ≤ (ρ⁻¹).toReal * (θ + 2 * (ρ⁻¹).toReal * θ) := hnum_le
          _ = (2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) * θ) * (1 / 2) := by ring
          _ ≤ (2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) * θ) * (1 - a) := by gcongr
      have hK_bd : 2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) * θ ≤ ε := by
        calc
          2 * (ρ⁻¹).toReal * (1 + 2 * (ρ⁻¹).toReal) * θ ≤ K * θ :=
            mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hθ_pos.le
          _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_left hθ_le_ε hK_pos.le
          _ = ε := mul_div_cancel₀ ε hK_pos.ne'
      linarith
    have hdiv_θ : 2 * ⟪v, x' - x⟫_ℝ ≤ ((L - 1) / θ) * ‖x' - x‖ ^ 2 := by
      have h1 : θ * (2 * ⟪v, x' - x⟫_ℝ) ≤ θ * (((L - 1) / θ) * ‖x' - x‖ ^ 2) := by
        calc
          θ * (2 * ⟪v, x' - x⟫_ℝ) = 2 * θ * ⟪v, x' - x⟫_ℝ := by ring
          _ ≤ (L - 1) * ‖x' - x‖ ^ 2 := hmul_θ
          _ = θ * (((L - 1) / θ) * ‖x' - x‖ ^ 2) := by field_simp [hθ_pos.ne']
      exact le_of_mul_le_mul_left h1 hθ_pos
    exact hdiv_θ.trans (mul_le_mul_of_nonneg_right hL_sub (sq_nonneg _))

/-- **Ray persistence under hypomonotonicity**: if `S` is nonempty and closed, `0 < ρ`,
`N^P(S; ·) ∩ closedBall 0 1` is `(ρ⁻¹).toReal`-hypomonotone, `x ∈ S`, `v ∈ proximalNormalCone S x`
with `‖v‖ = 1`, and `0 ≤ t` satisfies `ENNReal.ofReal t < ρ`, then
`Metric.nearestPointProj S (x + t • v) = x`. -/
theorem nearestPointProj_add_smul_eq_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {x v : H} (hx : x ∈ S) (hv : v ∈ proximalNormalCone S x) (hv_norm : ‖v‖ = 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : ENNReal.ofReal t < ρ) :
    Metric.nearestPointProj S (x + t • v) = x := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa using Metric.nearestPointProj_of_mem hx
  · let γ : ℝ → H := fun s ↦ x + s • v
    let A : Set ℝ := {s ∈ Icc 0 t | Metric.nearestPointProj S (γ s) = x}
    have h0_mem : (0 : ℝ) ∈ A := by
      refine ⟨⟨le_rfl, ht0⟩, ?_⟩
      simpa [γ] using Metric.nearestPointProj_of_mem hx
    have hA_ne : A.Nonempty := ⟨0, h0_mem⟩
    have hA_bdd : BddAbove A := ⟨t, fun _ hs ↦ hs.1.2⟩
    have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
    have hγ_inf : ∀ s ∈ Icc 0 t, Metric.infDist (γ s) S ≤ t := fun s hs ↦ by
      have h1 : Metric.infDist (γ s) S ≤ dist (γ s) x := Metric.infDist_le_dist_of_mem hx
      rw [dist_eq_norm, show γ s - x = s • v by simp [γ], norm_smul, Real.norm_of_nonneg hs.1,
        hv_norm, mul_one] at h1
      exact h1.trans hs.2
    have hproj_cont : ContinuousOn (fun s ↦ Metric.nearestPointProj S (γ s)) (Icc 0 t) :=
      (lipschitzOnWith_nearestPointProj_of_hypomonotone hS_ne hS_cl hρ hhypo ht).continuousOn.comp
        hγ_cont.continuousOn fun s hs ↦ hγ_inf s hs
    have hA_closed : IsClosed A := by
      have hpre : Icc 0 t ∩ (fun s ↦ Metric.nearestPointProj S (γ s)) ⁻¹' {x} = A := by
        ext s
        simp [A]
      rw [← hpre]
      exact hproj_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let s₀ : ℝ := sSup A
    have hs₀_mem : s₀ ∈ A := hA_closed.csSup_mem hA_ne hA_bdd
    have hs₀_le : s₀ ≤ t := hs₀_mem.1.2
    suffices h_eq : s₀ = t by
      simpa [γ, h_eq] using hs₀_mem.2
    by_contra hne
    have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_le hne
    have hc_pos : 0 < 1 - (ρ⁻¹).toReal * t := one_sub_inv_toReal_mul_pos' hρ ht
    let ε : ℝ := (1 - (ρ⁻¹).toReal * t) / (2 * t)
    have hε_pos : 0 < ε := div_pos hc_pos (by positivity)
    have ht_mul_lt : t * ((ρ⁻¹).toReal + ε) < 1 := by
      have heq : t * ((ρ⁻¹).toReal + ε) = (1 + (ρ⁻¹).toReal * t) / 2 := by
        dsimp [ε]
        field_simp [ht_pos.ne']
        ring
      rw [heq]
      linarith
    obtain ⟨δ, hδ_pos, hloc⟩ :=
      local_prox_regular_of_hypomonotone hS_ne hS_cl hρ hhypo hx hv hv_norm hε_pos
    have hcont_at : ContinuousWithinAt (fun s ↦ Metric.nearestPointProj S (γ s)) (Icc 0 t) s₀ :=
      hproj_cont s₀ hs₀_mem.1
    rw [Metric.continuousWithinAt_iff] at hcont_at
    obtain ⟨η, hη_pos, hball⟩ := hcont_at δ hδ_pos
    let s : ℝ := min t (s₀ + η / 2)
    have hs_gt : s₀ < s := lt_min hs₀_lt (by linarith)
    have hs_mem_Icc : s ∈ Icc 0 t := ⟨hs₀_mem.1.1.trans hs_gt.le, min_le_left _ _⟩
    have hs_dist : dist s s₀ < η := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_right t (s₀ + η / 2)]
    set p_s : H := Metric.nearestPointProj S (γ s)
    have hp_s_lt : ‖p_s - x‖ < δ := by
      have h1 := hball hs_mem_Icc hs_dist
      simpa [p_s, hs₀_mem.2, dist_eq_norm] using h1
    have hγs_unp : γ s ∈ Metric.unpSet S :=
      mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo
        ((ENNReal.ofReal_le_ofReal (hγ_inf s hs_mem_Icc)).trans_lt ht)
    have hp_s_proj : p_s ∈ Metric.metricProjSet S (γ s) :=
      Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hγs_unp
    have hp_s_mem : p_s ∈ S := Metric.metricProjSet_subset S (γ s) hp_s_proj
    have hnorm_sq : ‖p_s - x‖ ^ 2 ≤ 2 * s * ⟪v, p_s - x⟫_ℝ := by
      have hmin := (Metric.mem_metricProjSet_iff_norm.mp hp_s_proj).2 x hx
      have hsq_le : ‖γ s - p_s‖ ^ 2 ≤ ‖γ s - x‖ ^ 2 := by gcongr
      have h1 : γ s - p_s = s • v - (p_s - x) := by dsimp [γ]; abel
      have h2 : γ s - x = s • v := by dsimp [γ]; abel
      rw [h1, h2, norm_sub_sq_real, real_inner_smul_left] at hsq_le
      linarith
    have hloc_ps := hloc p_s hp_s_mem hp_s_lt
    have hchain : ‖p_s - x‖ ^ 2 ≤ (t * ((ρ⁻¹).toReal + ε)) * ‖p_s - x‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hloc_ps hs_mem_Icc.1
      have hle_t : s * (((ρ⁻¹).toReal + ε) * ‖p_s - x‖ ^ 2) ≤
          t * (((ρ⁻¹).toReal + ε) * ‖p_s - x‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_right hs_mem_Icc.2 ?_
        positivity
      linarith
    have hp_s_eq_x : p_s = x := by
      have hzero : ‖p_s - x‖ ^ 2 ≤ 0 := by nlinarith
      have hn_nn : 0 ≤ ‖p_s - x‖ := norm_nonneg (p_s - x)
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))
    have hs_mem_A : s ∈ A := ⟨hs_mem_Icc, hp_s_eq_x⟩
    exact hs_gt.not_ge (le_csSup hA_bdd hs_mem_A)

/-- Converse direction of **Colombo–Thibault Theorem 16**: if `S ⊆ H` is closed, `0 < ρ : ℝ≥0∞`,
and `x ↦ proximalNormalCone S x ∩ Metric.closedBall 0 1` is `(ρ⁻¹).toReal`-hypomonotone, then
`S` is uniformly `ρ`-prox-regular. -/
theorem isUniformlyProxRegular_of_hypomonotone {S : Set H} (hS_cl : IsClosed S) {ρ : ℝ≥0∞}
    (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ) :
    IsUniformlyProxRegular S ρ := by
  refine ⟨hS_cl, hρ, fun x hx ζ hζ x' hx' ↦ ?_⟩
  by_cases hζ0 : ζ = 0
  · subst hζ0
    simp
  · have hζ_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
    let v : H := ‖ζ‖⁻¹ • ζ
    have hv_cone : v ∈ proximalNormalCone S x :=
      smul_mem_proximalNormalCone (inv_nonneg.mpr hζ_pos.le) hζ
    have hv_norm : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hζ_pos.le), inv_mul_cancel₀ hζ_pos.ne']
    have hv_bound : ∀ t : ℝ, 0 < t → ENNReal.ofReal t < ρ →
        ⟪v, x' - x⟫_ℝ ≤ (1 / (2 * t)) * ‖x' - x‖ ^ 2 := by
      intro t ht_pos ht_lt
      have hproj_eq : Metric.nearestPointProj S (x + t • v) = x :=
        nearestPointProj_add_smul_eq_of_hypomonotone ⟨x, hx⟩ hS_cl hρ hhypo hx hv_cone hv_norm
          ht_pos.le ht_lt
      have hinf_lt : ENNReal.ofReal (Metric.infDist (x + t • v) S) < ρ := by
        have hle : Metric.infDist (x + t • v) S ≤ t := by
          have h1 := Metric.infDist_le_dist_of_mem (x := x + t • v) hx
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le,
            hv_norm, mul_one] at h1
          exact h1
        exact (ENNReal.ofReal_le_ofReal hle).trans_lt ht_lt
      have hunp : x + t • v ∈ Metric.unpSet S :=
        mem_unpSet_of_infDist_lt_of_hypomonotone ⟨x, hx⟩ hS_cl hρ hhypo hinf_lt
      have hx_proj : x ∈ Metric.metricProjSet S (x + t • v) := by
        conv_rhs => rw [← hproj_eq]
        exact Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
      have hinner := (Metric.mem_metricProjSet_iff_inner_le_norm_sq.mp hx_proj).2 x' hx'
      rw [add_sub_cancel_left, real_inner_smul_left] at hinner
      have hmul := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr (by positivity : 0 ≤ 2 * t))
      calc
        ⟪v, x' - x⟫_ℝ = (2 * t)⁻¹ * (2 * (t * ⟪v, x' - x⟫_ℝ)) := by
          field_simp [ht_pos.ne']
        _ ≤ (2 * t)⁻¹ * ‖x' - x‖ ^ 2 := hmul
        _ = (1 / (2 * t)) * ‖x' - x‖ ^ 2 := by rw [one_div]
    have hv_final : ⟪v, x' - x⟫_ℝ ≤ ((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2 := by
      by_cases htop : ρ = ⊤
      · subst htop
        have hlim : Tendsto (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) * ‖x' - x‖ ^ 2)
            atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * (‖x' - x‖ ^ 2 / 2))
              atTop (𝓝 (0 * (‖x' - x‖ ^ 2 / 2))) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.mul_const _
          rw [zero_mul] at h1
          refine h1.congr fun n ↦ ?_
          field_simp
        simpa using ge_of_tendsto hlim (Eventually.of_forall fun n : ℕ ↦
          hv_bound ((n : ℝ) + 1) (by positivity) ENNReal.ofReal_lt_top)
      · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
        let tseq : ℕ → ℝ := fun n ↦ ρ.toReal * (1 - 1 / ((n : ℝ) + 2))
        have ht_pos : ∀ n : ℕ, 0 < tseq n := fun n ↦ by
          dsimp [tseq]
          have hlt1 : 1 / ((n : ℝ) + 2) < 1 := by
            rw [div_lt_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) n]
          exact mul_pos hρ_pos (sub_pos.mpr hlt1)
        have ht_lt : ∀ n : ℕ, ENNReal.ofReal (tseq n) < ρ := fun n ↦ by
          conv_rhs => rw [← ENNReal.ofReal_toReal htop]
          rw [ENNReal.ofReal_lt_ofReal_iff hρ_pos]
          dsimp [tseq]
          have hdiv_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
          nlinarith
        have ht_lim : Tendsto tseq atTop (𝓝 ρ.toReal) := by
          have hseq_eq : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) =
              (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            ext n
            push_cast
            ring
          have ht2 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            rw [hseq_eq]
            exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
              (tendsto_add_atTop_nat 1)
          simpa [tseq] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht2).const_mul ρ.toReal
        have hrhs_lim : Tendsto (fun n : ℕ ↦ (1 / (2 * tseq n)) * ‖x' - x‖ ^ 2)
            atTop (𝓝 (((ρ⁻¹).toReal / 2) * ‖x' - x‖ ^ 2)) := by
          rw [ENNReal.toReal_inv, show (ρ.toReal)⁻¹ / 2 = 1 / (2 * ρ.toReal) by ring]
          exact ((tendsto_const_nhds.div (ht_lim.const_mul 2) (by positivity))).mul_const _
        exact ge_of_tendsto hrhs_lim
          (Eventually.of_forall fun n ↦ hv_bound (tseq n) (ht_pos n) (ht_lt n))
    have hmul := mul_le_mul_of_nonneg_left hv_final hζ_pos.le
    have hlhs : ‖ζ‖ * ⟪v, x' - x⟫_ℝ = ⟪ζ, x' - x⟫_ℝ := by
      dsimp [v]
      rw [real_inner_smul_left, mul_inv_cancel_left₀ hζ_pos.ne']
    rw [hlhs] at hmul
    exact hmul.trans_eq (by ring)

/-- **Colombo–Thibault Theorem 16**: for a closed subset `S` of a complete real inner product space
`H` and `0 < ρ : ℝ≥0∞`, `S` is uniformly `ρ`-prox-regular if and only if the truncated proximal
normal mapping `x ↦ proximalNormalCone S x ∩ Metric.closedBall 0 1` is
`(ρ⁻¹).toReal`-hypomonotone. -/
theorem isUniformlyProxRegular_iff_hypomonotone {S : Set H} (hS_cl : IsClosed S) {ρ : ℝ≥0∞}
    (hρ : 0 < ρ) :
    IsUniformlyProxRegular S ρ ↔
      ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
        ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
          -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ :=
  ⟨fun hS ↦ hS.hypomonotone, isUniformlyProxRegular_of_hypomonotone hS_cl hρ⟩

end ColomboThibault

section Witnesses

private lemma proximalNormalCone_compl_ball_eq {r : ℝ} (hr : 0 < r)
    {x ζ : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ)
    (hζ : ζ ∈ proximalNormalCone (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ x) :
    ∃ c : ℝ, 0 ≤ c ∧ (c ≠ 0 → ‖x‖ = r) ∧ ζ = (-c) • x := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ
  have hx_norm : r ≤ ‖x‖ := by
    simpa [S, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx
  obtain ⟨_, σ, hσ, hle⟩ := mem_proximalNormalCone_iff.mp hζ
  rcases eq_or_lt_of_le hx_norm with hr_eq | hr_lt
  · have hxr : ‖x‖ ^ 2 = r ^ 2 := by rw [hr_eq]
    let a : ℝ := ⟪ζ, x⟫_ℝ / r ^ 2
    let w : EuclideanSpace ℝ (Fin 2) := ζ - a • x
    have hwx : ⟪w, x⟫_ℝ = 0 := by
      dsimp [w, a]
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hxr,
        div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne'), sub_self]
    have hζw : ⟪ζ, w⟫_ℝ = ‖w‖ ^ 2 := by
      have hxw : ⟪x, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hwx
      have h1 : ζ = w + a • x := by dsimp [w]; abel
      rw [h1, inner_add_left, real_inner_smul_left, hxw, mul_zero, add_zero,
        real_inner_self_eq_norm_sq]
    have hw0 : w = 0 := by
      let t : ℝ := 1 / (2 * σ + 2)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      have hyt_mem : x + t • w ∈ S := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        have hsq : ‖x + t • w‖ ^ 2 = r ^ 2 + t ^ 2 * ‖w‖ ^ 2 := by
          rw [norm_add_sq_real, real_inner_smul_right, show ⟪x, w⟫_ℝ = 0 by
            rw [real_inner_comm]; exact hwx, mul_zero, mul_zero, add_zero, hxr,
            norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
        have hge : r ^ 2 ≤ ‖x + t • w‖ ^ 2 := by linarith [sq_nonneg (t * ‖w‖)]
        nlinarith [norm_nonneg (x + t • w)]
      have hineq := hle (x + t • w) hyt_mem
      rw [add_sub_cancel_left, real_inner_smul_right, hζw, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hineq
      have hdiv : ‖w‖ ^ 2 ≤ (σ * t) * ‖w‖ ^ 2 := by
        have h1 : t * ‖w‖ ^ 2 ≤ t * ((σ * t) * ‖w‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left h1 ht_pos
      have hst : σ * t ≤ 1 / 2 := by
        dsimp [t]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
        linarith
      have hzero : ‖w‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖w‖]
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg w, sq_nonneg ‖w‖])
    have hζ_eq : ζ = a • x := by
      have h1 : ζ - a • x = 0 := by simpa [w] using hw0
      exact sub_eq_zero.mp h1
    have ha_nonpos : a ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let t : ℝ := ε / (σ + 1)
      have ht_pos : 0 < t := div_pos hε (by positivity)
      have hyt_mem : (1 + t) • x ∈ S := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, norm_smul,
          Real.norm_of_nonneg (by positivity), ← hr_eq]
        nlinarith
      have hineq := hle ((1 + t) • x) hyt_mem
      have hsub : (1 + t) • x - x = t • x := by
        rw [add_smul, one_smul]
        abel
      rw [hsub, hζ_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        hxr, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, hxr] at hineq
      have h1 : (t * r ^ 2) * a ≤ (t * r ^ 2) * (σ * t) := by linarith
      have ha_le : a ≤ σ * t := le_of_mul_le_mul_left h1 (by positivity)
      have hst : σ * t ≤ ε := by
        dsimp [t]
        calc
          σ * (ε / (σ + 1)) ≤ (σ + 1) * (ε / (σ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by positivity)).le
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact ha_le.trans hst
    refine ⟨-a, neg_nonneg.mpr ha_nonpos, fun _ ↦ hr_eq.symm, ?_⟩
    rw [neg_neg, hζ_eq]
  · refine ⟨0, le_rfl, fun h0 ↦ absurd rfl h0, ?_⟩
    rw [neg_zero, zero_smul]
    let δ : ℝ := ‖x‖ - r
    have hδ_pos : 0 < δ := sub_pos.mpr hr_lt
    have hzero : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 → ⟪ζ, u⟫_ℝ ≤ 0 := by
      intro u hu
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      let t : ℝ := min (δ / 2) (ε / (σ + 1))
      have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (div_pos hε (by positivity))
      have hyt_mem : x + t • u ∈ S := by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
        have htri : ‖x‖ ≤ ‖x + t • u‖ + ‖t • u‖ := by
          simpa using norm_sub_le (x + t • u) (t • u)
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hu, mul_one] at htri
        have ht_le : t ≤ δ / 2 := min_le_left _ _
        linarith
      have hineq := hle (x + t • u) hyt_mem
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu,
        mul_one] at hineq
      have hdiv : ⟪ζ, u⟫_ℝ ≤ σ * t :=
        le_of_mul_le_mul_left (by linarith : t * ⟪ζ, u⟫_ℝ ≤ t * (σ * t)) ht_pos
      have ht_ε : t ≤ ε / (σ + 1) := min_le_right _ _
      have hst : σ * t ≤ ε := by
        calc
          σ * t ≤ (σ + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht_pos.le
          _ ≤ (σ + 1) * (ε / (σ + 1)) := mul_le_mul_of_nonneg_left ht_ε (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      exact hdiv.trans hst
    have hζ_sq : ‖ζ‖ ^ 2 ≤ 0 := by
      by_cases hζ0 : ζ = 0
      · simp [hζ0]
      · have hpos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
        have hu := hzero (‖ζ‖⁻¹ • ζ) (by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hu
        have hmul := mul_le_mul_of_nonneg_left hu hpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_zero] at hmul
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg ζ, sq_nonneg ‖ζ‖])

/-- Positive Euclidean witness: for every `r > 0`, the complement
`(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ` of the open ball of radius `r` is uniformly
`ENNReal.ofReal r`-prox-regular. -/
theorem isUniformlyProxRegular_compl_ball_eucl2 {r : ℝ} (hr : 0 < r) :
    IsUniformlyProxRegular (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ (ENNReal.ofReal r) := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ
  refine ⟨Metric.isOpen_ball.isClosed_compl, ENNReal.ofReal_pos.mpr hr, fun x hx ζ hζ x' hx' ↦ ?_⟩
  obtain ⟨c, hc, hcx, rfl⟩ := proximalNormalCone_compl_ball_eq hr hx hζ
  by_cases hc0 : c = 0
  · subst hc0
    simp
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hx_norm : ‖x‖ = r := hcx hc0
    have hx'_norm : r ≤ ‖x'‖ := by
      simpa [S, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx'
    have hnorm_ζ : ‖(-c) • x‖ = c * r := by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc_pos, hx_norm]
    have htoReal : ((ENNReal.ofReal r)⁻¹).toReal = r⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hr.le]
    have hinner_eq : ⟪(-c) • x, x' - x⟫_ℝ = c * (r ^ 2 - ⟪x, x'⟫_ℝ) := by
      rw [real_inner_smul_left, inner_sub_right, real_inner_self_eq_norm_sq, hx_norm]
      ring
    have hsq_ge : 2 * (r ^ 2 - ⟪x, x'⟫_ℝ) ≤ ‖x' - x‖ ^ 2 := by
      have hdiff_sq : ‖x' - x‖ ^ 2 = ‖x'‖ ^ 2 - 2 * ⟪x, x'⟫_ℝ + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      have hr_le_x' : r ^ 2 ≤ ‖x'‖ ^ 2 := by gcongr
      rw [hx_norm] at hdiff_sq
      linarith
    rw [hinner_eq, hnorm_ζ, htoReal]
    have hmul := mul_le_mul_of_nonneg_left hsq_ge (by positivity : 0 ≤ c / 2)
    calc
      c * (r ^ 2 - ⟪x, x'⟫_ℝ) = (c / 2) * (2 * (r ^ 2 - ⟪x, x'⟫_ℝ)) := by ring
      _ ≤ (c / 2) * ‖x' - x‖ ^ 2 := hmul
      _ = (r⁻¹ * (c * r) / 2) * ‖x' - x‖ ^ 2 := by field_simp [hr.ne']

/-- Negative sharpness witness: for `r > 0`, the complement
`(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ` is NOT uniformly
`ENNReal.ofReal (2 * r)`-prox-regular. -/
theorem not_isUniformlyProxRegular_compl_ball_two_mul_eucl2 {r : ℝ} (hr : 0 < r) :
    ¬ IsUniformlyProxRegular (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ
        (ENNReal.ofReal (2 * r)) := by
  intro hS
  let S : Set (EuclideanSpace ℝ (Fin 2)) := (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)ᶜ
  let x : EuclideanSpace ℝ (Fin 2) := !₂[r, 0]
  let x' : EuclideanSpace ℝ (Fin 2) := !₂[-r, 0]
  let ζ : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
  have hx_norm : ‖x‖ = r := by
    have hsq : ‖x‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x]
    nlinarith [norm_nonneg x]
  have hx'_norm : ‖x'‖ = r := by
    have hsq : ‖x'‖ ^ 2 = r ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x']
    nlinarith [norm_nonneg x']
  have hx_mem : x ∈ S := by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hx_norm]
    exact lt_irrefl r
  have hx'_mem : x' ∈ S := by
    rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, hx'_norm]
    exact lt_irrefl r
  have hζ_norm : ‖ζ‖ = 1 := by
    have hsq : ‖ζ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [ζ]
    nlinarith [norm_nonneg ζ]
  have hζ_mem : ζ ∈ proximalNormalCone S x := by
    refine ⟨hx_mem, 1 / (2 * r), by positivity, fun y hy ↦ ?_⟩
    have hy_norm : r ≤ ‖y‖ := by
      simpa [S, Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    have hy_sq : r ^ 2 ≤ (y 0) ^ 2 + (y 1) ^ 2 := by
      have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [← hsq]
      gcongr
    have hinner : ⟪ζ, y - x⟫_ℝ = r - y 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [ζ, x]
    have hdiff_sq : ‖y - x‖ ^ 2 = (y 0 - r) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x]
    rw [hinner, hdiff_sq]
    rw [one_div, le_inv_mul_iff₀ (by positivity : 0 < 2 * r)]
    linarith
  have hineq := hS.inner_le hx_mem hζ_mem hx'_mem
  have hinner_val : ⟪ζ, x' - x⟫_ℝ = 2 * r := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [ζ, x, x']
    ring
  have hdiff_val : ‖x' - x‖ ^ 2 = 4 * r ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x, x']
    ring
  have htoReal : ((ENNReal.ofReal (2 * r))⁻¹).toReal = (2 * r)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity)]
  rw [hinner_val, hζ_norm, hdiff_val, htoReal] at hineq
  have hrhs : ((2 * r)⁻¹ * 1 / 2) * (4 * r ^ 2) = r := by
    field_simp [hr.ne']
    ring
  linarith

/-- Non-prox-regular planar witness: `Metric.planarCornerSet` is NOT uniformly `ρ`-prox-regular
for any `ρ : ℝ≥0∞`. -/
theorem not_isUniformlyProxRegular_planarCornerSet (ρ : ℝ≥0∞) :
    ¬ IsUniformlyProxRegular Metric.planarCornerSet ρ := by
  intro hS
  let t : ℝ := 1 / ((ρ⁻¹).toReal + 2)
  have ht_pos : 0 < t := by
    dsimp [t]
    positivity
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[t, 0]
  let x₂ : EuclideanSpace ℝ (Fin 2) := !₂[0, t]
  let v₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hx₁ : x₁ ∈ Metric.planarCornerSet := by
    rw [Metric.mem_planarCornerSet_iff]
    exact Or.inl ⟨ht_pos.le, by simp [x₁]⟩
  have hx₂ : x₂ ∈ Metric.planarCornerSet := by
    rw [Metric.mem_planarCornerSet_iff]
    exact Or.inr ⟨by simp [x₂], ht_pos.le⟩
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [v₁]
    nlinarith [norm_nonneg v₁]
  have hv₁_mem : v₁ ∈ proximalNormalCone Metric.planarCornerSet x₁ := by
    refine ⟨hx₁, 1 / (2 * t), by positivity, fun y hy ↦ ?_⟩
    have hinner : ⟪v₁, y - x₁⟫_ℝ = y 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [v₁, x₁]
    have hdiff_sq : ‖y - x₁‖ ^ 2 = (y 0 - t) ^ 2 + (y 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₁]
    rw [hinner, hdiff_sq]
    rw [Metric.mem_planarCornerSet_iff] at hy
    rcases hy with ⟨_, hy1⟩ | ⟨hy0, _⟩
    · rw [hy1]
      positivity
    · rw [hy0, zero_sub, neg_sq, one_div, le_inv_mul_iff₀ (by positivity : 0 < 2 * t)]
      nlinarith [sq_nonneg (t - y 1)]
  have hineq := hS.inner_le hx₁ hv₁_mem hx₂
  have hinner_val : ⟪v₁, x₂ - x₁⟫_ℝ = t := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v₁, x₁, x₂]
  have hdiff_val : ‖x₂ - x₁‖ ^ 2 = 2 * t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [x₁, x₂]
    ring
  rw [hinner_val, hv₁_norm, hdiff_val] at hineq
  have hmul_lt : (ρ⁻¹).toReal * t < 1 := by
    dsimp [t]
    rw [mul_one_div, div_lt_one (by linarith [ENNReal.toReal_nonneg (a := ρ⁻¹)])]
    linarith
  nlinarith

end Witnesses

end PaperLib.Optimization
