module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyIntegral
import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyProof

/-!
# Maximal Truncated Cauchy Integrals and Two-Curve Majorants on Ahlfors–David Regular Sets

This module develops the maximal $\varepsilon$-truncated Cauchy singular integral
$T_\Gamma^* f(\zeta) = \sup_{\varepsilon > 0} \|T_{\Gamma, \varepsilon} f(\zeta)\|_\mathrm{e}$
on planar sets $\Gamma \subseteq \mathbb{C}$, establishes uniform $L^p(\sigma_\Gamma)$ majorants
dominating all $\varepsilon$-truncations simultaneously on connected $(1, D)$-Ahlfors–David regular
planar sets, proves Ahlfors–David $1$-regularity of unions of intersecting compact connected
Ahlfors–David $1$-regular sets, and deduces the unconditional two-curve $L^p$, $L^2$, and $L^1$
majorant theorem for truncated Cauchy integrals of $L^\infty(\sigma_{\Gamma_1})$ densities
evaluated along a second compact connected Ahlfors–David $1$-regular curve $\Gamma_2$.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Complex.maximalTruncatedCauchyIntegral`, `Complex.maximalTruncatedCauchyIntegral_def`,
  `Complex.maximalTruncatedCauchyIntegral_zero`, `Complex.maximalTruncatedCauchyIntegral_empty`,
  `Complex.enorm_truncatedCauchyIntegral_le_maximalTruncatedCauchyIntegral`,
  `Complex.truncatedCauchyIntegral_congr_ae`,
  `Complex.maximalTruncatedCauchyIntegral_congr_ae`: the maximal $\varepsilon$-truncated Cauchy
  singular integral $T_\Gamma^* f$ and its $\sigma_\Gamma$-almost-everywhere invariance across all
  scales and evaluation points simultaneously.
- `Complex.exists_maximalTruncatedCauchyIntegral_Lp_majorant`: uniform Borel measurable
  $L^p(\sigma_\Gamma)$ majorant $M_h$ of $T_\Gamma^* h$ on connected $(1, D)$-Ahlfors–David regular
  planar sets for bounded compactly supported integrable densities.
- `Complex.hausdorffMeasure_le_mul_diam_of_isCompact_isAhlforsDavidOneRegularSet`,
  `Complex.isAhlforsDavidOneRegularSet_union_of_inter_nonempty`,
  `Complex.isConnected_and_isAhlforsDavidOneRegularSet_union_of_inter_nonempty`,
  `Complex.not_isAhlforsDavidOneRegularSet_disjoint_segments_union`: sharp total-length bound
  $\mathcal{H}^1(\Gamma) \le D \, \mathrm{diam}(\Gamma)$, $(1, \max(2, 2(D_1 + D_2)))$-regularity
  of intersecting compact connected regular curves, and sharpness when $\Gamma_1 \cap \Gamma_2 =
  \varnothing$.
- `Complex.exists_memLp_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet`,
  `Complex.exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet`,
  `Complex.exists_ae_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet`: two-curve
  $L^p \cap L^1$ and $L^2 \cap L^1$ uniform majorants under standard Lean axioms for
  $\{T_{\Gamma_1, \varepsilon} f_1\}_{\varepsilon > 0}$ along $\Gamma_2$.
- `Complex.isAhlforsDavidOneRegularSet_mul_I_Icc`,
  `Complex.isAhlforsDavidOneRegularSet_perp_segments_union`,
  `Complex.exists_integrable_majorant_perp_segments`,
  `Complex.disjoint_and_not_isConnected_parallel_segments`: concrete geometric witnesses on
  perpendicular intersecting segments $[0, 1] \cup i[0, 1]$ and parallel disjoint segments
  $[0, 1]$ and $i + [0, 1]$.

## References

* Maria F. Gamal', *On existence of hyperinvariant subspaces for quasinilpotent operators with a
  nonsymmetry in the growth of the resolvent*, arXiv:2404.04348 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Maximal truncated Cauchy singular integral and almost-everywhere invariance -/

/-- Maximal $\varepsilon$-truncated Cauchy singular integral
$T_\Gamma^* f(\zeta) = \sup_{\varepsilon > 0} \|T_{\Gamma, \varepsilon} f(\zeta)\|_\mathrm{e}$
of a density $f : \mathbb{C} \to \mathbb{C}$ along $\Gamma \subseteq \mathbb{C}$. -/
noncomputable def maximalTruncatedCauchyIntegral (Γ : Set ℂ) (f : ℂ → ℂ) (ζ : ℂ) : ℝ≥0∞ :=
  ⨆ (ε : ℝ) (_ : 0 < ε), ‖truncatedCauchyIntegral Γ ε f ζ‖ₑ

/-- Explicit formula for `Complex.maximalTruncatedCauchyIntegral`. -/
theorem maximalTruncatedCauchyIntegral_def (Γ : Set ℂ) (f : ℂ → ℂ) (ζ : ℂ) :
    maximalTruncatedCauchyIntegral Γ f ζ =
      ⨆ (ε : ℝ) (_ : 0 < ε), ‖truncatedCauchyIntegral Γ ε f ζ‖ₑ :=
  rfl

/-- The maximal truncated Cauchy singular integral of the zero density vanishes identically. -/
@[simp]
theorem maximalTruncatedCauchyIntegral_zero (Γ : Set ℂ) (ζ : ℂ) :
    maximalTruncatedCauchyIntegral Γ 0 ζ = 0 := by
  simp [maximalTruncatedCauchyIntegral_def]

/-- On the empty planar set $\varnothing$, the maximal truncated Cauchy singular integral vanishes
identically. -/
@[simp]
theorem maximalTruncatedCauchyIntegral_empty (f : ℂ → ℂ) (ζ : ℂ) :
    maximalTruncatedCauchyIntegral ∅ f ζ = 0 := by
  simp [maximalTruncatedCauchyIntegral_def, truncatedCauchyIntegral_apply]

/-- Every positive-scale truncation $\|T_{\Gamma, \varepsilon} f(\zeta)\|_\mathrm{e}$ ($\varepsilon
> 0$) is bounded pointwise by `Complex.maximalTruncatedCauchyIntegral`. -/
theorem enorm_truncatedCauchyIntegral_le_maximalTruncatedCauchyIntegral (Γ : Set ℂ) {ε : ℝ}
    (hε : 0 < ε) (f : ℂ → ℂ) (ζ : ℂ) :
    ‖truncatedCauchyIntegral Γ ε f ζ‖ₑ ≤ maximalTruncatedCauchyIntegral Γ f ζ :=
  le_iSup₂ (f := fun ε (_ : 0 < ε) ↦ ‖truncatedCauchyIntegral Γ ε f ζ‖ₑ) ε hε

/-- If $f_1 = f_2$ $\sigma_\Gamma$-almost everywhere, then $T_{\Gamma, \varepsilon} f_1(\zeta) =
T_{\Gamma, \varepsilon} f_2(\zeta)$ identically for **every** scale $\varepsilon \in \mathbb{R}$
and **every** point $\zeta \in \mathbb{C}$. -/
theorem truncatedCauchyIntegral_congr_ae {Γ : Set ℂ} {f₁ f₂ : ℂ → ℂ}
    (h : f₁ =ᵐ[curveArcLengthMeasure Γ] f₂) (ε : ℝ) (ζ : ℂ) :
    truncatedCauchyIntegral Γ ε f₁ ζ = truncatedCauchyIntegral Γ ε f₂ ζ := by
  rw [truncatedCauchyIntegral_apply, truncatedCauchyIntegral_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae h] with η hη
  rw [hη]

/-- If $f_1 = f_2$ $\sigma_\Gamma$-almost everywhere, then $T_\Gamma^* f_1(\zeta) =
T_\Gamma^* f_2(\zeta)$ identically for every $\zeta \in \mathbb{C}$. -/
theorem maximalTruncatedCauchyIntegral_congr_ae {Γ : Set ℂ} {f₁ f₂ : ℂ → ℂ}
    (h : f₁ =ᵐ[curveArcLengthMeasure Γ] f₂) (ζ : ℂ) :
    maximalTruncatedCauchyIntegral Γ f₁ ζ = maximalTruncatedCauchyIntegral Γ f₂ ζ := by
  simp_rw [maximalTruncatedCauchyIntegral_def, truncatedCauchyIntegral_congr_ae h]

/-! ### 2. Uniform $L^p$ majorant of all $\varepsilon$-truncations on regular curves -/

private lemma smoothCauchyMaxOp_anti (Γ : Set ℂ) (f : ℂ → ℂ) (ζ : ℂ) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) :
    smoothCauchyMaxOp Γ ε₂ f ζ ≤ smoothCauchyMaxOp Γ ε₁ f ζ := by
  rw [smoothCauchyMaxOp_def]
  exact iSup₂_le fun ε hε₂ ↦ enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ (hε.trans hε₂) f ζ

private lemma monotone_smoothCauchyMaxOp_inv_succ (Γ : Set ℂ) (f : ℂ → ℂ) (ζ : ℂ) :
    Monotone (fun k : ℕ ↦ smoothCauchyMaxOp Γ (1 / ((k : ℝ) + 1)) f ζ) := by
  intro j k hjk
  refine smoothCauchyMaxOp_anti Γ f ζ ?_
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private lemma iSup_rpow_of_monotone {u : ℕ → ℝ≥0∞} (hu : Monotone u) {p : ℝ} (hp : 0 < p) :
    (⨆ k : ℕ, u k) ^ p = ⨆ k : ℕ, u k ^ p := by
  apply le_antisymm
  · have hlim1 : Tendsto (fun k : ℕ ↦ u k ^ p) atTop (𝓝 ((⨆ k : ℕ, u k) ^ p)) :=
      (ENNReal.continuous_rpow_const.tendsto _).comp (tendsto_atTop_iSup hu)
    have hu_pow : Monotone (fun k : ℕ ↦ u k ^ p) :=
      fun j k hjk ↦ ENNReal.rpow_le_rpow (hu hjk) hp.le
    exact le_of_eq (tendsto_nhds_unique hlim1 (tendsto_atTop_iSup hu_pow))
  · exact iSup_le fun k ↦ ENNReal.rpow_le_rpow (le_iSup u k) hp.le

/-- Uniform $L^p(\sigma_\Gamma)$ majorant of all $\varepsilon$-truncations on connected
Ahlfors–David $1$-regular planar sets: for every $D \ge 1$ and $p > 1$, there exists a constant
$B_{\max} \in \mathbb{R}_{\ge 0}$ depending only on $(D, p)$ such that for every connected
$(1, D)$-Ahlfors–David regular planar set $\Gamma \subseteq \mathbb{C}$ and every bounded compactly
supported density $h \in L^1(\sigma_\Gamma)$, there exists a Borel measurable majorant
$M_h : \mathbb{C} \to \mathbb{R}_{\ge 0\infty}$ satisfying $T_\Gamma^* h(\zeta) \le M_h(\zeta)$
(and hence $\|T_{\Gamma, \varepsilon} h(\zeta)\|_\mathrm{e} \le M_h(\zeta)$ for all $\varepsilon >
0$) for all $\zeta \in \mathbb{C}$ and
$\int_\Gamma M_h(\zeta)^p \, d\sigma_\Gamma(\zeta) \le B_{\max}^p \int_\Gamma
\|h(\zeta)\|_\mathrm{e}^p \, d\sigma_\Gamma(\zeta)$. -/
theorem exists_maximalTruncatedCauchyIntegral_Lp_majorant {D : ℝ} (hD : 1 ≤ D) {p : ℝ}
    (hp : 1 < p) :
    ∃ B_max : ℝ≥0, ∀ Γ : Set ℂ, IsAhlforsDavidOneRegularSet D Γ → IsConnected Γ →
      ∀ h : ℂ → ℂ, Integrable h (curveArcLengthMeasure Γ) →
        (∃ M : ℝ, ∀ z : ℂ, ‖h z‖ ≤ M) →
        (∃ R₀ : ℝ, ∀ z : ℂ, R₀ < ‖z‖ → h z = 0) →
        ∃ M_h : ℂ → ℝ≥0∞, Measurable M_h ∧
          (∀ ε : ℝ, 0 < ε → ∀ ζ : ℂ, ‖truncatedCauchyIntegral Γ ε h ζ‖ₑ ≤ M_h ζ) ∧
          (∀ ζ : ℂ, maximalTruncatedCauchyIntegral Γ h ζ ≤ M_h ζ) ∧
          ∫⁻ ζ, M_h ζ ^ p ∂curveArcLengthMeasure Γ ≤
            ENNReal.ofReal ((B_max : ℝ) ^ p) *
              ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂curveArcLengthMeasure Γ := by
  have hD_pos : 0 < D := by linarith
  have hp_pos : 0 < p := by linarith
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_ne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
  set C_max : ℝ := (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) ^ (1 / p)
  set B_max : ℝ := smoothCauchyMaxLpConst D p + 256 * D * C_max
  have h1_nn : 0 ≤ smoothCauchyMaxLpConst D p := smoothCauchyMaxLpConst_nonneg hD hp
  have h2_nn : 0 ≤ 256 * D * C_max := by
    have : 0 ≤ C_max := Real.rpow_nonneg (by positivity) _
    positivity
  have hB_nn : 0 ≤ B_max := add_nonneg h1_nn h2_nn
  refine ⟨Real.toNNReal B_max, fun Γ hΓ hconn h hh_int hh_bdd hh_supp ↦ ?_⟩
  let μ := curveArcLengthMeasure Γ
  set S_h : ℂ → ℝ≥0∞ := fun ζ ↦ ⨆ k : ℕ, smoothCauchyMaxOp Γ (1 / ((k : ℝ) + 1)) h ζ
  let M_h : ℂ → ℝ≥0∞ := fun ζ ↦ S_h ζ + ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ
  have hmeas_k : ∀ k : ℕ, Measurable (smoothCauchyMaxOp Γ (1 / ((k : ℝ) + 1)) h) := fun k ↦
    measurable_smoothCauchyMaxOp (by positivity) hh_int
  have hmeas_S : Measurable S_h := Measurable.iSup hmeas_k
  have hmeas_M : Measurable (TauCeti.maximalFunction μ h) := measurable_maximalFunction_curve μ h
  have hM_meas : Measurable M_h := hmeas_S.add (hmeas_M.const_mul _)
  have hpt_eps : ∀ ε : ℝ, 0 < ε → ∀ ζ : ℂ, ‖truncatedCauchyIntegral Γ ε h ζ‖ₑ ≤ M_h ζ := by
    intro ε hε ζ
    obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
    have hk_le : 1 / ((k : ℝ) + 1) ≤ ε := by
      rw [one_div_le (by positivity) hε, one_div]
      exact (lt_trans hk (by linarith)).le
    have h1 := enorm_sharpCauchy_sub_smoothCauchyOp_le hΓ hε hh_int ζ
    have h2 : ‖smoothCauchyOp Γ ε h ζ‖ₑ ≤ S_h ζ :=
      (enorm_smoothCauchyOp_le_smoothCauchyMaxOp Γ hk_le h ζ).trans
        (le_iSup (fun m : ℕ ↦ smoothCauchyMaxOp Γ (1 / ((m : ℝ) + 1)) h ζ) k)
    rw [truncatedCauchyIntegral_apply]
    calc ‖∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ‖ₑ
        = ‖smoothCauchyOp Γ ε h ζ +
            ((∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ) -
              smoothCauchyOp Γ ε h ζ)‖ₑ := by congr 1; ring
      _ ≤ ‖smoothCauchyOp Γ ε h ζ‖ₑ +
            ‖(∫ η in (Metric.closedBall ζ ε)ᶜ, h η / (η - ζ) ∂μ) -
              smoothCauchyOp Γ ε h ζ‖ₑ := eNorm_add_le _ _
      _ ≤ S_h ζ + ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ := add_le_add h2 h1
  have hpt_max : ∀ ζ : ℂ, maximalTruncatedCauchyIntegral Γ h ζ ≤ M_h ζ := fun ζ ↦ by
    rw [maximalTruncatedCauchyIntegral_def]
    exact iSup₂_le fun ε hε ↦ hpt_eps ε hε ζ
  have hS_lint : ∫⁻ ζ, S_h ζ ^ p ∂μ ≤
      ENNReal.ofReal (smoothCauchyMaxLpConst D p ^ p) * ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ := by
    have hpow_eq : ∀ ζ : ℂ, S_h ζ ^ p =
        ⨆ k : ℕ, smoothCauchyMaxOp Γ (1 / ((k : ℝ) + 1)) h ζ ^ p := fun ζ ↦
      iSup_rpow_of_monotone (monotone_smoothCauchyMaxOp_inv_succ Γ h ζ) hp_pos
    simp_rw [hpow_eq]
    rw [lintegral_iSup (fun k ↦ (hmeas_k k).pow_const p) fun j k hjk ζ ↦
      ENNReal.rpow_le_rpow (monotone_smoothCauchyMaxOp_inv_succ Γ h ζ hjk) hp_pos.le]
    exact iSup_le fun k ↦
      lintegral_rpow_smoothCauchyMaxOp_le hΓ hconn (by positivity) hp hh_int hh_bdd hh_supp
  have h1_Lp : eLpNorm S_h (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (smoothCauchyMaxLpConst D p) * eLpNorm h (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hmeas_S.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh_int.aestronglyMeasurable,
      hp_toReal]
    simp_rw [eNorm_eq_self]
    calc (∫⁻ ζ, S_h ζ ^ p ∂μ) ^ (1 / p)
        ≤ (ENNReal.ofReal (smoothCauchyMaxLpConst D p ^ p) *
            ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hS_lint (by positivity)
      _ = ENNReal.ofReal (smoothCauchyMaxLpConst D p) *
            (∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h1_nn p) (by positivity),
            ← Real.rpow_mul h1_nn, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have h2_Lp : eLpNorm (fun ζ ↦ ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ)
        (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal (256 * D * C_max) * eLpNorm h (ENNReal.ofReal p) μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top
        (hmeas_M.const_mul _).aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh_int.aestronglyMeasurable,
      hp_toReal]
    simp_rw [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    rw [lintegral_const_mul' _ _
        (ENNReal.rpow_lt_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top).ne,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    have hmax := lintegral_rpow_maximalFunction_curve_le hΓ hh_int.aestronglyMeasurable.eNorm hp
    calc ENNReal.ofReal (256 * D) *
            (∫⁻ ζ, TauCeti.maximalFunction μ h ζ ^ p ∂μ) ^ (1 / p)
        ≤ ENNReal.ofReal (256 * D) *
            (ENNReal.ofReal (p * 2 ^ p / (p - 1) * (512 * D ^ 2)) *
              ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) :=
          mul_le_mul_right (ENNReal.rpow_le_rpow hmax (by positivity)) _
      _ = ENNReal.ofReal (256 * D * C_max) * (∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h1le : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le
  have hM_eLp : eLpNorm M_h (ENNReal.ofReal p) μ ≤
      ENNReal.ofReal B_max * eLpNorm h (ENNReal.ofReal p) μ := by
    calc eLpNorm M_h (ENNReal.ofReal p) μ
        ≤ eLpNorm S_h (ENNReal.ofReal p) μ +
            eLpNorm (fun ζ ↦ ENNReal.ofReal (256 * D) * TauCeti.maximalFunction μ h ζ)
              (ENNReal.ofReal p) μ := eLpNorm_add_le h1le
      _ ≤ ENNReal.ofReal (smoothCauchyMaxLpConst D p) * eLpNorm h (ENNReal.ofReal p) μ +
            ENNReal.ofReal (256 * D * C_max) * eLpNorm h (ENNReal.ofReal p) μ :=
          add_le_add h1_Lp h2_Lp
      _ = ENNReal.ofReal B_max * eLpNorm h (ENNReal.ofReal p) μ := by
          rw [← add_mul, ← ENNReal.ofReal_add h1_nn h2_nn]
  refine ⟨M_h, hM_meas, hpt_eps, hpt_max, ?_⟩
  rw [Real.coe_toNNReal B_max hB_nn]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hM_meas.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_ne_top hh_int.aestronglyMeasurable,
    hp_toReal] at hM_eLp
  simp_rw [eNorm_eq_self] at hM_eLp
  have hpow := ENNReal.rpow_le_rpow hM_eLp hp_pos.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hB_nn hp_pos.le] at hpow

/-! ### 3. Ahlfors–David 1-regularity of intersecting compact connected regular sets -/

private lemma ediam_lt_top_of_isCompact {K : Set ℂ} (hK : IsCompact K) :
    Metric.ediam K < ⊤ :=
  lt_top_iff_ne_top.mpr (Metric.isBounded_iff_ediam_ne_top.mp hK.isBounded)

private lemma finite_sphere_inter_sphere_of_ne {w₁ w₂ : ℂ} (hw : w₁ ≠ w₂) (d : ℝ) :
    (Metric.sphere w₁ d ∩ Metric.sphere w₂ d).Finite := by
  set u : ℂ := w₂ - w₁
  have hu : u ≠ 0 := sub_ne_zero.mpr hw.symm
  let φ : ℂ → ℂ := fun z ↦ (z - w₁) / u
  have hφ_inj : Function.Injective φ := fun z₁ z₂ hz ↦ by
    have h1 := congrArg (· * u) hz
    dsimp only [φ] at h1
    rw [div_mul_cancel₀ _ hu, div_mul_cancel₀ _ hu] at h1
    exact sub_left_injective h1
  set r : ℝ := d / ‖u‖
  set c : ℝ := Real.sqrt (r ^ 2 - 1 / 4)
  let P : Set ℂ := {⟨1 / 2, c⟩, ⟨1 / 2, -c⟩}
  refine Set.Finite.of_finite_image (((Set.finite_singleton _).insert _ : P.Finite).subset ?_)
    hφ_inj.injOn
  rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
  rw [Metric.mem_sphere, dist_eq_norm] at hz1 hz2
  have hnorm1 : ‖φ z‖ = r := by simp only [φ, norm_div, hz1, r]
  have hsub1 : φ z - 1 = (z - w₂) / u := by
    simp only [φ, u]; rw [div_sub_one hu]; congr 1; ring
  have hnorm2 : ‖φ z - 1‖ = r := by rw [hsub1, norm_div, hz2]
  have hsq1 : (φ z).re ^ 2 + (φ z).im ^ 2 = r ^ 2 := by
    have h := Complex.sq_norm (φ z)
    rw [hnorm1, Complex.normSq_apply] at h
    linarith [sq ((φ z).re), sq ((φ z).im)]
  have hsq2 : ((φ z).re - 1) ^ 2 + (φ z).im ^ 2 = r ^ 2 := by
    have h := Complex.sq_norm (φ z - 1)
    rw [hnorm2, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith [sq ((φ z).re - 1), sq ((φ z).im)]
  have hre : (φ z).re = 1 / 2 := by linarith
  have habs_im : |(φ z).im| = c := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; nlinarith [hsq1, hre]
  rcases abs_cases (φ z).im with ⟨him_eq, _⟩ | ⟨him_eq, _⟩
  · exact Or.inl (Complex.ext hre (by linarith))
  · exact Or.inr (Set.mem_singleton_iff.mpr (Complex.ext hre (by linarith)))

private lemma sum_hausdorffMeasure_inter_sphere_le {Γ : Set ℂ} (hΓ_closed : IsClosed Γ) (d : ℝ)
    (F : Finset ℂ) :
    ∑ w ∈ F, (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) ≤ (μH[1] : Measure ℂ) Γ := by
  classical
  have hle_union : ∑ w ∈ F, (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) =
      (μH[1] : Measure ℂ) (⋃ w ∈ F, (Γ ∩ Metric.sphere w d)) := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.set_biUnion_insert, ih]
      have hmeas_U : MeasurableSet (⋃ w ∈ s, (Γ ∩ Metric.sphere w d)) :=
        s.measurableSet_biUnion fun w _ ↦
          hΓ_closed.measurableSet.inter isClosed_sphere.measurableSet
      have hfin_inter : ((Γ ∩ Metric.sphere a d) ∩ ⋃ w ∈ s, (Γ ∩ Metric.sphere w d)).Finite := by
        rw [Set.inter_iUnion₂]
        refine s.finite_toSet.biUnion fun w hws ↦ ?_
        have haw : a ≠ w := fun heq ↦ ha (heq ▸ hws)
        exact (finite_sphere_inter_sphere_of_ne haw d).subset fun z ⟨⟨_, hza⟩, _, hzw⟩ ↦
          ⟨hza, hzw⟩
      have hnull : (μH[1] : Measure ℂ)
          ((Γ ∩ Metric.sphere a d) ∩ ⋃ w ∈ s, (Γ ∩ Metric.sphere w d)) = 0 := by
        have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
        exact hfin_inter.measure_zero _
      have hadd := measure_union_add_inter (μ := (μH[1] : Measure ℂ))
        (Γ ∩ Metric.sphere a d) hmeas_U
      rw [hnull, add_zero] at hadd
      exact hadd.symm
  rw [hle_union]
  exact measure_mono (Set.iUnion₂_subset fun _ _ ↦ Set.inter_subset_left)

/-- Sharp total-length bound for compact Ahlfors–David $1$-regular planar sets: every compact
$(1, D)$-Ahlfors–David regular set $\Gamma \subseteq \mathbb{C}$ satisfies
$\mathcal{H}^1(\Gamma) \le \mathrm{ofReal}(D \, \mathrm{diam}(\Gamma))$. -/
theorem hausdorffMeasure_le_mul_diam_of_isCompact_isAhlforsDavidOneRegularSet {D : ℝ} {Γ : Set ℂ}
    (hΓ_comp : IsCompact Γ) (hΓ : IsAhlforsDavidOneRegularSet D Γ) :
    (μH[1] : Measure ℂ) Γ ≤ ENNReal.ofReal (D * Metric.diam Γ) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  have hediam_lt : Metric.ediam Γ < ⊤ := ediam_lt_top_of_isCompact hΓ_comp
  have hediam_pos : 0 < Metric.ediam Γ := hΓ'.ediam_pos le_rfl
  set d : ℝ := Metric.diam Γ
  have hd_pos : 0 < d := ENNReal.toReal_pos hediam_pos.ne' hediam_lt.ne
  have hd_eq : ENNReal.ofReal d = Metric.ediam Γ := by
    simpa [d, Metric.diam] using ENNReal.ofReal_toReal hediam_lt.ne
  have hΓ_fin_meas : (μH[1] : Measure ℂ) Γ < ⊤ :=
    (curveArcLengthMeasure_total_le_of_ediam_lt_top hΓ hediam_lt).trans_lt ENNReal.ofReal_lt_top
  have hΓ_inf : Γ.Infinite := by
    intro hfin
    have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    exact hΓ'.hausdorffMeasure_ne_zero (by simpa [Nat.cast_one] using hfin.measure_zero _)
  by_contra hgt
  push Not at hgt
  set H : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  have hH_pos : 0 < H := ENNReal.toReal_pos
    (by simpa [Nat.cast_one] using hΓ'.hausdorffMeasure_ne_zero) hΓ_fin_meas.ne
  have hH_nn : 0 ≤ H := hH_pos.le
  have hH_eq : ENNReal.ofReal H = (μH[1] : Measure ℂ) Γ := ENNReal.ofReal_toReal hΓ_fin_meas.ne
  rw [← hH_eq] at hgt
  have hDd_lt_H : D * d < H := (ENNReal.ofReal_lt_ofReal_iff hH_pos).mp hgt
  set ε : ℝ := H - D * d
  have hε_pos : 0 < ε := sub_pos.mpr hDd_lt_H
  have hsp_ge : ∀ w ∈ Γ, ENNReal.ofReal ε ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) := by
    intro w hw
    have hcov : Γ ⊆ (Γ ∩ Metric.ball w d) ∪ (Γ ∩ Metric.sphere w d) := by
      intro y hy
      have hdist : dist y w ≤ d := Metric.dist_le_diam_of_mem hΓ_comp.isBounded hy hw
      rcases lt_or_eq_of_le hdist with hlt | heq
      · exact Or.inl ⟨hy, Metric.mem_ball.mpr hlt⟩
      · exact Or.inr ⟨hy, Metric.mem_sphere.mpr heq⟩
    have hball_le : (μH[1] : Measure ℂ) (Γ ∩ Metric.ball w d) ≤ ENNReal.ofReal (D * d) := by
      simpa [Nat.cast_one] using hΓ'.upper_bound hw hd_pos hd_eq.le
    have hsum : ENNReal.ofReal (D * d) + ENNReal.ofReal ε ≤
        ENNReal.ofReal (D * d) + (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) := by
      calc ENNReal.ofReal (D * d) + ENNReal.ofReal ε
          = ENNReal.ofReal H := by
            rw [← ENNReal.ofReal_add (by positivity) hε_pos.le]
            congr 1; ring
        _ = (μH[1] : Measure ℂ) Γ := hH_eq
        _ ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball w d) +
              (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) :=
            (measure_mono hcov).trans (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (D * d) + (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) :=
            add_le_add hball_le le_rfl
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
  set N : ℕ := ⌊H / ε⌋₊ + 1
  obtain ⟨F, hFΓ, hF_card⟩ := hΓ_inf.exists_subset_card_eq N
  have hsum_le : (N : ℝ≥0∞) * ENNReal.ofReal ε ≤ ENNReal.ofReal H := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal ε
        = ∑ _w ∈ F, ENNReal.ofReal ε := by simp [hF_card]
      _ ≤ ∑ w ∈ F, (μH[1] : Measure ℂ) (Γ ∩ Metric.sphere w d) :=
          Finset.sum_le_sum fun w hw ↦ hsp_ge w (hFΓ hw)
      _ ≤ (μH[1] : Measure ℂ) Γ := sum_hausdorffMeasure_inter_sphere_le hΓ'.isClosed d F
      _ = ENNReal.ofReal H := hH_eq.symm
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at hsum_le
  have hreal : (N : ℝ) * ε ≤ H := (ENNReal.ofReal_le_ofReal_iff hH_nn).mp hsum_le
  have hgt_N : H / ε < (N : ℝ) := by
    dsimp only [N]
    push_cast
    exact Nat.lt_floor_add_one (H / ε)
  have hgt_mul : H < (N : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hgt_N
  linarith

private lemma hausdorffMeasure_inter_ball_le_two_mul {D : ℝ} {Γ : Set ℂ}
    (hΓ_comp : IsCompact Γ) (hΓ : IsAhlforsDavidOneRegularSet D Γ) (z : ℂ) {r : ℝ}
    (hr : 0 < r) :
    (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r) ≤ ENNReal.ofReal (2 * D * r) := by
  have hΓ' : MeasureTheory.IsADRegularSetWith 1 D Γ := isAhlforsDavidOneRegularSet_iff.mp hΓ
  have hD_pos : 0 < D := hΓ'.pos_constant
  rcases (Γ ∩ Metric.ball z r).eq_empty_or_nonempty with hemp | ⟨w, hwΓ, hwB⟩
  · simp [hemp]
  by_cases hdiam : ENNReal.ofReal (2 * r) ≤ Metric.ediam Γ
  · have hsub : Γ ∩ Metric.ball z r ⊆ Γ ∩ Metric.ball w (2 * r) := by
      intro y ⟨hyΓ, hyB⟩
      refine ⟨hyΓ, Metric.mem_ball.mpr ?_⟩
      calc dist y w ≤ dist y z + dist z w := dist_triangle y z w
        _ = dist y z + dist w z := by rw [dist_comm z w]
        _ < r + r := add_lt_add (Metric.mem_ball.mp hyB) (Metric.mem_ball.mp hwB)
        _ = 2 * r := by ring
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r)
        ≤ (μH[1] : Measure ℂ) (Γ ∩ Metric.ball w (2 * r)) := measure_mono hsub
      _ ≤ ENNReal.ofReal (D * (2 * r) ^ 1) := by
          simpa [Nat.cast_one] using hΓ'.upper_bound hwΓ (by positivity) hdiam
      _ = ENNReal.ofReal (2 * D * r) := by ring_nf
  · have hlt : Metric.ediam Γ < ENNReal.ofReal (2 * r) := lt_of_not_ge hdiam
    have hediam_lt : Metric.ediam Γ < ⊤ := ediam_lt_top_of_isCompact hΓ_comp
    have hd_lt : Metric.diam Γ < 2 * r := by
      have h1 : ENNReal.ofReal (Metric.diam Γ) < ENNReal.ofReal (2 * r) := by
        rwa [Metric.diam, ENNReal.ofReal_toReal hediam_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
    calc (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r)
        ≤ (μH[1] : Measure ℂ) Γ := measure_mono Set.inter_subset_left
      _ ≤ ENNReal.ofReal (D * Metric.diam Γ) :=
          hausdorffMeasure_le_mul_diam_of_isCompact_isAhlforsDavidOneRegularSet hΓ_comp hΓ
      _ ≤ ENNReal.ofReal (2 * D * r) := ENNReal.ofReal_le_ofReal (by nlinarith)

/-- If $\Gamma_1, \Gamma_2 \subseteq \mathbb{C}$ are compact connected planar sets that are
Ahlfors–David $1$-regular with constants $D_1, D_2$ and satisfy $\Gamma_1 \cap \Gamma_2 \ne
\varnothing$, then $\Gamma_1 \cup \Gamma_2$ is Ahlfors–David $1$-regular with constant
$\max(2, 2(D_1 + D_2))$. -/
theorem isAhlforsDavidOneRegularSet_union_of_inter_nonempty {D₁ D₂ : ℝ} {Γ₁ Γ₂ : Set ℂ}
    (hΓ₁_reg : IsAhlforsDavidOneRegularSet D₁ Γ₁)
    (hΓ₂_reg : IsAhlforsDavidOneRegularSet D₂ Γ₂)
    (hΓ₁_conn : IsConnected Γ₁) (hΓ₂_conn : IsConnected Γ₂)
    (hΓ₁_comp : IsCompact Γ₁) (hΓ₂_comp : IsCompact Γ₂)
    (hinter : (Γ₁ ∩ Γ₂).Nonempty) :
    IsAhlforsDavidOneRegularSet (max 2 (2 * (D₁ + D₂))) (Γ₁ ∪ Γ₂) := by
  have hΓ₁' : MeasureTheory.IsADRegularSetWith 1 D₁ Γ₁ := isAhlforsDavidOneRegularSet_iff.mp hΓ₁_reg
  have hΓ₂' : MeasureTheory.IsADRegularSetWith 1 D₂ Γ₂ := isAhlforsDavidOneRegularSet_iff.mp hΓ₂_reg
  have hD₁_pos : 0 < D₁ := hΓ₁'.pos_constant
  have hD₂_pos : 0 < D₂ := hΓ₂'.pos_constant
  set Γ : Set ℂ := Γ₁ ∪ Γ₂
  set D : ℝ := max 2 (2 * (D₁ + D₂))
  have hD_ge2 : 2 ≤ D := le_max_left _ _
  have hD_pos : 0 < D := lt_of_lt_of_le two_pos hD_ge2
  have hΓ_comp : IsCompact Γ := hΓ₁_comp.union hΓ₂_comp
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hinter
  have hΓ_conn : IsConnected Γ :=
    ⟨⟨z₀, Or.inl hz₀₁⟩, hΓ₁_conn.isPreconnected.union z₀ hz₀₁ hz₀₂ hΓ₂_conn.isPreconnected⟩
  have hΓ_ne0 : (μH[(1 : ℕ)] : Measure ℂ) Γ ≠ 0 := fun h0 ↦
    hΓ₁'.hausdorffMeasure_ne_zero (measure_mono_null Set.subset_union_left h0)
  rw [isAhlforsDavidOneRegularSet_iff]
  refine ⟨hΓ_comp.isClosed, hΓ_ne0, hD_pos, ?_, ?_⟩
  · intro z hz r hr hr_diam
    have hediam_lt : Metric.ediam Γ < ⊤ := ediam_lt_top_of_isCompact hΓ_comp
    have hr_le_diam : r ≤ Metric.diam Γ := by
      have h1 : ENNReal.ofReal r ≤ ENNReal.ofReal (Metric.diam Γ) := by
        rwa [Metric.diam, ENNReal.ofReal_toReal hediam_lt.ne]
      exact (ENNReal.ofReal_le_ofReal_iff Metric.diam_nonneg).mp h1
    have hex_w : ∃ w ∈ Γ, r / 2 ≤ dist w z := by
      obtain ⟨w₀, hw₀Γ, hw₀_max⟩ := hΓ_comp.exists_isMaxOn ⟨z, hz⟩
        (continuous_id.dist continuous_const).continuousOn
      refine ⟨w₀, hw₀Γ, ?_⟩
      have hdiam_le : Metric.diam Γ ≤ 2 * dist w₀ z :=
        Metric.diam_le_of_forall_dist_le (by positivity) fun p hp q hq ↦ by
          have hp_le : dist p z ≤ dist w₀ z := hw₀_max hp
          have hq_le : dist q z ≤ dist w₀ z := hw₀_max hq
          calc dist p q ≤ dist p z + dist z q := dist_triangle p z q
            _ = dist p z + dist q z := by rw [dist_comm z q]
            _ ≤ dist w₀ z + dist w₀ z := add_le_add hp_le hq_le
            _ = 2 * dist w₀ z := by ring
      linarith
    obtain ⟨w, hwΓ, hw_dist⟩ := hex_w
    let f : ℂ → ℝ := fun x ↦ dist x z
    have hflip : LipschitzWith 1 f := LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [f, NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_dist_sub_le x y z
    have hf_conn : IsPreconnected (f '' Γ) :=
      hΓ_conn.isPreconnected.image f hflip.continuous.continuousOn
    have h0_mem : (0 : ℝ) ∈ f '' Γ := ⟨z, hz, dist_self z⟩
    have hw_mem : dist w z ∈ f '' Γ := ⟨w, hwΓ, rfl⟩
    have hIco : Set.Ico 0 (r / 2) ⊆ f '' (Γ ∩ Metric.ball z r) := by
      intro t ⟨ht0, htr⟩
      have ht_mem : t ∈ f '' Γ :=
        hf_conn.ordConnected.out h0_mem hw_mem ⟨ht0, htr.le.trans hw_dist⟩
      rcases ht_mem with ⟨x, hxΓ, rfl⟩
      exact ⟨x, ⟨hxΓ, Metric.mem_ball.mpr (by dsimp [f] at htr; linarith)⟩, rfl⟩
    calc ENNReal.ofReal (D⁻¹ * r ^ (1 : ℕ))
        ≤ ENNReal.ofReal (2⁻¹ * r ^ (1 : ℕ)) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_right (inv_anti₀ two_pos hD_ge2) (by positivity))
      _ = ENNReal.ofReal (r / 2 - 0) := by ring_nf
      _ = volume (Set.Ico (0 : ℝ) (r / 2)) := Real.volume_Ico.symm
      _ = (μH[1] : Measure ℝ) (Set.Ico (0 : ℝ) (r / 2)) := by rw [hausdorffMeasure_real]
      _ ≤ (μH[1] : Measure ℝ) (f '' (Γ ∩ Metric.ball z r)) := measure_mono hIco
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℂ) (Γ ∩ Metric.ball z r) := by
          simpa using hflip.hausdorffMeasure_image_le zero_le_one (Γ ∩ Metric.ball z r)
      _ = (μH[(1 : ℕ)] : Measure ℂ) (Γ ∩ Metric.ball z r) := by simp
  · intro z _ r hr _
    have hunion : Γ ∩ Metric.ball z r =
        (Γ₁ ∩ Metric.ball z r) ∪ (Γ₂ ∩ Metric.ball z r) := Set.union_inter_distrib_right _ _ _
    rw [Nat.cast_one, hunion]
    calc (μH[1] : Measure ℂ) ((Γ₁ ∩ Metric.ball z r) ∪ (Γ₂ ∩ Metric.ball z r))
        ≤ (μH[1] : Measure ℂ) (Γ₁ ∩ Metric.ball z r) +
            (μH[1] : Measure ℂ) (Γ₂ ∩ Metric.ball z r) := measure_union_le _ _
      _ ≤ ENNReal.ofReal (2 * D₁ * r) + ENNReal.ofReal (2 * D₂ * r) :=
          add_le_add (hausdorffMeasure_inter_ball_le_two_mul hΓ₁_comp hΓ₁_reg z hr)
            (hausdorffMeasure_inter_ball_le_two_mul hΓ₂_comp hΓ₂_reg z hr)
      _ = ENNReal.ofReal (2 * (D₁ + D₂) * r) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          ring_nf
      _ ≤ ENNReal.ofReal (D * r ^ (1 : ℕ)) := by
          rw [pow_one]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le)

/-- Combined connectedness and Ahlfors–David $1$-regularity for the union $\Gamma_1 \cup \Gamma_2$
of two intersecting compact connected Ahlfors–David $1$-regular planar sets. -/
theorem isConnected_and_isAhlforsDavidOneRegularSet_union_of_inter_nonempty {D₁ D₂ : ℝ}
    {Γ₁ Γ₂ : Set ℂ} (hΓ₁_reg : IsAhlforsDavidOneRegularSet D₁ Γ₁)
    (hΓ₂_reg : IsAhlforsDavidOneRegularSet D₂ Γ₂)
    (hΓ₁_conn : IsConnected Γ₁) (hΓ₂_conn : IsConnected Γ₂)
    (hΓ₁_comp : IsCompact Γ₁) (hΓ₂_comp : IsCompact Γ₂)
    (hinter : (Γ₁ ∩ Γ₂).Nonempty) :
    IsConnected (Γ₁ ∪ Γ₂) ∧
      IsAhlforsDavidOneRegularSet (max 2 (2 * (D₁ + D₂))) (Γ₁ ∪ Γ₂) := by
  obtain ⟨z₀, hz₀₁, hz₀₂⟩ := hinter
  exact ⟨⟨⟨z₀, Or.inl hz₀₁⟩,
      hΓ₁_conn.isPreconnected.union z₀ hz₀₁ hz₀₂ hΓ₂_conn.isPreconnected⟩,
    isAhlforsDavidOneRegularSet_union_of_inter_nonempty hΓ₁_reg hΓ₂_reg hΓ₁_conn hΓ₂_conn
      hΓ₁_comp hΓ₂_comp ⟨z₀, hz₀₁, hz₀₂⟩⟩

/-- Sharpness of `(Γ₁ ∩ Γ₂).Nonempty` in `isAhlforsDavidOneRegularSet_union_of_inter_nonempty`:
for every candidate regularity bound $B \in \mathbb{R}$, there exist two disjoint compact connected
$(1, 2)$-Ahlfors–David regular planar segments whose union is not $(1, B)$-Ahlfors–David regular. -/
theorem not_isAhlforsDavidOneRegularSet_disjoint_segments_union (B : ℝ) :
    ∃ Γ₁ Γ₂ : Set ℂ, IsCompact Γ₁ ∧ IsConnected Γ₁ ∧ IsAhlforsDavidOneRegularSet 2 Γ₁ ∧
      IsCompact Γ₂ ∧ IsConnected Γ₂ ∧ IsAhlforsDavidOneRegularSet 2 Γ₂ ∧
      Disjoint Γ₁ Γ₂ ∧ ¬ IsAhlforsDavidOneRegularSet B (Γ₁ ∪ Γ₂) := by
  set R : ℝ := max 4 (4 * |B| + 4)
  have hR_ge4 : 4 ≤ R := le_max_left _ _
  let Γ₁ : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
  let Γ₂ : Set ℂ := Complex.ofReal '' Set.Icc R (R + 1)
  have h1_comp : IsCompact Γ₁ := isCompact_Icc.image Complex.continuous_ofReal
  have h1_conn : IsConnected Γ₁ :=
    (isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn
  have h1_reg : IsAhlforsDavidOneRegularSet 2 Γ₁ := isAhlforsDavidOneRegularSet_ofReal_Icc
  have h2_comp : IsCompact Γ₂ := isCompact_Icc.image Complex.continuous_ofReal
  have h2_conn : IsConnected Γ₂ :=
    (isConnected_Icc (by linarith : R ≤ R + 1)).image _ Complex.continuous_ofReal.continuousOn
  have h2_reg : IsAhlforsDavidOneRegularSet 2 Γ₂ :=
    isAhlforsDavidOneRegularSet_ofReal_Icc_of_lt (by linarith)
  have hdisj : Disjoint Γ₁ Γ₂ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have heq : y = x := Complex.ofReal_injective hxy
    linarith [hx.2, hy.1]
  refine ⟨Γ₁, Γ₂, h1_comp, h1_conn, h1_reg, h2_comp, h2_conn, h2_reg, hdisj, fun hreg ↦ ?_⟩
  have hreg' : MeasureTheory.IsADRegularSetWith 1 B (Γ₁ ∪ Γ₂) :=
    isAhlforsDavidOneRegularSet_iff.mp hreg
  have hB_pos : 0 < B := hreg'.pos_constant
  have h0_mem : (0 : ℂ) ∈ Γ₁ ∪ Γ₂ := Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩
  have hR_mem : (R : ℂ) ∈ Γ₁ ∪ Γ₂ := Or.inr ⟨R, ⟨le_rfl, by linarith⟩, rfl⟩
  have hdiam_ge : ENNReal.ofReal (R / 2) ≤ Metric.ediam (Γ₁ ∪ Γ₂) := by
    calc ENNReal.ofReal (R / 2)
        ≤ ENNReal.ofReal R := ENNReal.ofReal_le_ofReal (by linarith)
      _ = edist (0 : ℂ) (R : ℂ) := by
          rw [edist_dist, dist_zero_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      _ ≤ Metric.ediam (Γ₁ ∪ Γ₂) := Metric.edist_le_ediam_of_mem h0_mem hR_mem
  have hinter_eq : (Γ₁ ∪ Γ₂) ∩ Metric.ball (0 : ℂ) (R / 2) = Γ₁ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_union, Metric.mem_ball, dist_zero_right]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz1 | ⟨y, hy, rfl⟩, hdist⟩
      · exact hz1
      · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hy.1])] at hdist
        linarith [hy.1, hdist]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨Or.inl ⟨x, hx, rfl⟩,
        by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; linarith [hx.2]⟩
  have hlow := hreg'.lower_bound h0_mem (by linarith : 0 < R / 2) hdiam_ge
  rw [hinter_eq, pow_one, Nat.cast_one, ← curveArcLengthMeasure_univ,
    curveArcLengthMeasure_ofReal_Icc, sub_zero] at hlow
  have hreal : B⁻¹ * (R / 2) ≤ 1 := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hlow
  have hR_le : R ≤ 2 * B := by
    have := (inv_mul_le_iff₀ hB_pos).mp hreal
    linarith
  have hB_le : B ≤ |B| := le_abs_self B
  have hR_geB : 4 * |B| + 4 ≤ R := le_max_right _ _
  linarith

/-! ### 4. Two-curve uniform $L^p$, $L^2$, and $L^1$ majorant theorems -/

private lemma isFiniteMeasure_curveArcLengthMeasure_of_isCompact {D : ℝ} {Γ : Set ℂ}
    (hΓ_comp : IsCompact Γ) (hΓ_reg : IsAhlforsDavidOneRegularSet D Γ) :
    IsFiniteMeasure (curveArcLengthMeasure Γ) :=
  ⟨by
    rw [curveArcLengthMeasure_univ]
    exact (curveArcLengthMeasure_total_le_of_ediam_lt_top hΓ_reg
      (ediam_lt_top_of_isCompact hΓ_comp)).trans_lt ENNReal.ofReal_lt_top⟩

/-- Unconditional two-curve uniform $L^p \cap L^1$ majorant theorem ($1 < p < \infty$): if
$\Gamma_1, \Gamma_2 \subseteq \mathbb{C}$ are compact connected Ahlfors–David $1$-regular planar
sets (allowing both disjoint and intersecting curves) and $f_1 \in L^\infty(\sigma_{\Gamma_1})$,
then there exists a non-negative majorant $G \in L^p(\sigma_{\Gamma_2}) \cap L^1(\sigma_{\Gamma_2})$
such that for $\sigma_{\Gamma_2}$-almost every $w \in \mathbb{C}$,
$\|T_{\Gamma_1, \varepsilon} f_1(w)\| \le G(w)$ simultaneously for all $\varepsilon > 0$. -/
theorem exists_memLp_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
    {D₁ D₂ p : ℝ} (hp : 1 < p) {Γ₁ Γ₂ : Set ℂ} (hΓ₁_comp : IsCompact Γ₁)
    (hΓ₁_conn : IsConnected Γ₁) (hΓ₁_reg : IsAhlforsDavidOneRegularSet D₁ Γ₁)
    (hΓ₂_comp : IsCompact Γ₂) (hΓ₂_conn : IsConnected Γ₂)
    (hΓ₂_reg : IsAhlforsDavidOneRegularSet D₂ Γ₂) {f₁ : ℂ → ℂ}
    (hf₁ : MemLp f₁ ⊤ (curveArcLengthMeasure Γ₁)) :
    ∃ G : ℂ → ℝ, MemLp G (ENNReal.ofReal p) (curveArcLengthMeasure Γ₂) ∧
      Integrable G (curveArcLengthMeasure Γ₂) ∧
      (∀ w : ℂ, 0 ≤ G w) ∧
      ∀ᵐ w ∂curveArcLengthMeasure Γ₂, ∀ ε : ℝ, 0 < ε →
        ‖truncatedCauchyIntegral Γ₁ ε f₁ w‖ ≤ G w := by
  let μ₁ := curveArcLengthMeasure Γ₁
  let μ₂ := curveArcLengthMeasure Γ₂
  have hΓ₁' : MeasureTheory.IsADRegularSetWith 1 D₁ Γ₁ := isAhlforsDavidOneRegularSet_iff.mp hΓ₁_reg
  have hΓ₂' : MeasureTheory.IsADRegularSetWith 1 D₂ Γ₂ := isAhlforsDavidOneRegularSet_iff.mp hΓ₂_reg
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_curveArcLengthMeasure_of_isCompact hΓ₁_comp hΓ₁_reg
  have hμ₂_fin : IsFiniteMeasure μ₂ :=
    isFiniteMeasure_curveArcLengthMeasure_of_isCompact hΓ₂_comp hΓ₂_reg
  have hp_pos : 0 < p := by linarith
  have h1_le_p : 1 ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hp.le
  by_cases hinter : (Γ₁ ∩ Γ₂).Nonempty
  · set Γ : Set ℂ := Γ₁ ∪ Γ₂
    set D : ℝ := max 2 (2 * (D₁ + D₂))
    have hD_ge1 : 1 ≤ D := le_trans (by norm_num) (le_max_left 2 _)
    obtain ⟨hΓ_conn, hΓ_reg⟩ :=
      isConnected_and_isAhlforsDavidOneRegularSet_union_of_inter_nonempty hΓ₁_reg hΓ₂_reg
        hΓ₁_conn hΓ₂_conn hΓ₁_comp hΓ₂_comp hinter
    have hΓ_comp : IsCompact Γ := hΓ₁_comp.union hΓ₂_comp
    let μ := curveArcLengthMeasure Γ
    have hμ_fin : IsFiniteMeasure μ :=
      isFiniteMeasure_curveArcLengthMeasure_of_isCompact hΓ_comp hΓ_reg
    -- Build a bounded Borel measurable representative `g₁` of `f₁` on `μ₁`.
    set C₁_enn : ℝ≥0∞ := eLpNormEssSup f₁ μ₁
    have hC₁_lt_top : C₁_enn < ⊤ := by
      have h := hf₁.eLpNorm_lt_top
      rwa [eLpNorm_exponent_top hf₁.aestronglyMeasurable] at h
    set C₁ : ℝ := C₁_enn.toReal
    have hC₁_nn : 0 ≤ C₁ := ENNReal.toReal_nonneg
    let f₁_mk : ℂ → ℂ := hf₁.aestronglyMeasurable.mk f₁
    have hf₁_mk_sm : StronglyMeasurable f₁_mk := hf₁.aestronglyMeasurable.stronglyMeasurable_mk
    have hf₁_ae_mk : f₁ =ᵐ[μ₁] f₁_mk := hf₁.aestronglyMeasurable.ae_eq_mk
    let g₁ : ℂ → ℂ := {z : ℂ | ‖f₁_mk z‖ ≤ C₁}.indicator f₁_mk
    have hg₁_sm : StronglyMeasurable g₁ :=
      hf₁_mk_sm.indicator (measurableSet_le hf₁_mk_sm.norm.measurable measurable_const)
    have hg₁_bdd : ∀ z : ℂ, ‖g₁ z‖ ≤ C₁ := fun z ↦ by
      dsimp only [g₁]
      by_cases hz : z ∈ {w : ℂ | ‖f₁_mk w‖ ≤ C₁}
      · rw [Set.indicator_of_mem hz]; exact hz
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact hC₁_nn
    have hf₁_ae_g₁ : f₁ =ᵐ[μ₁] g₁ := by
      filter_upwards [hf₁_ae_mk, ae_le_eLpNormEssSup (f := f₁) (μ := μ₁)] with z hz_eq hz_le
      have hz_mem : z ∈ {w : ℂ | ‖f₁_mk w‖ ≤ C₁} := by
        change ‖f₁_mk z‖ ≤ C₁_enn.toReal
        rw [← hz_eq, ← toReal_eNorm]
        exact ENNReal.toReal_mono hC₁_lt_top.ne hz_le
      dsimp only [g₁]
      rw [Set.indicator_of_mem hz_mem, hz_eq]
    -- Extend `g₁` by zero outside `Γ₁` to get `h` on `Γ = Γ₁ ∪ Γ₂`.
    have hΓ₁_meas : MeasurableSet Γ₁ := hΓ₁'.isClosed.measurableSet
    let h : ℂ → ℂ := Γ₁.indicator g₁
    have hh_sm : StronglyMeasurable h := hg₁_sm.indicator hΓ₁_meas
    have hh_bdd_pt : ∀ z : ℂ, ‖h z‖ ≤ C₁ := fun z ↦ by
      dsimp only [h]
      by_cases hz : z ∈ Γ₁
      · rw [Set.indicator_of_mem hz]; exact hg₁_bdd z
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact hC₁_nn
    have hh_bdd : ∃ M : ℝ, ∀ z : ℂ, ‖h z‖ ≤ M := ⟨C₁, hh_bdd_pt⟩
    obtain ⟨R₀, hR₀⟩ := hΓ₁_comp.isBounded.subset_closedBall (0 : ℂ)
    have hh_supp : ∃ R₁ : ℝ, ∀ z : ℂ, R₁ < ‖z‖ → h z = 0 := by
      refine ⟨R₀, fun z hz ↦ ?_⟩
      have hz_not : z ∉ Γ₁ := fun hzΓ₁ ↦ by
        have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hzΓ₁
        linarith
      exact Set.indicator_of_notMem hz_not g₁
    have hh_int : Integrable h μ :=
      (integrable_const C₁).mono' hh_sm.aestronglyMeasurable
        (Filter.Eventually.of_forall hh_bdd_pt)
    -- Identify `T_{Γ₁, ε} f₁ w = T_{Γ, ε} h w` everywhere for all `ε, w`.
    have hμ_rest_Γ₁ : (curveArcLengthMeasure Γ).restrict Γ₁ = curveArcLengthMeasure Γ₁ := by
      rw [curveArcLengthMeasure_def, curveArcLengthMeasure_def,
        Measure.restrict_restrict hΓ₁_meas, Set.inter_eq_left.mpr Set.subset_union_left]
    have hT_eq : ∀ (ε : ℝ) (w : ℂ),
        truncatedCauchyIntegral Γ₁ ε f₁ w = truncatedCauchyIntegral Γ ε h w := by
      intro ε w
      rw [truncatedCauchyIntegral_congr_ae hf₁_ae_g₁ ε w, truncatedCauchyIntegral_apply,
        truncatedCauchyIntegral_apply]
      have hind_div : (fun η : ℂ ↦ h η / (η - w)) =
          Γ₁.indicator (fun η ↦ g₁ η / (η - w)) := by
        ext η
        by_cases hη : η ∈ Γ₁ <;> simp [h, hη]
      rw [hind_div, setIntegral_indicator hΓ₁_meas, ← hμ_rest_Γ₁,
        Measure.restrict_restrict isClosed_closedBall.isOpen_compl.measurableSet, Set.inter_comm]
    -- Apply the uniform `L^p` majorant theorem on `Γ`.
    obtain ⟨B_max, hB_max⟩ := exists_maximalTruncatedCauchyIntegral_Lp_majorant hD_ge1 hp
    obtain ⟨M_h, hM_meas, hM_pt_eps, _, hM_lint⟩ :=
      hB_max Γ hΓ_reg hΓ_conn h hh_int hh_bdd hh_supp
    have hh_lp_lt_top : ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ < ⊤ := by
      have hle : ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (C₁ ^ p) * μ Set.univ := by
        calc ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ
            ≤ ∫⁻ _ζ, ENNReal.ofReal (C₁ ^ p) ∂μ := by
              refine lintegral_mono fun ζ ↦ ?_
              rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
              exact ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (norm_nonneg _) (hh_bdd_pt ζ) hp_pos.le)
          _ = ENNReal.ofReal (C₁ ^ p) * μ Set.univ := by simp
      exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ))
    have hμ₂_le_μ : μ₂ ≤ μ := by
      dsimp only [μ₂, μ]
      rw [curveArcLengthMeasure_def, curveArcLengthMeasure_def]
      exact Measure.restrict_mono Set.subset_union_right le_rfl
    have hM_lint_μ₂ : ∫⁻ w, M_h w ^ p ∂μ₂ < ⊤ := by
      calc ∫⁻ w, M_h w ^ p ∂μ₂
          ≤ ∫⁻ w, M_h w ^ p ∂μ := lintegral_mono' hμ₂_le_μ le_rfl
        _ ≤ ENNReal.ofReal ((B_max : ℝ) ^ p) * ∫⁻ ζ, ‖h ζ‖ₑ ^ p ∂μ := hM_lint
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh_lp_lt_top
    -- Set `G w := (M_h w).toReal`.
    let G : ℂ → ℝ := fun w ↦ (M_h w).toReal
    have hG_meas : Measurable G := hM_meas.ennreal_toReal
    have hG_memLp : MemLp G (ENNReal.ofReal p) μ₂ := by
      rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos),
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
          ENNReal.ofReal_ne_top hG_meas.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
      refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
      refine ne_of_lt (lt_of_le_of_lt (lintegral_mono fun w ↦ ?_) hM_lint_μ₂)
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hp_pos.le
    have hG_int : Integrable G μ₂ :=
      memLp_one_iff_integrable.mp (hG_memLp.mono_exponent h1_le_p)
    have hM_ae_ne_top : ∀ᵐ w ∂μ₂, M_h w ≠ ⊤ := by
      filter_upwards [ae_lt_top (hM_meas.pow_const p) hM_lint_μ₂.ne] with w hw htop
      rw [htop, ENNReal.top_rpow_of_pos hp_pos] at hw
      exact lt_irrefl _ hw
    refine ⟨G, hG_memLp, hG_int, fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
    filter_upwards [hM_ae_ne_top] with w hw ε hε
    rw [hT_eq ε w, ← toReal_eNorm]
    exact ENNReal.toReal_mono hw (hM_pt_eps ε hε w)
  · -- Disjoint compact AD-regular curves: positive distance separation gives a constant majorant.
    have hdisj : Disjoint Γ₁ Γ₂ := Set.disjoint_iff_inter_eq_empty.mpr
      (Set.not_nonempty_iff_eq_empty.mp hinter)
    have hprod_comp : IsCompact (Γ₁ ×ˢ Γ₂) := hΓ₁_comp.prod hΓ₂_comp
    have hprod_ne : (Γ₁ ×ˢ Γ₂).Nonempty := hΓ₁'.nonempty.prod hΓ₂'.nonempty
    obtain ⟨⟨z₀, w₀⟩, ⟨hz₀, hw₀⟩, hmin⟩ :=
      hprod_comp.exists_isMinOn hprod_ne (continuous_fst.dist continuous_snd).continuousOn
    set δ : ℝ := dist z₀ w₀
    have hδ_pos : 0 < δ := dist_pos.mpr fun heq ↦
      Set.disjoint_left.mp hdisj hz₀ (heq ▸ hw₀)
    have hdist_ge : ∀ z ∈ Γ₁, ∀ w ∈ Γ₂, δ ≤ ‖z - w‖ := fun z hz w hw ↦ by
      rw [← dist_eq_norm]
      exact isMinOn_iff.mp hmin (z, w) ⟨hz, hw⟩
    have hf₁_int : Integrable f₁ μ₁ :=
      memLp_one_iff_integrable.mp (hf₁.mono_exponent le_top)
    set C₀ : ℝ := δ⁻¹ * ∫ η, ‖f₁ η‖ ∂μ₁
    have hC₀_nn : 0 ≤ C₀ :=
      mul_nonneg (inv_nonneg.mpr hδ_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)
    have hae_Γ₁ : ∀ᵐ η ∂μ₁, η ∈ Γ₁ := by
      dsimp only [μ₁]; rw [curveArcLengthMeasure_def]
      exact self_mem_ae_restrict hΓ₁'.isClosed.measurableSet
    have hae_Γ₂ : ∀ᵐ w ∂μ₂, w ∈ Γ₂ := by
      dsimp only [μ₂]; rw [curveArcLengthMeasure_def]
      exact self_mem_ae_restrict hΓ₂'.isClosed.measurableSet
    refine ⟨fun _ ↦ C₀, memLp_const C₀, integrable_const C₀, fun _ ↦ hC₀_nn, ?_⟩
    filter_upwards [hae_Γ₂] with w hw ε _
    rw [truncatedCauchyIntegral_apply]
    have hae_bd : ∀ᵐ η ∂μ₁.restrict (Metric.closedBall w ε)ᶜ,
        ‖f₁ η / (η - w)‖ ≤ δ⁻¹ * ‖f₁ η‖ := by
      filter_upwards [ae_restrict_of_ae hae_Γ₁] with η hη
      rw [norm_div, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ_pos (hdist_ge η hη w hw)) (norm_nonneg _)
    have hdom_int : IntegrableOn (fun η ↦ δ⁻¹ * ‖f₁ η‖) (Metric.closedBall w ε)ᶜ μ₁ :=
      (hf₁_int.norm.const_mul δ⁻¹).integrableOn
    calc ‖∫ η in (Metric.closedBall w ε)ᶜ, f₁ η / (η - w) ∂μ₁‖
        ≤ ∫ η in (Metric.closedBall w ε)ᶜ, ‖f₁ η / (η - w)‖ ∂μ₁ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ η in (Metric.closedBall w ε)ᶜ, δ⁻¹ * ‖f₁ η‖ ∂μ₁ := by
          by_cases hint : IntegrableOn (fun η ↦ ‖f₁ η / (η - w)‖) (Metric.closedBall w ε)ᶜ μ₁
          · exact integral_mono_ae hint hdom_int hae_bd
          · rw [integral_undef hint]
            exact integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _)
      _ ≤ ∫ η, δ⁻¹ * ‖f₁ η‖ ∂μ₁ :=
          setIntegral_le_integral (hf₁_int.norm.const_mul δ⁻¹)
            (Filter.Eventually.of_forall fun _ ↦
              mul_nonneg (inv_nonneg.mpr hδ_pos.le) (norm_nonneg _))
      _ = C₀ := integral_const_mul δ⁻¹ _

/-- Unconditional two-curve uniform $L^2 \cap L^1$ majorant theorem: if $\Gamma_1, \Gamma_2
\subseteq \mathbb{C}$ are compact connected Ahlfors–David $1$-regular planar sets and
$f_1 \in L^\infty(\sigma_{\Gamma_1})$, then there exists a non-negative majorant
$G \in L^2(\sigma_{\Gamma_2}) \cap L^1(\sigma_{\Gamma_2})$ such that for
$\sigma_{\Gamma_2}$-almost every $w \in \mathbb{C}$, $\|T_{\Gamma_1, \varepsilon} f_1(w)\| \le
G(w)$ simultaneously for all $\varepsilon > 0$. -/
theorem exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
    {D₁ D₂ : ℝ} {Γ₁ Γ₂ : Set ℂ} (hΓ₁_comp : IsCompact Γ₁) (hΓ₁_conn : IsConnected Γ₁)
    (hΓ₁_reg : IsAhlforsDavidOneRegularSet D₁ Γ₁) (hΓ₂_comp : IsCompact Γ₂)
    (hΓ₂_conn : IsConnected Γ₂) (hΓ₂_reg : IsAhlforsDavidOneRegularSet D₂ Γ₂) {f₁ : ℂ → ℂ}
    (hf₁ : MemLp f₁ ⊤ (curveArcLengthMeasure Γ₁)) :
    ∃ G : ℂ → ℝ, MemLp G 2 (curveArcLengthMeasure Γ₂) ∧
      Integrable G (curveArcLengthMeasure Γ₂) ∧
      (∀ w : ℂ, 0 ≤ G w) ∧
      ∀ᵐ w ∂curveArcLengthMeasure Γ₂, ∀ ε : ℝ, 0 < ε →
        ‖truncatedCauchyIntegral Γ₁ ε f₁ w‖ ≤ G w := by
  simpa only [ENNReal.ofReal_ofNat] using
    exists_memLp_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
      (by norm_num : (1 : ℝ) < 2) hΓ₁_comp hΓ₁_conn hΓ₁_reg hΓ₂_comp hΓ₂_conn hΓ₂_reg hf₁

/-- Scale-outer specialization of
`exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet` yielding
$\forall \varepsilon > 0$, $\sigma_{\Gamma_2}$-almost everywhere domination by a single
$G \in L^2(\sigma_{\Gamma_2}) \cap L^1(\sigma_{\Gamma_2})$. -/
theorem exists_ae_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
    {D₁ D₂ : ℝ} {Γ₁ Γ₂ : Set ℂ} (hΓ₁_comp : IsCompact Γ₁) (hΓ₁_conn : IsConnected Γ₁)
    (hΓ₁_reg : IsAhlforsDavidOneRegularSet D₁ Γ₁) (hΓ₂_comp : IsCompact Γ₂)
    (hΓ₂_conn : IsConnected Γ₂) (hΓ₂_reg : IsAhlforsDavidOneRegularSet D₂ Γ₂) {f₁ : ℂ → ℂ}
    (hf₁ : MemLp f₁ ⊤ (curveArcLengthMeasure Γ₁)) :
    ∃ G : ℂ → ℝ, MemLp G 2 (curveArcLengthMeasure Γ₂) ∧
      Integrable G (curveArcLengthMeasure Γ₂) ∧
      (∀ w : ℂ, 0 ≤ G w) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᵐ w ∂curveArcLengthMeasure Γ₂,
        ‖truncatedCauchyIntegral Γ₁ ε f₁ w‖ ≤ G w := by
  obtain ⟨G, hG2, hG1, hG0, hae⟩ :=
    exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
      hΓ₁_comp hΓ₁_conn hΓ₁_reg hΓ₂_comp hΓ₂_conn hΓ₂_reg hf₁
  exact ⟨G, hG2, hG1, hG0, fun ε hε ↦ hae.mono fun w hw ↦ hw ε hε⟩

/-! ### 5. Concrete geometric witnesses on perpendicular and parallel segments -/

/-- The vertical unit imaginary segment $i[0, 1] \subseteq \mathbb{C}$ is an Ahlfors–David
$1$-regular planar set with constant $2$. -/
theorem isAhlforsDavidOneRegularSet_mul_I_Icc :
    IsAhlforsDavidOneRegularSet 2 ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1) := by
  have hisom : Isometry (fun z : ℂ ↦ z * Complex.I) :=
    Isometry.of_dist_eq fun z w ↦ by simp [dist_eq_norm, ← sub_mul]
  have hrange : Set.range (fun z : ℂ ↦ z * Complex.I) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨z * (-Complex.I), by simp [mul_assoc]⟩
  have himg : ((fun z : ℂ ↦ z * Complex.I) '' (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) =
      (fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1 := by
    rw [← Set.image_comp]; rfl
  rw [← himg, isAhlforsDavidOneRegularSet_iff]
  exact (isAhlforsDavidOneRegularSet_iff.mp isAhlforsDavidOneRegularSet_ofReal_Icc).isometry_image
    hisom (hrange ▸ isClosed_univ)

/-- Positive intersecting witness: the perpendicular unit segments $[0, 1]$ and $i[0, 1]$ in
$\mathbb{C}$ intersect at $0$, and their union $[0, 1] \cup i[0, 1]$ is connected and
$(1, 8)$-Ahlfors–David regular. -/
theorem isAhlforsDavidOneRegularSet_perp_segments_union :
    IsConnected
        ((Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∪
          ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1)) ∧
      IsAhlforsDavidOneRegularSet 8
        ((Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∪
          ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1)) := by
  have h_inter : ((Complex.ofReal '' Set.Icc (0 : ℝ) 1) ∩
      ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1)).Nonempty :=
    ⟨0, ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩,
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  have hcont_I : Continuous (fun t : ℝ ↦ (t : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.mul continuous_const
  have h8 : (max 2 (2 * ((2 : ℝ) + 2)) : ℝ) = 8 := by norm_num
  rw [← h8]
  exact isConnected_and_isAhlforsDavidOneRegularSet_union_of_inter_nonempty
    isAhlforsDavidOneRegularSet_ofReal_Icc
    isAhlforsDavidOneRegularSet_mul_I_Icc
    ((isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn)
    ((isConnected_Icc zero_le_one).image _ hcont_I.continuousOn)
    (isCompact_Icc.image Complex.continuous_ofReal)
    (isCompact_Icc.image hcont_I)
    h_inter

/-- Positive intended-domain witness for the two-curve majorant theorem on the intersecting
perpendicular segments $[0, 1]$ and $i[0, 1]$ with constant density $1$ (across the corner
singularity at $0$). -/
theorem exists_integrable_majorant_perp_segments :
    ∃ G : ℂ → ℝ,
      MemLp G 2 (curveArcLengthMeasure ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1)) ∧
      Integrable G
        (curveArcLengthMeasure ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1)) ∧
      (∀ w : ℂ, 0 ≤ G w) ∧
      ∀ᵐ w ∂curveArcLengthMeasure ((fun t : ℝ ↦ (t : ℂ) * Complex.I) '' Set.Icc (0 : ℝ) 1),
        ∀ ε : ℝ, 0 < ε →
          ‖truncatedCauchyIntegral (Complex.ofReal '' Set.Icc (0 : ℝ) 1) ε (fun _ ↦ 1) w‖ ≤
            G w := by
  have hcont_I : Continuous (fun t : ℝ ↦ (t : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.mul continuous_const
  have : IsFiniteMeasure (curveArcLengthMeasure (Complex.ofReal '' Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [curveArcLengthMeasure_ofReal_Icc]; exact ENNReal.ofReal_lt_top⟩
  exact exists_integrable_majorant_truncatedCauchyIntegral_of_isAhlforsDavidOneRegularSet
    (isCompact_Icc.image Complex.continuous_ofReal)
    ((isConnected_Icc zero_le_one).image _ Complex.continuous_ofReal.continuousOn)
    isAhlforsDavidOneRegularSet_ofReal_Icc (isCompact_Icc.image hcont_I)
    ((isConnected_Icc zero_le_one).image _ hcont_I.continuousOn)
    isAhlforsDavidOneRegularSet_mul_I_Icc (memLp_const (1 : ℂ))

/-- Disjointness and non-connectedness witness on the two parallel unit segments $[0, 1]$ and
$i + [0, 1]$ in $\mathbb{C}$: both are compact, connected, and $(1, 2)$-Ahlfors–David regular, yet
they are disjoint and their union is disconnected. -/
theorem disjoint_and_not_isConnected_parallel_segments :
    let Γ₁ : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
    let Γ₂ : Set ℂ := (fun t : ℝ ↦ Complex.I + (t : ℂ)) '' Set.Icc (0 : ℝ) 1
    IsAhlforsDavidOneRegularSet 2 Γ₁ ∧ IsAhlforsDavidOneRegularSet 2 Γ₂ ∧
      Disjoint Γ₁ Γ₂ ∧ ¬ IsConnected (Γ₁ ∪ Γ₂) := by
  intro Γ₁ Γ₂
  have hisom : Isometry (fun z : ℂ ↦ Complex.I + z) := isometry_add_left Complex.I
  have hrange : Set.range (fun z : ℂ ↦ Complex.I + z) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨z - Complex.I, by ring⟩
  have himg : ((fun z : ℂ ↦ Complex.I + z) '' Γ₁) = Γ₂ := by
    rw [← Set.image_comp]; rfl
  have h2_reg : IsAhlforsDavidOneRegularSet 2 Γ₂ := by
    rw [← himg, isAhlforsDavidOneRegularSet_iff]
    exact (isAhlforsDavidOneRegularSet_iff.mp
      isAhlforsDavidOneRegularSet_ofReal_Icc).isometry_image hisom (hrange ▸ isClosed_univ)
  have hdisj : Disjoint Γ₁ Γ₂ := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, hxy⟩
    have him := congrArg Complex.im hxy
    simp at him
  refine ⟨isAhlforsDavidOneRegularSet_ofReal_Icc, h2_reg, hdisj, fun hconn ↦ ?_⟩
  have him_conn : IsPreconnected (Complex.im '' (Γ₁ ∪ Γ₂)) :=
    hconn.isPreconnected.image Complex.im Complex.continuous_im.continuousOn
  have h0_mem : (0 : ℝ) ∈ Complex.im '' (Γ₁ ∪ Γ₂) :=
    ⟨0, Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ofReal_zero⟩, Complex.zero_im⟩
  have h1_mem : (1 : ℝ) ∈ Complex.im '' (Γ₁ ∪ Γ₂) :=
    ⟨Complex.I, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩, Complex.I_im⟩
  have hhalf : (1 / 2 : ℝ) ∈ Complex.im '' (Γ₁ ∪ Γ₂) :=
    him_conn.ordConnected.out h0_mem h1_mem ⟨by norm_num, by norm_num⟩
  rcases hhalf with ⟨z, ⟨x, _, rfl⟩ | ⟨y, _, rfl⟩, hz⟩ <;> simp at hz

end Complex

end
