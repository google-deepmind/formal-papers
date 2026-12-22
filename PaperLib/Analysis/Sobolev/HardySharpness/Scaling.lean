module

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Sobolev.Dilation
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Dilation-Scaling Necessity and Critical-Exponent Failure of Hardy's Inequality

This module establishes the scaling necessity and critical-exponent obstructions for the
multidimensional Hardy inequalities: dilation-scaling necessity of the inverse-distance exponent
`α = 1` on `C_c^∞(E \ {0})` for `2 ≤ finrank ℝ E` and `1 ≤ p ≤ ∞`, divergence of the critical
weighted integral `∫⁻_Ω ‖φ / ‖· - x₀‖‖ₑ ^ finrank ℝ E` whenever `φ(x₀) ≠ 0`, and non-existence of
any finite Hardy constant at the critical exponent `p = finrank ℝ E`.

## Main declarations

* `TauCeti.eq_one_of_forall_testFunction_compl_zero_eLpNorm_div_rpow_le`:
  dilation-scaling necessity `α = 1` on `C_c^∞(E \ {0})` for `2 ≤ finrank ℝ E` and `1 ≤ p`.
* `TauCeti.setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top`:
  critical divergence `∫⁻_Ω ‖φ / ‖· - x₀‖‖ₑ ^ n = ∞` when `φ(x₀) ≠ 0` and `x₀ ∈ Ω`.
* `TauCeti.not_exists_forall_testFunction_eLpNorm_div_norm_sub_le_finrank`:
  non-existence of any finite Hardy constant on `C_c^∞(Ω)` at `p = finrank ℝ E`.

## References

* Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials*,
  arXiv:1707.07744 (2017) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal NNReal Topology

/-! ### Dyadic annuli -/

section DyadicAnnulus

private def dyadicAnnulus {E : Type*} [PseudoMetricSpace E] (x₀ : E) (R : ℝ) (k : ℕ) : Set E :=
  ball x₀ (2⁻¹ ^ k * R) \ ball x₀ (2⁻¹ ^ (k + 1) * R)

private theorem measurableSet_dyadicAnnulus {E : Type*} [MeasurableSpace E] [PseudoMetricSpace E]
    [OpensMeasurableSpace E] (x₀ : E) (R : ℝ) (k : ℕ) :
    MeasurableSet (dyadicAnnulus x₀ R k) :=
  measurableSet_ball.diff measurableSet_ball

private theorem pairwiseDisjoint_dyadicAnnulus {E : Type*} [PseudoMetricSpace E] (x₀ : E)
    (R : ℝ) :
    Pairwise (Function.onFun Disjoint (dyadicAnnulus x₀ R)) := by
  intro i j hij; wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
  refine Set.disjoint_left.2 fun x hxi hxj ↦ hxi.2 ?_
  by_cases hR : 0 < R
  · refine Metric.ball_subset_ball ?_ hxj.1
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.succ_le_of_lt hlt)) hR.le
  · have hle : 2⁻¹ ^ j * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hR)
    exact False.elim ((mem_ball.1 hxj.1).not_ge (hle.trans dist_nonneg))

private theorem dyadicAnnulus_subset_ball {E : Type*} [PseudoMetricSpace E] (x₀ : E) (R : ℝ)
    (k : ℕ) :
    dyadicAnnulus x₀ R k ⊆ ball x₀ R := by
  intro x hx; by_cases hR : 0 < R
  · exact Metric.ball_subset_ball
      (mul_le_of_le_one_left hR.le (pow_le_one₀ (by positivity) (by norm_num))) hx.1
  · have hle : 2⁻¹ ^ k * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 hR)
    exact False.elim ((mem_ball.1 hx.1).not_ge (hle.trans dist_nonneg))

end DyadicAnnulus

/-! ### Scaling necessity and critical-exponent failure -/

section Scaling

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem measureReal_dyadicAnnulus (x₀ : E) {R : ℝ} (hR : 0 < R) (k : ℕ) :
    mu.real (dyadicAnnulus x₀ R k) =
      (1 - 2⁻¹ ^ finrank ℝ E) * (2⁻¹ ^ k * R) ^ finrank ℝ E * mu.real (ball 0 1) := by
  set r := 2⁻¹ ^ k * R
  have hr : 0 < r := by positivity
  have hr1 : 0 < 2⁻¹ * r := by positivity
  have hsub : ball x₀ (2⁻¹ * r) ⊆ ball x₀ r := Metric.ball_subset_ball (by linarith)
  have heq_ann : dyadicAnnulus x₀ R k = ball x₀ r \ ball x₀ (2⁻¹ * r) := by
    dsimp [dyadicAnnulus, r]; congr 2; ring
  rw [heq_ann, measureReal_sdiff hsub measurableSet_ball, mu.addHaar_real_ball_of_pos x₀ hr,
      mu.addHaar_real_ball_of_pos x₀ hr1, mul_pow]
  ring

/-- **Dilation-scaling necessity of `α = 1`.** In dimension `2 ≤ finrank ℝ E` with `1 ≤ p ≤ ∞` (in
particular for all `1 ≤ p < ∞`), if `‖φ / ‖·‖^α‖_{Lᵖ(μ)} ≤ C * ‖Dφ‖_{Lᵖ(μ)}` holds for all test
functions `φ` compactly supported in `E \ {0}`, then `α = 1`. -/
theorem eq_one_of_forall_testFunction_compl_zero_eLpNorm_div_rpow_le (hn : 2 ≤ finrank ℝ E)
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) {α : ℝ}
    (hH : ∃ C : ℝ≥0, ∀ φ : 𝓓((⟨{(0 : E)}ᶜ, isOpen_compl_singleton⟩ : Opens E), ℝ),
      eLpNorm (fun x ↦ (φ : E → ℝ) x / ‖x‖ ^ α) p mu ≤
        C * eLpNorm (fderiv ℝ (φ : E → ℝ)) p mu) :
    α = 1 := by
  obtain ⟨C, hC⟩ := hH
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let x₁ : E := (2 / ‖v‖) • v
  have hx₁ : ‖x₁‖ = 2 := by simp [x₁, norm_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  let χ : ContDiffBump x₁ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hsupp_ball : tsupport (χ : E → ℝ) ⊆ ({(0 : E)}ᶜ : Set E) := by
    rw [χ.tsupport_eq]; intro x hx h0; have hrOut : χ.rOut = 1 := rfl
    rw [mem_singleton_iff.1 h0, mem_closedBall, dist_zero_left, hx₁, hrOut] at hx; linarith
  let φ₀ : 𝓓((⟨{(0 : E)}ᶜ, isOpen_compl_singleton⟩ : Opens E), ℝ) :=
    ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp_ball⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  set f₀ : E → ℝ := fun x ↦ (φ₀ : E → ℝ) x / ‖x‖ ^ α
  have hf₀_cont : Continuous f₀ := by
    refine continuous_iff_continuousAt.2 fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx
      have hnear : f₀ =ᶠ[𝓝 0] 0 := by
        filter_upwards
          [isOpen_compl_iff.2 (isClosed_tsupport (χ : E → ℝ)) |>.mem_nhds fun hm ↦
            hsupp_ball hm rfl] with y hy
        simp [f₀, φ₀, image_eq_zero_of_notMem_tsupport hy]
      exact hnear.continuousAt
    · exact φ₀.continuous.continuousAt.div
        (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.2 hx)))
        (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) α).ne'
  have hf₀_supp : HasCompactSupport f₀ :=
    .of_support_subset_isCompact χ.hasCompactSupport fun x hx ↦
      subset_tsupport _ fun h0 ↦ hx (by simp [f₀, φ₀, h0])
  have hI0_lt : eLpNorm f₀ p mu < ∞ :=
    (hf₀_cont.memLp_of_hasCompactSupport hf₀_supp).eLpNorm_lt_top
  have hI0_pos : 0 < eLpNorm f₀ p mu := by
    refine pos_iff_ne_zero.2 fun h0_lp ↦ ?_
    have hae0 := (eLpNorm_eq_zero_iff (μ := mu) hp0).1 h0_lp
    have hf₀_x1 : f₀ x₁ ≠ 0 := by
      have hχ1 : (φ₀ : E → ℝ) x₁ = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
      have hx₁_pow : 0 < ‖x₁‖ ^ α := Real.rpow_pos_of_pos (by linarith) α
      simp [f₀, hχ1, hx₁_pow.ne']
    have hopen : IsOpen {x : E | f₀ x ≠ 0} := isOpen_ne_fun hf₀_cont continuous_const
    exact (hopen.measure_pos mu ⟨x₁, hf₀_x1⟩).ne' (ae_iff.1 hae0)
  have hD_lt : eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu < ∞ :=
    (((φ₀.contDiff.of_le (by simp)).continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (χ.hasCompactSupport.fderiv ℝ)).eLpNorm_lt_top
  set a : ℝ := (eLpNorm f₀ p mu).toReal
  set b : ℝ := ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu).toReal
  have ha_pos : 0 < a := ENNReal.toReal_pos hI0_pos.ne' hI0_lt.ne
  have hscale (r : ℝ) (hr : 0 < r) : r ^ (1 - α) * a ≤ b := by
    let φ_r : 𝓓((⟨{(0 : E)}ᶜ, isOpen_compl_singleton⟩ : Opens E), ℝ) :=
      ⟨fun x ↦ (φ₀ : E → ℝ) (r⁻¹ • x), φ₀.contDiff.comp (contDiff_const_smul r⁻¹),
        φ₀.hasCompactSupport.comp_smul (inv_ne_zero hr.ne'),
        by
          have hsub : Function.support (fun x ↦ (φ₀ : E → ℝ) (r⁻¹ • x)) ⊆
              (fun x ↦ r • x) '' tsupport (φ₀ : E → ℝ) := by
            rintro x hx; exact ⟨r⁻¹ • x, subset_tsupport _ hx, smul_inv_smul₀ hr.ne' x⟩
          have hclosed : IsClosed ((fun x : E ↦ r • x) '' tsupport (φ₀ : E → ℝ)) :=
            (Homeomorph.smulOfNeZero r hr.ne').isClosedMap _ (isClosed_tsupport _)
          intro x hx h0; obtain ⟨y, hy, hyx⟩ := closure_minimal hsub hclosed hx
          have hry0 : r • y = 0 := by simpa [mem_singleton_iff.1 h0] using hyx
          exact φ₀.tsupport_subset hy ((smul_eq_zero.1 hry0).resolve_left hr.ne')⟩
    have hlhs : eLpNorm (fun x ↦ (φ_r : E → ℝ) x / ‖x‖ ^ α) p mu =
        ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - α)) * eLpNorm f₀ p mu := by
      have hcongr : (fun x : E ↦ (φ_r : E → ℝ) x / ‖x‖ ^ α) =ᵐ[mu]
          (r ^ (-α)) • fun x ↦ f₀ (r⁻¹ • x) := by
        filter_upwards [show ∀ᵐ x ∂mu, x ≠ (0 : E) by rw [ae_iff]; simp [measure_singleton]]
          with x hx
        have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
        change (φ₀ : E → ℝ) (r⁻¹ • x) / ‖x‖ ^ α =
          r ^ (-α) * ((φ₀ : E → ℝ) (r⁻¹ • x) / ‖r⁻¹ • x‖ ^ α)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
          Real.mul_rpow (inv_nonneg.2 hr.le) hx_pos.le, Real.inv_rpow hr.le]
        have hrp : 0 < r ^ α := Real.rpow_pos_of_pos hr α
        rw [Real.rpow_neg hr.le]; field_simp [hrp.ne', (Real.rpow_pos_of_pos hx_pos α).ne']
      rw [eLpNorm_congr_ae hcongr, eLpNorm_const_smul, mu.eLpNorm_comp_inv_smul f₀ hr.ne' p,
        ← mul_assoc]
      congr 1
      rw [abs_of_pos hr, Real.eNorm_eq_ofReal (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr]
      congr 2; ring
    have hrhs : eLpNorm (fderiv ℝ (φ_r : E → ℝ)) p mu =
        ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) *
          eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu := by
      have hcoe_r : (φ_r : E → ℝ) = fun y ↦ (φ₀ : E → ℝ) (r⁻¹ • y) := rfl
      rw [hcoe_r, mu.eLpNorm_fderiv_comp_inv_smul (φ₀ : E → ℝ) hr.ne' p, abs_of_pos hr]
    have hineq := hC φ_r
    rw [hlhs, hrhs] at hineq
    have hfin_r : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) *
        ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hD_lt.ne)
    have hineq' : ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - α)) * eLpNorm f₀ p mu ≤
        ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) *
          ((C : ℝ≥0∞) * eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu) := by
      calc _ ≤ (C : ℝ≥0∞) * (ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) / p.toReal - 1)) *
            eLpNorm (fderiv ℝ (φ₀ : E → ℝ)) p mu) := hineq
        _ = _ := by rw [← mul_assoc, mul_comm (C : ℝ≥0∞), mul_assoc]
    have hreal := ENNReal.toReal_mono hfin_r hineq'
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at hreal
    have hpow_pos : 0 < r ^ ((finrank ℝ E : ℝ) / p.toReal - 1) := Real.rpow_pos_of_pos hr _
    have hfactor : r ^ ((finrank ℝ E : ℝ) / p.toReal - α) =
        r ^ ((finrank ℝ E : ℝ) / p.toReal - 1) * r ^ (1 - α) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    rw [hfactor, mul_assoc] at hreal; exact le_of_mul_le_mul_left hreal hpow_pos
  by_contra hne
  have hexists_big (β : ℝ) (hβ : 0 < β) : ∃ s : ℝ, 0 < s ∧ b < s ^ β * a := by
    have htend : Tendsto (fun s : ℝ ↦ s ^ β * a) atTop atTop :=
      (tendsto_rpow_atTop hβ).atTop_mul_const ha_pos
    exact ((eventually_gt_atTop (0 : ℝ)).and (htend.eventually_gt_atTop b)).exists
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨r, hr, hbig⟩ := hexists_big (1 - α) (sub_pos.2 hlt)
    linarith [hscale r hr]
  · obtain ⟨s, hs, hbig⟩ := hexists_big (α - 1) (sub_pos.2 hgt)
    have hinv := hscale s⁻¹ (inv_pos.2 hs)
    have hpow_eq : (s⁻¹) ^ (1 - α) = s ^ (α - 1) := by
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; congr 1; ring
    rw [hpow_eq] at hinv; linarith

/-- **Critical failure at `p = finrank ℝ E` (divergence of the weighted integral).** In dimension
`1 ≤ finrank ℝ E`, if `x₀ ∈ Ω` and `φ ∈ C_c^∞(Ω)` satisfies `φ x₀ ≠ 0`, then
`∫⁻ x in Ω, ‖φ x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂μ = ∞`. -/
theorem setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top {Omega : Opens E} (hn : 1 ≤ finrank ℝ E)
    {x₀ : E} (hx₀ : x₀ ∈ Omega) (φ : 𝓓(Omega, ℝ)) (hφ0 : (φ : E → ℝ) x₀ ≠ 0) :
    ∫⁻ x in Omega, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu = ∞ := by
  have hnpos : 0 < finrank ℝ E := by omega
  have h_nontriv : Nontrivial E := Module.nontrivial_of_finrank_pos hnpos
  set η := |(φ : E → ℝ) x₀| / 2; have hη : 0 < η := div_pos (abs_pos.2 hφ0) zero_lt_two
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 (φ.continuous.abs.continuousAt (x := x₀)) η hη
  set R := min r₁ r₂; have hR : 0 < R := lt_min hr₁ hr₂
  have hR_sub : ball x₀ R ⊆ Omega := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  have hφ_ge {x : E} (hx : x ∈ ball x₀ R) : η ≤ |(φ : E → ℝ) x| := by
    have hd := hball₂ (Metric.ball_subset_ball (min_le_right _ _) hx)
    rw [Real.dist_eq] at hd; have hlt := (abs_sub_lt_iff.1 hd).2
    have h2 : |(φ : E → ℝ) x₀| - η = η := by dsimp [η]; ring
    linarith
  set c_real : ℝ := η ^ finrank ℝ E * (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1)
  have hc_real_pos : 0 < c_real := by
    refine mul_pos (mul_pos (pow_pos hη _) ?_) ?_
    · have hlt : (2⁻¹ : ℝ) ^ finrank ℝ E < 1 :=
        pow_lt_one₀ (by positivity) (by norm_num) (by omega)
      linarith
    · exact ENNReal.toReal_pos (measure_ball_pos mu (0 : E) zero_lt_one).ne'
        measure_ball_lt_top.ne
  set c : ℝ≥0∞ := ENNReal.ofReal c_real
  have hA_ge (k : ℕ) :
      c ≤ ∫⁻ x in dyadicAnnulus x₀ R k, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu := by
    have hpt {x : E} (hx : x ∈ dyadicAnnulus x₀ R k) :
        ENNReal.ofReal ((η / (2⁻¹ ^ k * R)) ^ finrank ℝ E) ≤
          ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E := by
      have hx_in : x ∈ ball x₀ R := dyadicAnnulus_subset_ball x₀ R k hx
      have hx_lt : ‖x - x₀‖ < 2⁻¹ ^ k * R := by simpa [dist_eq_norm] using hx.1
      have hx_ge : 2⁻¹ ^ (k + 1) * R ≤ ‖x - x₀‖ := by
        have hnot : ¬ dist x x₀ < 2⁻¹ ^ (k + 1) * R := by simpa [mem_ball] using hx.2
        simpa [dist_eq_norm] using not_lt.1 hnot
      have hx_pos : 0 < ‖x - x₀‖ := lt_of_lt_of_le (by positivity) hx_ge
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [abs_div, abs_of_pos hx_pos]
      exact div_le_div₀ (abs_nonneg _) (hφ_ge hx_in) hx_pos hx_lt.le
    calc c = ENNReal.ofReal ((η / (2⁻¹ ^ k * R)) ^ finrank ℝ E) * mu (dyadicAnnulus x₀ R k) := by
          have hfin : mu (dyadicAnnulus x₀ R k) ≠ ∞ :=
            ((measure_mono (dyadicAnnulus_subset_ball x₀ R k)).trans_lt measure_ball_lt_top).ne
          rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def,
            measureReal_dyadicAnnulus x₀ hR k, ← ENNReal.ofReal_mul (by positivity)]
          have hc_eq : c = ENNReal.ofReal c_real := rfl
          rw [hc_eq]; congr 1
          have hrk_ne : (2⁻¹ ^ k * R) ^ finrank ℝ E ≠ 0 := pow_ne_zero _ (by positivity)
          have hc_def :
              c_real = η ^ finrank ℝ E * (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1) := rfl
          rw [hc_def]
          calc η ^ finrank ℝ E * (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1)
              = (η ^ finrank ℝ E / (2⁻¹ ^ k * R) ^ finrank ℝ E * (2⁻¹ ^ k * R) ^ finrank ℝ E) *
                  (1 - 2⁻¹ ^ finrank ℝ E) * mu.real (ball 0 1) := by
                rw [div_mul_cancel₀ _ hrk_ne]
            _ = (η / (2⁻¹ ^ k * R)) ^ finrank ℝ E *
                  ((1 - 2⁻¹ ^ finrank ℝ E) * (2⁻¹ ^ k * R) ^ finrank ℝ E * mu.real (ball 0 1)) := by
                rw [div_pow (a := η)]; ring
      _ = ∫⁻ _ in dyadicAnnulus x₀ R k,
            ENNReal.ofReal ((η / (2⁻¹ ^ k * R)) ^ finrank ℝ E) ∂mu := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in dyadicAnnulus x₀ R k, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu :=
          setLIntegral_mono' (measurableSet_dyadicAnnulus x₀ R k) fun x hx ↦ hpt hx
  have hle_N (N : ℕ) :
      (N : ℝ≥0∞) * c ≤ ∫⁻ x in Omega, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu := by
    have hsub_u : (⋃ k ∈ Finset.range N, dyadicAnnulus x₀ R k) ⊆ Omega :=
      iUnion₂_subset fun k _ ↦ (dyadicAnnulus_subset_ball x₀ R k).trans hR_sub
    calc (N : ℝ≥0∞) * c = ∑ _ ∈ Finset.range N, c := by simp
      _ ≤ ∑ k ∈ Finset.range N,
            ∫⁻ x in dyadicAnnulus x₀ R k, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu :=
          Finset.sum_le_sum fun k _ ↦ hA_ge k
      _ = ∫⁻ x in ⋃ k ∈ Finset.range N, dyadicAnnulus x₀ R k,
            ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu := by
          rw [lintegral_biUnion_finset ((pairwiseDisjoint_dyadicAnnulus x₀ R).set_pairwise _)
            fun k _ ↦ measurableSet_dyadicAnnulus x₀ R k]
      _ ≤ ∫⁻ x in Omega, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu :=
          lintegral_mono_set hsub_u
  by_contra hne_top
  set L := (∫⁻ x in Omega, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ finrank ℝ E ∂mu).toReal
  obtain ⟨N, hN⟩ := exists_nat_gt (L / c_real)
  have hN_le := ENNReal.toReal_mono hne_top (hle_N N)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc_real_pos.le] at hN_le
  have hgt : L < (N : ℝ) * c_real := (div_lt_iff₀ hc_real_pos).1 hN
  linarith

/-- **Critical failure at `p = finrank ℝ E` (no finite Hardy constant).** When `1 ≤ finrank ℝ E`
and `x₀ ∈ Ω`, no finite constant `C ≥ 0` satisfies `‖φ / ‖· - x₀‖‖_{Lⁿ(Ω, μ)} ≤ C * ‖Dφ‖_{Lⁿ(Ω,
μ)}` for all `φ ∈ C_c^∞(Ω)`. -/
theorem not_exists_forall_testFunction_eLpNorm_div_norm_sub_le_finrank {Omega : Opens E}
    (hn : 1 ≤ finrank ℝ E) {x₀ : E} (hx₀ : x₀ ∈ Omega) :
    ¬ ∃ C : ℝ≥0, ∀ φ : 𝓓(Omega, ℝ),
      eLpNorm (fun x ↦ (φ : E → ℝ) x / ‖x - x₀‖) (finrank ℝ E) (mu.restrict Omega) ≤
        C * eLpNorm (fderiv ℝ (φ : E → ℝ)) (finrank ℝ E) (mu.restrict Omega) := by
  rintro ⟨C, hC⟩; obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let χ : ContDiffBump x₀ := ⟨R / 3, R / 2, by linarith, by linarith⟩
  have hsupp : tsupport (χ : E → ℝ) ⊆ Omega := by
    rw [χ.tsupport_eq]; have hrout : χ.rOut = R / 2 := rfl; rw [hrout]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hball
  let φ : 𝓓(Omega, ℝ) := ⟨χ, χ.contDiff, χ.hasCompactSupport, hsupp⟩
  have hφ0 : (φ : E → ℝ) x₀ ≠ 0 := by
    change (χ : E → ℝ) x₀ ≠ 0; rw [χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)]
    exact one_ne_zero
  have hdiv := setLIntegral_enorm_div_norm_sub_pow_finrank_eq_top (mu := mu) hn hx₀ φ hφ0
  have hp0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hp_top : (finrank ℝ E : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top _
  have hmeas : AEStronglyMeasurable (fun x ↦ (φ : E → ℝ) x / ‖x - x₀‖) (mu.restrict Omega) :=
    (φ.aestronglyMeasurable.mul
      (((measurable_id.sub measurable_const).norm).inv.aestronglyMeasurable)).congr
      (Eventually.of_forall fun x ↦ (div_eq_mul_inv _ _).symm)
  have hlhs_top : eLpNorm (fun x ↦ (φ : E → ℝ) x / ‖x - x₀‖) (finrank ℝ E)
      (mu.restrict Omega) = ∞ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hmeas, ENNReal.toReal_natCast]
    have hpow : (∫⁻ x in Omega, ‖(φ : E → ℝ) x / ‖x - x₀‖‖ₑ ^ (finrank ℝ E : ℝ) ∂mu) = ∞ := by
      simpa [ENNReal.rpow_natCast] using hdiv
    rw [hpow, ENNReal.top_rpow_of_pos (one_div_pos.2 (Nat.cast_pos.2 (by omega)))]
  have hrhs_lt : (C : ℝ≥0∞) *
      eLpNorm (fderiv ℝ (φ : E → ℝ)) (finrank ℝ E) (mu.restrict Omega) < ∞ := by
    refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
    exact ((((φ.contDiff.of_le (by simp)).continuous_fderiv
      one_ne_zero).memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv ℝ)).mono_measure
      Measure.restrict_le_self).eLpNorm_lt_top
  exact hrhs_lt.ne (top_unique (hlhs_top ▸ hC φ))

end Scaling

end TauCeti
