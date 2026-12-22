module

public import PaperLib.Analysis.PDE.DiagonalHyperbolic.CoefficientBounds
public import PaperLib.Analysis.PDE.DiagonalHyperbolic.Defs

import PaperLib.Analysis.PDE.DiagonalHyperbolic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Quantitative Courant–Lax Local `C^1_b` Existence for Diagonal Hyperbolic PDEs

Quantitative local-in-time `C^1_b` existence on explicit Courant–Lax time steps for `n × n`
diagonal quasilinear hyperbolic systems
`∂_t u_i(t, x) + λ_i(t, x, u(t, x)) ∂_x u_i(t, x) = g_i(t, x, u(t, x))` (`i : Fin n`), proved
under standard Lean axioms.

## Main declarations

- `DiagonalHyperbolic.courantLaxStep`, `DiagonalHyperbolic.courantLaxStep_pos`,
  `DiagonalHyperbolic.courantLaxStep_le_horizon`,
  `DiagonalHyperbolic.exists_isCompactlyEnclosedDiagSolOn`: quantitative Courant–Lax local `C^1_b`
  existence with explicit state-enclosure and spatial-derivative bounds.

## References

* Yuusuke Sugiyama, *Global existence and Blow-up for the 1D damped compressible Euler equations
  with time and space dependent perturbation*, arXiv:2212.11072 (2022) (source licensed under
  CC0 1.0).
-/

public section
noncomputable section
namespace DiagonalHyperbolic

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Interval NNReal Topology

/-! ### Quantitative Courant–Lax Local `C^1_b` Existence -/

/-- Explicit positive Courant–Lax time step for local `C^1_b` existence on `[t₀, t₀ + δ]`. -/
def courantLaxStep (ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) : ℝ :=
  min horizon (min ((ρ / 2) / (B₀ * Mlam + Mg + 1))
    (min (Real.log 2 / (Llam_x + Llam_w * (2 * B₀ + 1) + 1))
      (min (1 / (2 * (Lg_x + Lg_w * (2 * B₀ + 1)) + 1))
        ((1 / 2) / ((2 * B₀ + 1) * Llam_w + 2 * Lg_w + 1)))))

/-- Defining equation for `courantLaxStep`. -/
theorem courantLaxStep_def (ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) :
    courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w =
      min horizon (min ((ρ / 2) / (B₀ * Mlam + Mg + 1))
        (min (Real.log 2 / (Llam_x + Llam_w * (2 * B₀ + 1) + 1))
          (min (1 / (2 * (Lg_x + Lg_w * (2 * B₀ + 1)) + 1))
            ((1 / 2) / ((2 * B₀ + 1) * Llam_w + 2 * Lg_w + 1))))) := by rfl

/-- `courantLaxStep` never exceeds `horizon`. -/
theorem courantLaxStep_le_horizon (ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) :
    courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w ≤ horizon := min_le_left _ _

/-- Strict positivity of `courantLaxStep` under positive `ρ`, positive `horizon`, and nonnegative
constants. -/
theorem courantLaxStep_pos {ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hρ : 0 < ρ) (hhor : 0 < horizon) (hB₀ : 0 ≤ B₀) (hMlam : 0 ≤ Mlam)
    (hLlam_x : 0 ≤ Llam_x) (hLlam_w : 0 ≤ Llam_w) (hMg : 0 ≤ Mg) (hLg_x : 0 ≤ Lg_x)
    (hLg_w : 0 ≤ Lg_w) : 0 < courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [courantLaxStep_def]; refine lt_min hhor (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_))) <;> positivity

section CourantLaxHelpers
private lemma mul_courantLaxStep_le {a δ b : ℝ} (ha : 0 ≤ a) (hδb : δ ≤ b / (a + 1)) (hb : 0 ≤ b) :
    a * δ ≤ b := by
  have hden : 0 < a + 1 := by positivity
  have h1 : (a + 1) * δ ≤ b := by
    have := mul_le_mul_of_nonneg_left hδb hden.le; rwa [mul_div_cancel₀ _ hden.ne'] at this
  rcases le_or_gt 0 δ with hδ0 | hδ0; · nlinarith
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hδ0.le]

private lemma mul_courantLaxStep_enclosure {ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hρ : 0 < ρ) (hB₀ : 0 ≤ B₀) (hMlam : 0 ≤ Mlam) (hMg : 0 ≤ Mg) :
    (B₀ * Mlam + Mg) * courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w ≤ ρ / 2 :=
  mul_courantLaxStep_le (by positivity) ((min_le_right _ _).trans (min_le_left _ _))
    (half_pos hρ).le

private lemma mul_courantLaxStep_speed {ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hB₀ : 0 ≤ B₀) (hLlam_x : 0 ≤ Llam_x) (hLlam_w : 0 ≤ Llam_w) :
    (Llam_x + Llam_w * (2 * B₀ + 1)) *
      courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w ≤ Real.log 2 :=
  mul_courantLaxStep_le (by positivity)
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    (Real.log_pos (by norm_num)).le

private lemma mul_courantLaxStep_source {ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hB₀ : 0 ≤ B₀) (hLg_x : 0 ≤ Lg_x) (hLg_w : 0 ≤ Lg_w) :
    2 * (Lg_x + Lg_w * (2 * B₀ + 1)) *
      courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w ≤ 1 :=
  mul_courantLaxStep_le (by positivity)
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) zero_le_one

private lemma mul_courantLaxStep_contract {ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hB₀ : 0 ≤ B₀) (hLlam_w : 0 ≤ Llam_w) (hLg_w : 0 ≤ Lg_w) :
    ((2 * B₀ + 1) * Llam_w + 2 * Lg_w) *
      courantLaxStep ρ horizon B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w ≤ 1 / 2 :=
  mul_courantLaxStep_le (by positivity)
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))) (by norm_num)

private lemma abs_exp_sub_exp_le_of_le {a b M : ℝ} (ha : a ≤ M) (hb : b ≤ M) :
    |Real.exp a - Real.exp b| ≤ Real.exp M * |a - b| := by
  simpa only [Real.norm_eq_abs] using (convex_Iic M).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (Real.hasDerivAt_exp z).hasDerivWithinAt)
    (fun z hz ↦ by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]; exact Real.exp_le_exp.mpr hz)
    hb ha

private lemma gronwallBound_zero_le_mul_exp {K ε r : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) (hr : 0 ≤ r) :
    gronwallBound 0 K ε r ≤ ε * r * Real.exp (K * r) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    rw [gronwallBound_of_K_ne_0 hK0]; simp only [zero_mul, zero_add]
    have hexp : Real.exp (K * r) - 1 ≤ K * r * Real.exp (K * r) := by
      have h := abs_exp_sub_exp_le_of_le (a := K * r) (b := 0) (M := K * r) le_rfl (by positivity)
      rw [Real.exp_zero, abs_of_nonneg (by linarith [Real.one_le_exp (mul_nonneg hK hr)]),
        sub_zero, abs_of_nonneg (mul_nonneg hK hr)] at h; linarith
    calc ε / K * (Real.exp (K * r) - 1) ≤ ε / K * (K * r * Real.exp (K * r)) :=
          mul_le_mul_of_nonneg_left hexp (div_nonneg hε hK)
      _ = ε * r * Real.exp (K * r) := by field_simp

private lemma abs_nonautFlow_sub_init_le {F : ℝ → ℝ → ℝ} {a b K M t τ : ℝ}
    (ht : t ∈ Icc a b) (hτ : τ ∈ Icc a b) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, ‖F s y₁ - F s y₂‖ ≤ K * ‖y₁ - y₂‖)
    (hF_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |F s y| ≤ M) (x : ℝ) :
    |ODE.nonautFlow F a b t x τ - x| ≤ M * |τ - t| := by
  rw [ODE.nonautFlow_eq_integral ht hF_cont hF_lip x hτ, add_sub_cancel_left, ← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
    simpa only [Real.norm_eq_abs] using hF_bound σ (uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hσ)) _

private lemma tendsto_of_le_half_add {d e : ℕ → ℝ} (hd_nn : ∀ k, 0 ≤ d k)
    (hstep : ∀ k, d (k + 1) ≤ (1 / 2) * d k + e k) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at he ⊢; intro ε hε
  obtain ⟨N, hN⟩ := he (ε / 4) (by positivity)
  have hrec (m : ℕ) : d (N + m) ≤ (1 / 2 : ℝ) ^ m * d N + ε / 2 := by
    induction m with
    | zero => simp [le_add_of_nonneg_right (half_pos hε).le]
    | succ m ih =>
      have heNm : e (N + m) ≤ ε / 4 := by
        have hlt := hN (N + m) (Nat.le_add_right N m)
        rw [Real.dist_eq, sub_zero] at hlt; exact (le_abs_self _).trans hlt.le
      calc d (N + (m + 1)) = d ((N + m) + 1) := by ring_nf
        _ ≤ (1 / 2) * d (N + m) + e (N + m) := hstep (N + m)
        _ ≤ (1 / 2) * ((1 / 2 : ℝ) ^ m * d N + ε / 2) + ε / 4 := by linarith
        _ = (1 / 2 : ℝ) ^ (m + 1) * d N + ε / 2 := by ring
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m * d N) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (d N)
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (half_pos hε)
  refine ⟨N + M, fun k hk ↦ ?_⟩; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hlt := hM (M + m) (Nat.le_add_right M m)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (hd_nn N))] at hlt
  rw [Real.dist_eq, sub_zero, show N + M + m = N + (M + m) by omega, abs_of_nonneg (hd_nn _)]
  linarith [hrec (M + m)]

private lemma continuousOn_nonautFlow_joint {F : ℝ → ℝ → ℝ} {a b K M : ℝ}
    (hK : 0 ≤ K) (hF_cont : ContinuousOn (uncurry F) (Icc a b ×ˢ univ))
    (hF_lip : ∀ s ∈ Icc a b, ∀ y₁ y₂ : ℝ, ‖F s y₁ - F s y₂‖ ≤ K * ‖y₁ - y₂‖)
    (hF_bound : ∀ s ∈ Icc a b, ∀ y : ℝ, |F s y| ≤ M) (hM : 0 ≤ M) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ ODE.nonautFlow F a b q.1 q.2.1 q.2.2)
      (Icc a b ×ˢ (univ : Set ℝ) ×ˢ Icc a b) := by
  have hlip (q₁ q₂ : ℝ × ℝ × ℝ) (hq₁ : q₁ ∈ Icc a b ×ˢ (univ : Set ℝ) ×ˢ Icc a b)
      (hq₂ : q₂ ∈ Icc a b ×ˢ (univ : Set ℝ) ×ˢ Icc a b) :
      dist (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₁.2.2) (ODE.nonautFlow F a b q₂.1 q₂.2.1 q₂.2.2) ≤
        (M + Real.exp (K * (b - a)) * (M + 1)) * dist q₁ q₂ := by
    have hd1 : |q₁.1 - q₂.1| ≤ dist q₁ q₂ := by simp [Prod.dist_eq, Real.dist_eq]
    have hd2 : |q₁.2.1 - q₂.2.1| ≤ dist q₁ q₂ :=
      (le_max_left (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans (le_max_right _ _)
    have hd3 : |q₁.2.2 - q₂.2.2| ≤ dist q₁ q₂ :=
      (le_max_right (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans (le_max_right _ _)
    have htime : dist (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₁.2.2)
        (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₂.2.2) ≤ M * |q₁.2.2 - q₂.2.2| := by
      rw [Real.dist_eq, ODE.nonautFlow_eq_integral hq₁.1 hF_cont hF_lip q₁.2.1 hq₁.2.2,
        ODE.nonautFlow_eq_integral hq₁.1 hF_cont hF_lip q₁.2.1 hq₂.2.2, add_sub_add_left_eq_sub]
      have hc : ContinuousOn (fun σ ↦ F σ (ODE.nonautFlow F a b q₁.1 q₁.2.1 σ)) (Icc a b) :=
        hF_cont.comp (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow hq₁.1 hF_cont hF_lip _))
          fun σ hσ ↦ ⟨hσ, mem_univ _⟩
      have hsub : (∫ σ in q₁.1..q₁.2.2, F σ (ODE.nonautFlow F a b q₁.1 q₁.2.1 σ)) -
          (∫ σ in q₁.1..q₂.2.2, F σ (ODE.nonautFlow F a b q₁.1 q₁.2.1 σ)) =
          ∫ σ in q₂.2.2..q₁.2.2, F σ (ODE.nonautFlow F a b q₁.1 q₁.2.1 σ) := by
        linarith [integral_add_adjacent_intervals (μ := volume)
          (hc.mono (uIcc_subset_Icc hq₁.1 hq₂.2.2)).intervalIntegrable
          (hc.mono (uIcc_subset_Icc hq₂.2.2 hq₁.2.2)).intervalIntegrable]
      rw [hsub, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
        simpa only [Real.norm_eq_abs] using
          hF_bound σ (uIcc_subset_Icc hq₂.2.2 hq₁.2.2 (uIoc_subset_uIcc hσ)) _
    have hshift : dist (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₂.2.2)
        (ODE.nonautFlow F a b q₂.1 q₂.2.1 q₂.2.2) ≤
        (M * |q₁.1 - q₂.1| + |q₁.2.1 - q₂.2.1|) * Real.exp (K * (b - a)) := by
      rw [← ODE.nonautFlow_comp hq₁.1 hq₂.1 hq₂.2.2 hF_cont hF_lip q₁.2.1]
      refine (ODE.dist_nonautFlow_self_le hq₂.1 hq₂.2.2 hF_cont hF_lip _ _).trans ?_
      have hd_init : dist (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₂.1) q₂.2.1 ≤
          M * |q₁.1 - q₂.1| + |q₁.2.1 - q₂.2.1| := by
        rw [abs_sub_comm q₁.1 q₂.1]
        exact (dist_triangle _ q₁.2.1 _).trans (add_le_add
          (by simpa only [Real.dist_eq] using
            abs_nonautFlow_sub_init_le hq₁.1 hq₂.1 hF_cont hF_lip hF_bound q₁.2.1)
          (by rw [Real.dist_eq]))
      exact mul_le_mul hd_init (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hq₂.2.2.1, hq₂.1.2], by linarith [hq₂.2.2.2, hq₂.1.1]⟩) hK))
        (Real.exp_pos _).le (by positivity)
    have hE := (Real.exp_pos (K * (b - a))).le
    calc dist (ODE.nonautFlow F a b q₁.1 q₁.2.1 q₁.2.2) (ODE.nonautFlow F a b q₂.1 q₂.2.1 q₂.2.2)
      _ ≤ M * |q₁.2.2 - q₂.2.2| +
          (M * |q₁.1 - q₂.1| + |q₁.2.1 - q₂.2.1|) * Real.exp (K * (b - a)) :=
          (dist_triangle _ _ _).trans (add_le_add htime hshift)
      _ ≤ M * dist q₁ q₂ + (M * dist q₁ q₂ + dist q₁ q₂) * Real.exp (K * (b - a)) :=
          add_le_add (mul_le_mul_of_nonneg_left hd3 hM)
            (mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hd1 hM) hd2) hE)
      _ = (M + Real.exp (K * (b - a)) * (M + 1)) * dist q₁ q₂ := by ring
  rw [continuousOn_iff_continuous_domRestrict]
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (M + Real.exp (K * (b - a)) * (M + 1)))
    fun q₁ q₂ ↦ ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity)]; exact hlip q₁.val q₂.val q₁.property q₂.property

private lemma continuousOn_slab_integral_var {X : Type*} [PseudoMetricSpace X]
    {S : Set X} {a b : X → ℝ} {H : X → ℝ → ℝ} {t₀ t₁ B : ℝ}
    (ha_cont : ContinuousOn a S) (hb_cont : ContinuousOn b S)
    (ha_mem : ∀ x ∈ S, a x ∈ Icc t₀ t₁) (hb_mem : ∀ x ∈ S, b x ∈ Icc t₀ t₁) (hB : 0 ≤ B)
    (hH_cont : ContinuousOn (fun q : X × ℝ ↦ H q.1 q.2) (S ×ˢ Icc t₀ t₁))
    (hH_bound : ∀ x ∈ S, ∀ τ ∈ Icc t₀ t₁, |H x τ| ≤ B)
    (hloc : ∀ x₀ ∈ S, ∃ V ∈ 𝓝[S] x₀, IsCompact V ∧ V ⊆ S) :
    ContinuousOn (fun x : X ↦ ∫ τ in a x..b x, H x τ) S := by
  intro x₀ hx₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨V, hV_nhds, hV_comp, hV_sub⟩ := hloc x₀ hx₀
  have hslice_cont (x : X) (hx : x ∈ S) : ContinuousOn (H x) (Icc t₀ t₁) :=
    hH_cont.comp (continuousOn_const.prodMk continuousOn_id) fun τ hτ ↦ ⟨hx, hτ⟩
  have hlen_pos : 0 < t₁ - t₀ + 1 := by have ha₀ := ha_mem x₀ hx₀; linarith [ha₀.1, ha₀.2]
  obtain ⟨η₁, hη₁, hη₁_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((hV_comp.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (hH_cont.mono (prod_mono_left hV_sub))) (ε / (3 * (t₁ - t₀ + 1))) (div_pos hε (by positivity))
  obtain ⟨η_V, hη_V, hball_V⟩ := Metric.mem_nhdsWithin_iff.mp hV_nhds
  obtain ⟨η_a, hη_a, h_acont⟩ := Metric.continuousWithinAt_iff.mp (ha_cont x₀ hx₀)
    (ε / (3 * (B + 1))) (div_pos hε (by positivity))
  obtain ⟨η_b, hη_b, h_bcont⟩ := Metric.continuousWithinAt_iff.mp (hb_cont x₀ hx₀)
    (ε / (3 * (B + 1))) (div_pos hε (by positivity))
  refine ⟨min η_V (min η₁ (min η_a η_b)), lt_min hη_V (lt_min hη₁ (lt_min hη_a hη_b)),
    fun x hx hd ↦ ?_⟩
  have hxV : x ∈ V := hball_V ⟨Metric.mem_ball.mpr (hd.trans_le (min_le_left _ _)), hx⟩
  have hx₀V : x₀ ∈ V := hball_V ⟨Metric.mem_ball_self hη_V, hx₀⟩
  have hsplit : (∫ τ in a x..b x, H x τ) - (∫ τ in a x₀..b x₀, H x₀ τ) =
      (∫ τ in a x..a x₀, H x τ) + (∫ τ in b x₀..b x, H x τ) +
        ∫ τ in a x₀..b x₀, (H x τ - H x₀ τ) := by
    have h1 := integral_add_adjacent_intervals (μ := volume)
      ((hslice_cont x hx).mono (uIcc_subset_Icc (ha_mem x hx) (ha_mem x₀ hx₀))).intervalIntegrable
      ((hslice_cont x hx).mono (uIcc_subset_Icc (ha_mem x₀ hx₀) (hb_mem x hx))).intervalIntegrable
    have h2 := integral_add_adjacent_intervals (μ := volume)
      ((hslice_cont x hx).mono (uIcc_subset_Icc (ha_mem x₀ hx₀) (hb_mem x₀ hx₀))).intervalIntegrable
      ((hslice_cont x hx).mono (uIcc_subset_Icc (hb_mem x₀ hx₀) (hb_mem x hx))).intervalIntegrable
    have h3 := integral_sub (μ := volume)
      ((hslice_cont x hx).mono (uIcc_subset_Icc (ha_mem x₀ hx₀) (hb_mem x₀ hx₀))).intervalIntegrable
      ((hslice_cont x₀ hx₀).mono
        (uIcc_subset_Icc (ha_mem x₀ hx₀) (hb_mem x₀ hx₀))).intervalIntegrable
    linarith
  have htail (u v : ℝ) (hu : u ∈ Icc t₀ t₁) (hv : v ∈ Icc t₀ t₁)
      (hduv : |u - v| < ε / (3 * (B + 1))) : |∫ τ in u..v, H x τ| < ε / 3 := by
    have hle : |∫ τ in u..v, H x τ| ≤ B * |u - v| := by
      rw [← Real.norm_eq_abs, abs_sub_comm]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        simpa only [Real.norm_eq_abs] using
          hH_bound x hx τ (uIcc_subset_Icc hu hv (uIoc_subset_uIcc hτ))
    have hmul := mul_lt_mul_of_pos_left hduv (by positivity : 0 < B + 1)
    rw [show (B + 1) * (ε / (3 * (B + 1))) = ε / 3 by field_simp] at hmul
    nlinarith [abs_nonneg (u - v)]
  have hpa := htail (a x) (a x₀) (ha_mem x hx) (ha_mem x₀ hx₀) (by
    simpa only [Real.dist_eq] using h_acont hx
      (hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hpb := htail (b x₀) (b x) (hb_mem x₀ hx₀) (hb_mem x hx) (by
    rw [abs_sub_comm]; simpa only [Real.dist_eq] using h_bcont hx
      (hd.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have hpc : |∫ τ in a x₀..b x₀, (H x τ - H x₀ τ)| < ε / 3 := by
    have hle : |∫ τ in a x₀..b x₀, (H x τ - H x₀ τ)| ≤
        (ε / (3 * (t₁ - t₀ + 1))) * |b x₀ - a x₀| := by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      have hτ_mem := uIcc_subset_Icc (ha_mem x₀ hx₀) (hb_mem x₀ hx₀) (uIoc_subset_uIcc hτ)
      have hlt := hη₁_uc (x, τ) ⟨hxV, hτ_mem⟩ (x₀, τ) ⟨hx₀V, hτ_mem⟩ (by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      rw [Real.dist_eq] at hlt; exact hlt.le
    have ha₀ := ha_mem x₀ hx₀; have hb₀ := hb_mem x₀ hx₀
    have hlen : |b x₀ - a x₀| ≤ t₁ - t₀ :=
      abs_le.mpr ⟨by linarith [hb₀.1, ha₀.2], by linarith [hb₀.2, ha₀.1]⟩
    have hmul : (ε / (3 * (t₁ - t₀ + 1))) * (t₁ - t₀) < ε / 3 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (hle.trans (mul_le_mul_of_nonneg_left hlen (by positivity))).trans_lt hmul
  rw [Real.dist_eq, hsplit]
  linarith [abs_add_le ((∫ τ in a x..a x₀, H x τ) + (∫ τ in b x₀..b x, H x τ))
    (∫ τ in a x₀..b x₀, (H x τ - H x₀ τ)),
    abs_add_le (∫ τ in a x..a x₀, H x τ) (∫ τ in b x₀..b x, H x τ)]

private lemma locCompact_slab (t₀ t₁ : ℝ) : ∀ p₀ ∈ Icc t₀ t₁ ×ˢ (univ : Set ℝ),
    ∃ V ∈ 𝓝[Icc t₀ t₁ ×ˢ (univ : Set ℝ)] p₀, IsCompact V ∧ V ⊆ Icc t₀ t₁ ×ˢ univ := fun p₀ _ ↦ by
  refine ⟨Icc t₀ t₁ ×ˢ Icc (p₀.2 - 1) (p₀.2 + 1), ?_, isCompact_Icc.prod isCompact_Icc,
    prod_mono_right (subset_univ _)⟩
  rw [Metric.mem_nhdsWithin_iff]; refine ⟨1, zero_lt_one, fun p ⟨hball, hp_slab⟩ ↦ ⟨hp_slab.1, ?_⟩⟩
  have hd2 : |p.2 - p₀.2| < 1 :=
    (le_max_right (dist p.1 p₀.1) (dist p.2 p₀.2)).trans_lt (Metric.mem_ball.mp hball)
  exact ⟨by linarith [(abs_lt.mp hd2).1], by linarith [(abs_lt.mp hd2).2]⟩

private lemma locCompact_slab_time (t₀ t₁ : ℝ) :
    ∀ q₀ ∈ (Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁,
      ∃ V ∈ 𝓝[(Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁] q₀,
        IsCompact V ∧ V ⊆ (Icc t₀ t₁ ×ˢ univ) ×ˢ Icc t₀ t₁ := fun q₀ _ ↦ by
  refine ⟨(Icc t₀ t₁ ×ˢ Icc (q₀.1.2 - 1) (q₀.1.2 + 1)) ×ˢ Icc t₀ t₁, ?_,
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc,
    prod_mono_left (prod_mono_right (subset_univ _))⟩
  rw [Metric.mem_nhdsWithin_iff]
  refine ⟨1, zero_lt_one, fun q ⟨hball, hq_mem⟩ ↦ ⟨⟨hq_mem.1.1, ?_⟩, hq_mem.2⟩⟩
  have hd2 : |q.1.2 - q₀.1.2| < 1 :=
    ((le_max_right (dist q.1.1 q₀.1.1) (dist q.1.2 q₀.1.2)).trans (le_max_left _ _)).trans_lt
      (Metric.mem_ball.mp hball)
  exact ⟨by linarith [(abs_lt.mp hd2).1], by linarith [(abs_lt.mp hd2).2]⟩

private def clFieldDx {n : ℕ} (F : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (v p : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) (σ y : ℝ) : ℝ :=
  deriv (fun z ↦ F σ z (v σ y) i) y + fderiv ℝ (fun w ↦ F σ y w i) (v σ y) (p σ y)

private def clPicardStep {n : ℕ} (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) (v : ℝ → ℝ → (Fin n → ℝ)) (t x : ℝ) (i : Fin n) : ℝ :=
  u₀ (diagCharFlow lam v i t₀ t₁ t x t₀) i +
    ∫ τ in t₀..t, g τ (diagCharFlow lam v i t₀ t₁ t x τ) (v τ (diagCharFlow lam v i t₀ t₁ t x τ)) i

private def clJacFactor {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (t₀ t₁ : ℝ) (v p : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) (t x τ : ℝ) : ℝ :=
  Real.exp (∫ σ in t..τ, clFieldDx lam v p i σ (diagCharFlow lam v i t₀ t₁ t x σ))

private def clDerivOp {n : ℕ} (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u₀ : ℝ → (Fin n → ℝ)) (t₀ t₁ : ℝ) (v p : ℝ → ℝ → (Fin n → ℝ)) (t x : ℝ) (i : Fin n) : ℝ :=
  deriv (fun y ↦ u₀ y i) (diagCharFlow lam v i t₀ t₁ t x t₀) * clJacFactor lam t₀ t₁ v p i t x t₀ +
    ∫ τ in t₀..t,
      clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ t x τ) * clJacFactor lam t₀ t₁ v p i t x τ

private lemma hu₀_coord_lip_and_cont {n : ℕ} {u₀ : ℝ → (Fin n → ℝ)} {B₀ : ℝ}
    (hu₀_c1 : ContDiff ℝ 1 u₀) (hu₀_deriv : ∀ x i, |deriv (fun y ↦ u₀ y i) x| ≤ B₀) (i : Fin n) :
    Continuous (fun y ↦ u₀ y i) ∧ Continuous (fun y ↦ deriv (fun z ↦ u₀ z i) y) ∧
    (∀ z, HasDerivAt (fun y ↦ u₀ y i) (deriv (fun y ↦ u₀ y i) z) z) ∧
    ∀ y₁ y₂, |u₀ y₁ i - u₀ y₂ i| ≤ B₀ * |y₁ - y₂| := by
  have hc : ContDiff ℝ 1 (fun z ↦ u₀ z i) := by
    simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj (R := ℝ) i).contDiff.comp hu₀_c1
  refine ⟨hc.continuous, (contDiff_one_iff_deriv.mp hc).2,
    fun z ↦ ((contDiff_one_iff_deriv.mp hc).1 z).hasDerivAt, fun y₁ y₂ ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ ↦ ((contDiff_one_iff_deriv.mp hc).1 y).hasDerivAt.hasDerivWithinAt)
    (fun y _ ↦ by simpa only [Real.norm_eq_abs] using hu₀_deriv y i) (mem_univ y₂) (mem_univ y₁)

section CLOps
variable {n : ℕ} {U K₀ : Set (Fin n → ℝ)} {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
  {u₀ : ℝ → (Fin n → ℝ)} {t₀ δ ρ Mlam Llam_x Llam_w Mg Lg_x Lg_w B₀ : ℝ}

private abbrev clCtx {n : ℕ} (U K₀ : Set (Fin n → ℝ))
    (lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (u₀ : ℝ → (Fin n → ℝ))
    (t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ) : Prop :=
  (0 < δ ∧ 0 < ρ ∧ 0 ≤ B₀) ∧ (IsOpen U ∧ thickenedCompact K₀ ρ ⊆ U) ∧
    HasUniformDiagC1Bounds U (thickenedCompact K₀ ρ) t₀ (t₀ + δ) lam g
      Mlam Llam_x Llam_w Mg Lg_x Lg_w ∧
    (ContDiff ℝ 1 u₀ ∧ (∀ x, u₀ x ∈ K₀) ∧ ∀ x i, |deriv (fun y ↦ u₀ y i) x| ≤ B₀) ∧
    (B₀ * Mlam + Mg) * δ ≤ ρ / 2 ∧ (Llam_x + Llam_w * (2 * B₀ + 1)) * δ ≤ Real.log 2 ∧
    2 * (Lg_x + Lg_w * (2 * B₀ + 1)) * δ ≤ 1 ∧ ((2 * B₀ + 1) * Llam_w + 2 * Lg_w) * δ ≤ 1 / 2

private abbrev clProf {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ))
    (u₀ : ℝ → (Fin n → ℝ)) (t₀ δ ρ B₀ Llam_x Llam_w : ℝ) (v : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  ContinuousOn (uncurry v) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
    (∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖v t x - u₀ x‖ ≤ ρ / 2) ∧
    ∀ t ∈ Icc t₀ (t₀ + δ), ∀ y₁ y₂ : ℝ, ∀ i : Fin n,
      ‖lam t y₁ (v t y₁) i - lam t y₂ (v t y₂) i‖ ≤ (Llam_x + Llam_w * (2 * B₀ + 1)) * ‖y₁ - y₂‖

private abbrev clDer {n : ℕ} (t₀ δ B₀ : ℝ) (p : ℝ → ℝ → (Fin n → ℝ)) : Prop :=
  ContinuousOn (uncurry p) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
    ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖p t x‖ ≤ 2 * B₀ + 1

private lemma clProf_mem (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v)
    (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) : v t x ∈ thickenedCompact K₀ ρ :=
  mem_thickenedCompact.mpr
    ⟨u₀ x, hc.2.2.2.1.2.1 x, (hv.2.1 t ht x).trans (by linarith [hc.1.2.1])⟩

private lemma abs_clFieldDx_le {F : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {v p : ℝ → ℝ → (Fin n → ℝ)} {i : Fin n} {σ y Lx Lw M₁ : ℝ} (hLw : 0 ≤ Lw)
    (hx : |deriv (fun z ↦ F σ z (v σ y) i) y| ≤ Lx)
    (hw : ‖fderiv ℝ (fun w ↦ F σ y w i) (v σ y)‖ ≤ Lw) (hp : ‖p σ y‖ ≤ M₁) :
    |clFieldDx F v p i σ y| ≤ Lx + Lw * M₁ := by
  refine (abs_add_le _ _).trans (add_le_add hx ?_)
  rw [← Real.norm_eq_abs]
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hw hp (norm_nonneg _) hLw)

private lemma clComp_setup (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v) :
    (0 ≤ 2 * B₀ + 1 ∧ 0 ≤ Llam_x + Llam_w * (2 * B₀ + 1) ∧ 0 ≤ Lg_x + Lg_w * (2 * B₀ + 1) ∧
      t₀ ∈ Icc t₀ (t₀ + δ)) ∧
    (∀ i, ContinuousOn (uncurry fun σ y ↦ lam σ y (v σ y) i) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
      ContinuousOn (uncurry fun σ y ↦ g σ y (v σ y) i) (Icc t₀ (t₀ + δ) ×ˢ univ)) ∧
    ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, v q.1 q.2)) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
    MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2, v q.1 q.2)) (Icc t₀ (t₀ + δ) ×ˢ univ)
      (Icc t₀ (t₀ + δ) ×ˢ (univ : Set ℝ) ×ˢ U) := by
  have hb' := hasUniformDiagC1Bounds_iff.mp hc.2.2.1; have hB₀ := hc.1.2.2
  have hM₁ : 0 ≤ 2 * B₀ + 1 := by positivity
  have hgr : ContinuousOn (fun q : ℝ × ℝ ↦ (q.1, q.2, v q.1 q.2)) (Icc t₀ (t₀ + δ) ×ˢ univ) :=
    continuousOn_fst.prodMk (continuousOn_snd.prodMk hv.1)
  have hm : MapsTo (fun q : ℝ × ℝ ↦ (q.1, q.2, v q.1 q.2)) (Icc t₀ (t₀ + δ) ×ˢ univ)
      (Icc t₀ (t₀ + δ) ×ˢ (univ : Set ℝ) ×ˢ U) :=
    fun q hq ↦ ⟨hq.1, mem_univ q.2, hc.2.1.2 (clProf_mem hc hv q.1 hq.1 q.2)⟩
  exact ⟨⟨hM₁, add_nonneg hb'.1.2.2.1 (mul_nonneg hb'.1.2.2.2.1 hM₁),
    add_nonneg hb'.1.2.2.2.2.2.1 (mul_nonneg hb'.1.2.2.2.2.2.2 hM₁),
    left_mem_Icc.mpr (by linarith [hc.1.1])⟩, fun i ↦
      ⟨((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hb'.2.1).comp hgr hm,
       ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hb'.2.2.1).comp hgr hm⟩,
    hgr, hm⟩

private lemma clCharFlow_contOn (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v) (i : Fin n) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ diagCharFlow lam v i t₀ (t₀ + δ) q.1 q.2.1 q.2.2)
      (Icc t₀ (t₀ + δ) ×ˢ (univ : Set ℝ) ×ˢ Icc t₀ (t₀ + δ)) ∧
    ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ,
      ContinuousOn (diagCharFlow lam v i t₀ (t₀ + δ) t x) (Icc t₀ (t₀ + δ)) := by
  have hb' := hasUniformDiagC1Bounds_iff.mp hc.2.2.1
  obtain ⟨⟨_, hA₁0, _⟩, hfg, _⟩ := clComp_setup hc hv
  refine ⟨?_, fun t ht x ↦ ?_⟩
  · simpa only [diagCharFlow_def] using continuousOn_nonautFlow_joint hA₁0 (hfg i).1
      (fun s hs y₁ y₂ ↦ hv.2.2 s hs y₁ y₂ i)
      (fun s hs y ↦ (hb'.2.2.2.2.2 s hs y _ (clProf_mem hc hv s hs y) i).1) hb'.1.2.1
  · rw [show diagCharFlow lam v i t₀ (t₀ + δ) t x =
      ODE.nonautFlow (fun σ y ↦ lam σ y (v σ y) i) t₀ (t₀ + δ) t x from
        funext fun _ ↦ diagCharFlow_def _ _ _ _ _ _ _ _]
    exact ODE.continuousOn_nonautFlow ht (hfg i).1 (fun s hs y₁ y₂ ↦ hv.2.2 s hs y₁ y₂ i) x

private lemma clComp_field_cont_bound
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v)
    (hp : clDer t₀ δ B₀ p) (i : Fin n) :
    ContinuousOn (uncurry (clFieldDx lam v p i)) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
    ContinuousOn (uncurry (clFieldDx g v p i)) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
    (∀ σ ∈ Icc t₀ (t₀ + δ), ∀ y : ℝ, |clFieldDx lam v p i σ y| ≤ Llam_x + Llam_w * (2 * B₀ + 1)) ∧
    ∀ σ ∈ Icc t₀ (t₀ + δ), ∀ y : ℝ, |clFieldDx g v p i σ y| ≤ Lg_x + Lg_w * (2 * B₀ + 1) := by
  have hb' := hasUniformDiagC1Bounds_iff.mp hc.2.2.1
  obtain ⟨_, _, hgr, hm⟩ := clComp_setup hc hv
  exact ⟨((hb'.2.2.2.2.1 i).1.comp hgr hm).add (((hb'.2.2.2.2.1 i).2.1.comp hgr hm).clm_apply hp.1),
    ((hb'.2.2.2.2.1 i).2.2.1.comp hgr hm).add
      (((hb'.2.2.2.2.1 i).2.2.2.comp hgr hm).clm_apply hp.1),
    fun σ hσ y ↦ abs_clFieldDx_le hb'.1.2.2.2.1
      (hb'.2.2.2.2.2 σ hσ y _ (clProf_mem hc hv σ hσ y) i).2.1
      (hb'.2.2.2.2.2 σ hσ y _ (clProf_mem hc hv σ hσ y) i).2.2.1 (hp.2 σ hσ y),
    fun σ hσ y ↦ abs_clFieldDx_le hb'.1.2.2.2.2.2.2
      (hb'.2.2.2.2.2 σ hσ y _ (clProf_mem hc hv σ hσ y) i).2.2.2.2.1
      (hb'.2.2.2.2.2 σ hσ y _ (clProf_mem hc hv σ hσ y) i).2.2.2.2.2 (hp.2 σ hσ y)⟩

private lemma clJacFactor_pos {n : ℕ} (lam : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t₀ t₁ : ℝ)
    (v p : ℝ → ℝ → (Fin n → ℝ)) (i : Fin n) (t x τ : ℝ) :
    0 < clJacFactor lam t₀ t₁ v p i t x τ := Real.exp_pos _

private lemma clJacFactor_le_two (hA₁0 : 0 ≤ Llam_x + Llam_w * (2 * B₀ + 1))
    (hspeed_δ : (Llam_x + Llam_w * (2 * B₀ + 1)) * δ ≤ Real.log 2)
    {v p : ℝ → ℝ → (Fin n → ℝ)} {i : Fin n} {t x τ : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ))
    (hτ : τ ∈ Icc t₀ (t₀ + δ))
    (hLv_b : ∀ σ ∈ Icc t₀ (t₀ + δ), ∀ y,
      |clFieldDx lam v p i σ y| ≤ Llam_x + Llam_w * (2 * B₀ + 1)) :
    ∫ σ in t..τ, clFieldDx lam v p i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ) ≤ Real.log 2 ∧
      clJacFactor lam t₀ (t₀ + δ) v p i t x τ ≤ 2 := by
  have hint : ∫ σ in t..τ, clFieldDx lam v p i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ) ≤
      Real.log 2 := by
    refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
      simpa only [Real.norm_eq_abs] using
        hLv_b σ (uIcc_subset_Icc ht hτ (uIoc_subset_uIcc hσ)) _).trans
      ((mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, ht.1]⟩) hA₁0).trans hspeed_δ)
  exact ⟨hint, (Real.exp_le_exp.mpr hint).trans_eq (Real.exp_log (by norm_num))⟩

private lemma clDerivOp_cont_and_bound
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v)
    (hp : clDer t₀ δ B₀ p) :
    ContinuousOn (uncurry (clDerivOp lam g u₀ t₀ (t₀ + δ) v p)) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ∀ i : Fin n,
        |clDerivOp lam g u₀ t₀ (t₀ + δ) v p t x i| ≤ 2 * B₀ + 1 := by
  have hB₀ := hc.1.2.2; have hu₀_c1 := hc.2.2.2.1.1; have hu₀_deriv := hc.2.2.2.1.2.2
  have hspeed_δ := hc.2.2.2.2.2.1; have hsrc_δ := hc.2.2.2.2.2.2.1
  set t₁ := t₀ + δ; set A₂ := Lg_x + Lg_w * (2 * B₀ + 1)
  obtain ⟨⟨_, hA₁0, hA₂0, ht₀_mem⟩, _⟩ := clComp_setup hc hv
  have hfc (i : Fin n) := (clCharFlow_contOn hc hv i).1
  have hJle (i : Fin n) {t τ : ℝ} (ht : t ∈ Icc t₀ t₁) (x : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      clJacFactor lam t₀ t₁ v p i t x τ ≤ 2 :=
    (clJacFactor_le_two hA₁0 hspeed_δ ht hτ (clComp_field_cont_bound hc hv hp i).2.2.1).2
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht x i ↦ ?_⟩
  · obtain ⟨hLv_c, hLg_c, hLv_b, hLg_b⟩ := clComp_field_cont_bound hc hv hp i
    obtain ⟨_, hu₀'_c, _⟩ := hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i
    have hp4 : Continuous fun r : (((ℝ × ℝ) × ℝ) × ℝ) ↦ (r.1.1.1, r.1.1.2, r.2) := by fun_prop
    have hpair4 : ContinuousOn (fun r : (((ℝ × ℝ) × ℝ) × ℝ) ↦
        (r.2, diagCharFlow lam v i t₀ t₁ r.1.1.1 r.1.1.2 r.2))
        (((Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁) ×ˢ Icc t₀ t₁) :=
      continuousOn_snd.prodMk
        ((hfc i).comp hp4.continuousOn fun r hr ↦ ⟨hr.1.1.1, mem_univ _, hr.2⟩)
    have hJc : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ clJacFactor lam t₀ t₁ v p i q.1.1 q.1.2 q.2)
        ((Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_slab_integral_var (X := (ℝ × ℝ) × ℝ)
        (S := (Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁) (a := fun q ↦ q.1.1) (b := fun q ↦ q.2)
        (H := fun q σ ↦ clFieldDx lam v p i σ (diagCharFlow lam v i t₀ t₁ q.1.1 q.1.2 σ))
        (by fun_prop) continuousOn_snd (fun q hq ↦ hq.1.1) (fun q hq ↦ hq.2) hA₁0
        (hLv_c.comp hpair4 fun r hr ↦ ⟨hr.2, mem_univ _⟩) (fun _ _ σ hσ ↦ hLv_b σ hσ _)
        (locCompact_slab_time t₀ t₁))
    have hf₀ : ContinuousOn (fun q : ℝ × ℝ ↦ diagCharFlow lam v i t₀ t₁ q.1 q.2 t₀)
        (Icc t₀ t₁ ×ˢ univ) := (hfc i).comp
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
      fun q hq ↦ ⟨hq.1, mem_univ q.2, ht₀_mem⟩
    have hp3 : Continuous fun r : (ℝ × ℝ) × ℝ ↦ (r.1.1, r.1.2, r.2) := by fun_prop
    have hpair3 : ContinuousOn (fun r : (ℝ × ℝ) × ℝ ↦
        (r.2, diagCharFlow lam v i t₀ t₁ r.1.1 r.1.2 r.2))
        ((Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁) :=
      continuousOn_snd.prodMk ((hfc i).comp hp3.continuousOn fun r hr ↦ ⟨hr.1.1, mem_univ _, hr.2⟩)
    exact ((hu₀'_c.comp_continuousOn hf₀).mul
      (hJc.comp (continuousOn_id.prodMk continuousOn_const) fun q hq ↦ ⟨hq, ht₀_mem⟩)).add
      (continuousOn_slab_integral_var (X := ℝ × ℝ) (S := Icc t₀ t₁ ×ˢ (univ : Set ℝ))
        (a := fun _ ↦ t₀) (b := fun q ↦ q.1)
        (H := fun q τ ↦ clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ q.1 q.2 τ) *
          clJacFactor lam t₀ t₁ v p i q.1 q.2 τ)
        continuousOn_const continuousOn_fst (fun _ _ ↦ ht₀_mem) (fun q hq ↦ hq.1)
        (by positivity : 0 ≤ 2 * A₂) ((hLg_c.comp hpair3 fun r hr ↦ ⟨hr.2, mem_univ _⟩).mul hJc)
        (fun q hq τ hτ ↦ by
          rw [abs_mul, abs_of_pos (clJacFactor_pos ..)]
          nlinarith [hLg_b τ hτ (diagCharFlow lam v i t₀ t₁ q.1 q.2 τ), hJle i hq.1 q.2 hτ,
            abs_nonneg (clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ q.1 q.2 τ))])
        (locCompact_slab t₀ t₁))
  · obtain ⟨_, _, _, hLg_b⟩ := clComp_field_cont_bound hc hv hp i
    have h1 : |deriv (fun y ↦ u₀ y i) (diagCharFlow lam v i t₀ t₁ t x t₀) *
        clJacFactor lam t₀ t₁ v p i t x t₀| ≤ 2 * B₀ := by
      rw [abs_mul, abs_of_pos (clJacFactor_pos ..)]
      nlinarith [hu₀_deriv (diagCharFlow lam v i t₀ t₁ t x t₀) i, hJle i ht x ht₀_mem,
        abs_nonneg (deriv (fun y ↦ u₀ y i) (diagCharFlow lam v i t₀ t₁ t x t₀))]
    have h2 : |∫ τ in t₀..t, clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ t x τ) *
        clJacFactor lam t₀ t₁ v p i t x τ| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * A₂) fun τ hτ ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2])
          (by positivity)).trans hsrc_δ)
      have hτ_mem := uIcc_subset_Icc ht₀_mem ht (uIoc_subset_uIcc hτ)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (clJacFactor_pos ..)]
      nlinarith [hLg_b τ hτ_mem (diagCharFlow lam v i t₀ t₁ t x τ), hJle i ht x hτ_mem,
        abs_nonneg (clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ t x τ))]
    dsimp only [clDerivOp]; exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_clDerivOp_sub_le
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v₁ p₁ v₂ p₂ : ℝ → ℝ → (Fin n → ℝ)}
    (hv₁ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₁) (hp₁ : clDer t₀ δ B₀ p₁)
    (hv₂ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₂) (hp₂ : clDer t₀ δ B₀ p₂)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) (i : Fin n) {E₀ E₁ E₂ : ℝ}
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hd₀ : |deriv (fun y ↦ u₀ y i) (diagCharFlow lam v₁ i t₀ (t₀ + δ) t x t₀) -
      deriv (fun y ↦ u₀ y i) (diagCharFlow lam v₂ i t₀ (t₀ + δ) t x t₀)| ≤ E₀)
    (hd₁ : ∀ σ ∈ Icc t₀ t,
      |clFieldDx lam v₁ p₁ i σ (diagCharFlow lam v₁ i t₀ (t₀ + δ) t x σ) -
        clFieldDx lam v₂ p₂ i σ (diagCharFlow lam v₂ i t₀ (t₀ + δ) t x σ)| ≤ E₁)
    (hd₂ : ∀ σ ∈ Icc t₀ t,
      |clFieldDx g v₁ p₁ i σ (diagCharFlow lam v₁ i t₀ (t₀ + δ) t x σ) -
        clFieldDx g v₂ p₂ i σ (diagCharFlow lam v₂ i t₀ (t₀ + δ) t x σ)| ≤ E₂) :
    |clDerivOp lam g u₀ t₀ (t₀ + δ) v₁ p₁ t x i -
      clDerivOp lam g u₀ t₀ (t₀ + δ) v₂ p₂ t x i| ≤
      2 * E₀ + (2 * B₀ * E₁ + 2 * E₂ + 2 * (Lg_x + Lg_w * (2 * B₀ + 1)) * E₁ * δ) * δ := by
  have hδ := hc.1.1; have hB₀ := hc.1.2.2
  have hu₀_deriv := hc.2.2.2.1.2.2; have hspeed_δ := hc.2.2.2.2.2.1
  set t₁ := t₀ + δ; set A₂ := Lg_x + Lg_w * (2 * B₀ + 1)
  have ht₀₁ : t₀ ≤ t₁ := by linarith
  obtain ⟨⟨_, hA₁0, hA₂0, ht₀_mem⟩, _⟩ := clComp_setup hc hv₁
  obtain ⟨hLv₁_c, hLg₁_c, hLv₁_b, hLg₁_b⟩ := clComp_field_cont_bound hc hv₁ hp₁ i
  obtain ⟨hLv₂_c, hLg₂_c, hLv₂_b, _⟩ := clComp_field_cont_bound hc hv₂ hp₂ i
  let Φ₁ := diagCharFlow lam v₁ i t₀ t₁ t x; let Φ₂ := diagCharFlow lam v₂ i t₀ t₁ t x
  have hΦ₁_c := (clCharFlow_contOn hc hv₁ i).2 t ht x
  have hΦ₂_c := (clCharFlow_contOn hc hv₂ i).2 t ht x
  have hLv₁_on : ContinuousOn (fun σ ↦ clFieldDx lam v₁ p₁ i σ (Φ₁ σ)) (Icc t₀ t₁) :=
    hLv₁_c.comp (continuousOn_id.prodMk hΦ₁_c) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hLv₂_on : ContinuousOn (fun σ ↦ clFieldDx lam v₂ p₂ i σ (Φ₂ σ)) (Icc t₀ t₁) :=
    hLv₂_c.comp (continuousOn_id.prodMk hΦ₂_c) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
  have hJ_diff (τ : ℝ) (hτ : τ ∈ Icc t₀ t) :
      |clJacFactor lam t₀ t₁ v₁ p₁ i t x τ - clJacFactor lam t₀ t₁ v₂ p₂ i t x τ| ≤ 2 * E₁ * δ ∧
      clJacFactor lam t₀ t₁ v₂ p₂ i t x τ ≤ 2 := by
    have hτ_slab : τ ∈ Icc t₀ t₁ := ⟨hτ.1, hτ.2.trans ht.2⟩
    obtain ⟨h₁_log, _⟩ := clJacFactor_le_two hA₁0 hspeed_δ ht hτ_slab hLv₁_b
    obtain ⟨h₂_log, h₂_le2⟩ := clJacFactor_le_two hA₁0 hspeed_δ ht hτ_slab hLv₂_b
    have hexp := abs_exp_sub_exp_le_of_le h₁_log h₂_log; rw [Real.exp_log (by norm_num)] at hexp
    have hlen : |τ - t| ≤ δ :=
      abs_le.mpr ⟨by linarith [hτ_slab.1, ht.2], by linarith [hτ_slab.2, ht.1]⟩
    have hint : |(∫ σ in t..τ, clFieldDx lam v₁ p₁ i σ (Φ₁ σ)) -
        (∫ σ in t..τ, clFieldDx lam v₂ p₂ i σ (Φ₂ σ))| ≤ E₁ * δ := by
      rw [← integral_sub (hLv₁_on.mono (uIcc_subset_Icc ht hτ_slab)).intervalIntegrable
        (hLv₂_on.mono (uIcc_subset_Icc ht hτ_slab)).intervalIntegrable, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ ?_).trans
        (mul_le_mul_of_nonneg_left hlen hE₁)
      rw [Real.norm_eq_abs]; exact hd₁ σ (uIcc_subset_Icc ⟨ht.1, le_rfl⟩ hτ (uIoc_subset_uIcc hσ))
    exact ⟨by dsimp only [clJacFactor]; dsimp only [Φ₁, Φ₂] at hint; linarith, h₂_le2⟩
  have hJ_cont (f : ℝ → ℝ) (hf_c : ContinuousOn f (Icc t₀ t₁)) :
      ContinuousOn (fun τ ↦ Real.exp (∫ σ in t..τ, f σ)) (Icc t₀ t₁) :=
    Real.continuous_exp.comp_continuousOn <| by
      simpa only [uIcc_of_le ht₀₁] using intervalIntegral.continuousOn_primitive_interval' (a := t)
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁ |>.mpr
          (hf_c.integrableOn_Icc (μ := volume))) (by rwa [uIcc_of_le ht₀₁])
  have hmul_sub (a b c d : ℝ) : a * b - c * d = (a - c) * d + a * (b - d) := by ring
  have hp1 : |deriv (fun y ↦ u₀ y i) (Φ₁ t₀) * clJacFactor lam t₀ t₁ v₁ p₁ i t x t₀ -
      deriv (fun y ↦ u₀ y i) (Φ₂ t₀) * clJacFactor lam t₀ t₁ v₂ p₂ i t x t₀| ≤
      2 * E₀ + 2 * B₀ * E₁ * δ := by
    obtain ⟨hJd0, hJle0⟩ := hJ_diff t₀ ⟨le_rfl, ht.1⟩
    rw [hmul_sub]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (clJacFactor_pos ..)]
    nlinarith [mul_le_mul hd₀ hJle0 (Real.exp_pos _).le hE₀,
      mul_le_mul (hu₀_deriv (Φ₁ t₀) i) hJd0 (abs_nonneg _) hB₀]
  have hp2 : |(∫ τ in t₀..t, clFieldDx g v₁ p₁ i τ (Φ₁ τ) * clJacFactor lam t₀ t₁ v₁ p₁ i t x τ) -
      (∫ τ in t₀..t, clFieldDx g v₂ p₂ i τ (Φ₂ τ) * clJacFactor lam t₀ t₁ v₂ p₂ i t x τ)| ≤
      (2 * E₂ + 2 * A₂ * E₁ * δ) * δ := by
    have hint1 : IntervalIntegrable (fun τ ↦ clFieldDx g v₁ p₁ i τ (Φ₁ τ) *
        clJacFactor lam t₀ t₁ v₁ p₁ i t x τ) volume t₀ t :=
      (((hLg₁_c.comp (continuousOn_id.prodMk hΦ₁_c) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mul
        (hJ_cont _ hLv₁_on)).mono (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
    have hint2 : IntervalIntegrable (fun τ ↦ clFieldDx g v₂ p₂ i τ (Φ₂ τ) *
        clJacFactor lam t₀ t₁ v₂ p₂ i t x τ) volume t₀ t :=
      (((hLg₂_c.comp (continuousOn_id.prodMk hΦ₂_c) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mul
        (hJ_cont _ hLv₂_on)).mono (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
    rw [← integral_sub hint1 hint2, ← Real.norm_eq_abs]
    have hlen : |t - t₀| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * E₂ + 2 * A₂ * E₁ * δ) fun τ hτ ↦ ?_).trans
      (mul_le_mul_of_nonneg_left hlen (by positivity))
    have hτ_sub : τ ∈ Icc t₀ t :=
      uIcc_subset_Icc ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ (uIoc_subset_uIcc hτ)
    have hτ_slab : τ ∈ Icc t₀ t₁ := ⟨hτ_sub.1, hτ_sub.2.trans ht.2⟩
    obtain ⟨hJd, hJle⟩ := hJ_diff τ hτ_sub
    rw [Real.norm_eq_abs, hmul_sub]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (clJacFactor_pos ..)]
    nlinarith [mul_le_mul (hd₂ τ hτ_sub) hJle (Real.exp_pos _).le hE₂,
      mul_le_mul (hLg₁_b τ hτ_slab (Φ₁ τ)) hJd (abs_nonneg _) hA₂0]
  dsimp only [clDerivOp]; rw [add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add hp1 hp2)).trans_eq (by ring)

private lemma clDerivOp_sub_le
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p q : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v)
    (hp : clDer t₀ δ B₀ p) (hq : clDer t₀ δ B₀ q)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hpq_le : ∀ i : Fin n, ∀ σ ∈ Icc t₀ t,
      ‖p σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ) -
        q σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ)‖ ≤ D) (i : Fin n) :
    |clDerivOp lam g u₀ t₀ (t₀ + δ) v p t x i -
      clDerivOp lam g u₀ t₀ (t₀ + δ) v q t x i| ≤ (1 / 2) * D := by
  have hb' := hasUniformDiagC1Bounds_iff.mp hc.2.2.1
  have hδ := hc.1.1; have hsrc_δ := hc.2.2.2.2.2.2.1; have hcon_δ := hc.2.2.2.2.2.2.2
  have hd₁ (σ : ℝ) (hσ : σ ∈ Icc t₀ t) :
      |clFieldDx lam v p i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ) -
        clFieldDx lam v q i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ)| ≤ Llam_w * D := by
    have hσ_mem : σ ∈ Icc t₀ (t₀ + δ) := ⟨hσ.1, hσ.2.trans ht.2⟩
    dsimp only [clFieldDx]; rw [add_sub_add_left_eq_sub, ← Real.norm_eq_abs, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hb'.2.2.2.2.2 σ hσ_mem _ _ (clProf_mem hc hv σ hσ_mem _) i).2.2.1
        (hpq_le i σ hσ) (norm_nonneg _) hb'.1.2.2.2.1)
  have hd₂ (σ : ℝ) (hσ : σ ∈ Icc t₀ t) :
      |clFieldDx g v p i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ) -
        clFieldDx g v q i σ (diagCharFlow lam v i t₀ (t₀ + δ) t x σ)| ≤ Lg_w * D := by
    have hσ_mem : σ ∈ Icc t₀ (t₀ + δ) := ⟨hσ.1, hσ.2.trans ht.2⟩
    dsimp only [clFieldDx]; rw [add_sub_add_left_eq_sub, ← Real.norm_eq_abs, ← map_sub]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hb'.2.2.2.2.2 σ hσ_mem _ _ (clProf_mem hc hv σ hσ_mem _) i).2.2.2.2.2
        (hpq_le i σ hσ) (norm_nonneg _) hb'.1.2.2.2.2.2.2)
  have hle1 : 2 * (Lg_x + Lg_w * (2 * B₀ + 1)) * Llam_w * δ ≤ Llam_w := by
    have h := mul_le_mul_of_nonneg_right hsrc_δ hb'.1.2.2.2.1; linarith
  have hcoef : (2 * B₀ * Llam_w + 2 * Lg_w +
      2 * (Lg_x + Lg_w * (2 * B₀ + 1)) * Llam_w * δ) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith) hδ.le).trans hcon_δ
  exact ((abs_clDerivOp_sub_le hc hv hp hv hq ht x i le_rfl (mul_nonneg hb'.1.2.2.2.1 hD)
    (mul_nonneg hb'.1.2.2.2.2.2.2 hD) (by simp) hd₁ hd₂).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hcoef hD)

private lemma hasDerivAt_charSourceIntegral
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p : ℝ → ℝ → (Fin n → ℝ)} (hv : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v)
    (hp : clDer t₀ δ B₀ p)
    (hp_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, HasDerivAt (v t) (p t x) x)
    {r s : ℝ} (hr : r ∈ Icc t₀ (t₀ + δ)) (hs : s ∈ Icc t₀ (t₀ + δ)) (z : ℝ) (i : Fin n) :
    HasDerivAt
      (fun y ↦ ∫ τ in t₀..s,
        g τ (diagCharFlow lam v i t₀ (t₀ + δ) r y τ)
          (v τ (diagCharFlow lam v i t₀ (t₀ + δ) r y τ)) i)
      (∫ τ in t₀..s,
        clFieldDx g v p i τ (diagCharFlow lam v i t₀ (t₀ + δ) r z τ) *
          clJacFactor lam t₀ (t₀ + δ) v p i r z τ) z := by
  have hδ := hc.1.1; have hU := hc.2.1.1; have hKU := hc.2.1.2; have hb := hc.2.2.1
  set t₁ := t₀ + δ; set A₁ := Llam_x + Llam_w * (2 * B₀ + 1); set A₂ := Lg_x + Lg_w * (2 * B₀ + 1)
  have ht₀₁ : t₀ ≤ t₁ := by linarith
  obtain ⟨⟨_, hA₁0, hA₂0, ht₀_mem⟩, hfg, _⟩ := clComp_setup hc hv
  obtain ⟨hLv_c, hLg_c, hLv_b, hLg_b⟩ := clComp_field_cont_bound hc hv hp i
  have hv_dlam (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :=
    hb.hasDerivAt_lam_comp hU hσ (hKU (clProf_mem hc hv σ hσ y)) (hp_deriv σ hσ y) i
  have hv_dg (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :=
    hb.hasDerivAt_g_comp hU hσ (hKU (clProf_mem hc hv σ hσ y)) (hp_deriv σ hσ y) i
  have hfd (y τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :
      HasDerivAt (fun w ↦ diagCharFlow lam v i t₀ t₁ r w τ)
        (clJacFactor lam t₀ t₁ v p i r y τ) y := by
    simpa only [diagCharFlow_def, clJacFactor] using
      hasDerivAt_nonautFlow_space_scalar hr hτ (hfg i).1 hLv_c hv_dlam hLv_b y
  let Fp : ℝ → ℝ → ℝ := fun y τ ↦
    g τ (diagCharFlow lam v i t₀ t₁ r y τ) (v τ (diagCharFlow lam v i t₀ t₁ r y τ)) i
  let Fp' : ℝ → ℝ → ℝ := fun y τ ↦
    clFieldDx g v p i τ (diagCharFlow lam v i t₀ t₁ r y τ) * clJacFactor lam t₀ t₁ v p i r y τ
  have hΦ (y : ℝ) := (clCharFlow_contOn hc hv i).2 r hr y
  have hFp_int (y : ℝ) : IntervalIntegrable (Fp y) volume t₀ s :=
    (((hfg i).2.comp (continuousOn_id.prodMk (hΦ y)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono
      (uIcc_subset_Icc ht₀_mem hs)).intervalIntegrable
  have hFp'_int : IntervalIntegrable (Fp' z) volume t₀ s := by
    have hLv_on : ContinuousOn (fun σ ↦ clFieldDx lam v p i σ (diagCharFlow lam v i t₀ t₁ r z σ))
        (Icc t₀ t₁) := hLv_c.comp (continuousOn_id.prodMk (hΦ z)) fun σ hσ ↦ ⟨hσ, mem_univ _⟩
    have hprim := intervalIntegral.continuousOn_primitive_interval' (a := r)
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀₁ |>.mpr
        (hLv_on.integrableOn_Icc (μ := volume))) (by rwa [uIcc_of_le ht₀₁])
    exact (((hLg_c.comp (continuousOn_id.prodMk (hΦ z)) fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mul
      (Real.continuous_exp.comp_continuousOn (by simpa only [uIcc_of_le ht₀₁] using hprim))).mono
      (uIcc_subset_Icc ht₀_mem hs)).intervalIntegrable
  have hsub : Ι t₀ s ⊆ Icc t₀ t₁ := uIoc_subset_uIcc.trans (uIcc_subset_Icc ht₀_mem hs)
  have h_bound : ∀ᵐ τ ∂volume, τ ∈ Ι t₀ s → ∀ y ∈ (univ : Set ℝ),
      ‖Fp' y τ‖ ≤ A₂ * Real.exp (A₁ * δ) := Eventually.of_forall fun τ hτ y _ ↦ by
    have hτ_mem := hsub hτ; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (clJacFactor_pos ..)]
    refine mul_le_mul (hLg_b τ hτ_mem _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hA₂0
    refine (le_abs_self _).trans ?_; rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ ↦ by
      simpa only [Real.norm_eq_abs] using
        hLv_b σ (uIcc_subset_Icc hr hτ_mem (uIoc_subset_uIcc hσ)) _).trans
      (mul_le_mul_of_nonneg_left
        (abs_le.mpr ⟨by linarith [hτ_mem.1, hr.2], by linarith [hτ_mem.2, hr.1]⟩) hA₁0)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (bound := fun _ ↦ A₂ * Real.exp (A₁ * δ)) univ_mem
    (Eventually.of_forall fun y ↦ (intervalIntegrable_iff.mp (hFp_int y)).aestronglyMeasurable)
    (hFp_int z) (intervalIntegrable_iff.mp hFp'_int).aestronglyMeasurable h_bound
    (intervalIntegrable_const (μ := volume)) (Eventually.of_forall fun τ hτ y _ ↦
      (hv_dg τ (hsub hτ) _).comp y (hfd y τ (hsub hτ)))).2

private lemma clLip_of_hasDerivAt
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p : ℝ → ℝ → (Fin n → ℝ)}
    (hv_cont : ContinuousOn (uncurry v) (Icc t₀ (t₀ + δ) ×ˢ univ))
    (hv_ball : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖v t x - u₀ x‖ ≤ ρ / 2)
    (hp : clDer t₀ δ B₀ p)
    (hp_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, HasDerivAt (v t) (p t x) x) :
    clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v ∧
    ∀ t ∈ Icc t₀ (t₀ + δ), ∀ y₁ y₂ : ℝ, ∀ i : Fin n,
      |g t y₁ (v t y₁) i - g t y₂ (v t y₂) i| ≤ (Lg_x + Lg_w * (2 * B₀ + 1)) * |y₁ - y₂| := by
  have hb := hc.2.2.1; have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hU := hc.2.1.1; have hKU := hc.2.1.2
  have hv_mem (t : ℝ) (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) : v t x ∈ thickenedCompact K₀ ρ :=
    mem_thickenedCompact.mpr
      ⟨u₀ x, hc.2.2.2.1.2.1 x, (hv_ball t ht x).trans (by linarith [hc.1.2.1])⟩
  refine ⟨⟨hv_cont, hv_ball, fun t ht y₁ y₂ i ↦ ?_⟩, fun t ht y₁ y₂ i ↦ ?_⟩
  · exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hb.hasDerivAt_lam_comp hU ht (hKU (hv_mem t ht y))
        (hp_deriv t ht y) i).hasDerivWithinAt)
      (fun y _ ↦ Real.norm_eq_abs _ ▸ abs_clFieldDx_le hb'.1.2.2.2.1
        (hb'.2.2.2.2.2 t ht y _ (hv_mem t ht y) i).2.1
        (hb'.2.2.2.2.2 t ht y _ (hv_mem t ht y) i).2.2.1 (hp.2 t ht y)) (mem_univ y₂) (mem_univ y₁)
  · simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ (hb.hasDerivAt_g_comp hU ht (hKU (hv_mem t ht y))
        (hp_deriv t ht y) i).hasDerivWithinAt)
      (fun y _ ↦ Real.norm_eq_abs _ ▸ abs_clFieldDx_le hb'.1.2.2.2.2.2.2
        (hb'.2.2.2.2.2 t ht y _ (hv_mem t ht y) i).2.2.2.2.1
        (hb'.2.2.2.2.2 t ht y _ (hv_mem t ht y) i).2.2.2.2.2 (hp.2 t ht y))
      (mem_univ y₂) (mem_univ y₁)

private lemma clPicardStep_step_props
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v p : ℝ → ℝ → (Fin n → ℝ)}
    (hv_cont : ContinuousOn (uncurry v) (Icc t₀ (t₀ + δ) ×ˢ univ))
    (hv_ball : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖v t x - u₀ x‖ ≤ ρ / 2)
    (hp : clDer t₀ δ B₀ p)
    (hp_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, HasDerivAt (v t) (p t x) x) :
    ContinuousOn (uncurry (clPicardStep lam g u₀ t₀ (t₀ + δ) v)) (Icc t₀ (t₀ + δ) ×ˢ univ) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖clPicardStep lam g u₀ t₀ (t₀ + δ) v t x - u₀ x‖ ≤ ρ / 2) ∧
      (∀ x : ℝ, clPicardStep lam g u₀ t₀ (t₀ + δ) v t₀ x = u₀ x) ∧
      clDer t₀ δ B₀ (clDerivOp lam g u₀ t₀ (t₀ + δ) v p) ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ,
        HasDerivAt (clPicardStep lam g u₀ t₀ (t₀ + δ) v t)
          (clDerivOp lam g u₀ t₀ (t₀ + δ) v p t x) x := by
  have hb := hc.2.2.1; have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hρ := hc.1.2.1; have hB₀ := hc.1.2.2; have hU := hc.2.1.1; have hKU := hc.2.1.2
  have hu₀_c1 := hc.2.2.2.1.1; have hu₀_deriv := hc.2.2.2.1.2.2; have henc_δ := hc.2.2.2.2.1
  set t₁ := t₀ + δ
  obtain ⟨hv, _⟩ := clLip_of_hasDerivAt hc hv_cont hv_ball hp hp_deriv
  obtain ⟨⟨hM₁0, _, _, ht₀_mem⟩, hfg, _⟩ := clComp_setup hc hv
  obtain ⟨hT_cont, hT_bi⟩ := clDerivOp_cont_and_bound hc hv hp
  refine ⟨continuousOn_pi.mpr fun i ↦ ?_, fun t ht x ↦ ?_,
    fun x ↦ funext fun i ↦ by simp [clPicardStep, t₁, ht₀_mem],
    ⟨hT_cont, fun t ht x ↦ (pi_norm_le_iff_of_nonneg hM₁0).mpr fun i ↦ by
      simpa only [Real.norm_eq_abs] using hT_bi t ht x i⟩,
    fun t ht x ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  · have hfc := (clCharFlow_contOn hc hv i).1
    obtain ⟨hu₀_ci, _⟩ := hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i
    have hf₀ : ContinuousOn (fun q : ℝ × ℝ ↦ diagCharFlow lam v i t₀ t₁ q.1 q.2 t₀)
        (Icc t₀ t₁ ×ˢ univ) := hfc.comp
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
      fun q hq ↦ ⟨hq.1, mem_univ q.2, ht₀_mem⟩
    have hp3 : Continuous fun r : (ℝ × ℝ) × ℝ ↦ (r.1.1, r.1.2, r.2) := by fun_prop
    have hpair : ContinuousOn (fun r : (ℝ × ℝ) × ℝ ↦
        (r.2, diagCharFlow lam v i t₀ t₁ r.1.1 r.1.2 r.2))
        ((Icc t₀ t₁ ×ˢ (univ : Set ℝ)) ×ˢ Icc t₀ t₁) :=
      continuousOn_snd.prodMk (hfc.comp hp3.continuousOn fun r hr ↦ ⟨hr.1.1, mem_univ _, hr.2⟩)
    exact (hu₀_ci.comp_continuousOn hf₀).add (continuousOn_slab_integral_var (X := ℝ × ℝ)
      (S := Icc t₀ t₁ ×ˢ (univ : Set ℝ)) (a := fun _ ↦ t₀) (b := fun q ↦ q.1)
      (H := fun q τ ↦ g τ (diagCharFlow lam v i t₀ t₁ q.1 q.2 τ)
        (v τ (diagCharFlow lam v i t₀ t₁ q.1 q.2 τ)) i)
      continuousOn_const continuousOn_fst (fun _ _ ↦ ht₀_mem) (fun q hq ↦ hq.1) hb'.1.2.2.2.2.1
      ((hfg i).2.comp hpair fun r hr ↦ ⟨hr.2, mem_univ _⟩)
      (fun _ _ τ hτ ↦ (hb'.2.2.2.2.2 τ hτ _ _ (clProf_mem hc hv τ hτ _) i).2.2.2.1)
      (locCompact_slab t₀ t₁))
  · refine (pi_norm_le_iff_of_nonneg (half_pos hρ).le).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]; dsimp only [clPicardStep]; rw [add_sub_right_comm]
    have hlen : |t - t₀| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    have hfs : |diagCharFlow lam v i t₀ t₁ t x t₀ - x| ≤ Mlam * δ := by
      rw [diagCharFlow_def]
      refine (abs_nonautFlow_sub_init_le ht ht₀_mem (hfg i).1 (fun s hs y₁ y₂ ↦ hv.2.2 s hs y₁ y₂ i)
        (fun s hs y ↦ (hb'.2.2.2.2.2 s hs y _ (clProf_mem hc hv s hs y) i).1) x).trans ?_
      rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left hlen hb'.1.2.1
    have ha : |u₀ (diagCharFlow lam v i t₀ t₁ t x t₀) i - u₀ x i| ≤ B₀ * Mlam * δ :=
      ((hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i).2.2.2 _ _).trans
        (by nlinarith [mul_le_mul_of_nonneg_left hfs hB₀])
    have hb_int : |∫ τ in t₀..t, g τ (diagCharFlow lam v i t₀ t₁ t x τ)
        (v τ (diagCharFlow lam v i t₀ t₁ t x τ)) i| ≤ Mg * δ := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ by
        have hτ_mem := uIcc_subset_Icc ht₀_mem ht (uIoc_subset_uIcc hτ)
        simpa only [Real.norm_eq_abs] using
          (hb'.2.2.2.2.2 τ hτ_mem _ _ (clProf_mem hc hv τ hτ_mem _) i).2.2.2.1).trans
        (mul_le_mul_of_nonneg_left hlen hb'.1.2.2.2.2.1)
    exact ((abs_add_le _ _).trans (add_le_add ha hb_int)).trans (by linarith [henc_δ])
  · obtain ⟨hLv_c, _, hLv_b, _⟩ := clComp_field_cont_bound hc hv hp i
    have hfd : HasDerivAt (fun z ↦ diagCharFlow lam v i t₀ t₁ t z t₀)
        (clJacFactor lam t₀ t₁ v p i t x t₀) x := by
      simpa only [diagCharFlow_def, clJacFactor] using hasDerivAt_nonautFlow_space_scalar ht ht₀_mem
        (hfg i).1 hLv_c (fun σ hσ y ↦ hb.hasDerivAt_lam_comp hU hσ
          (hKU (clProf_mem hc hv σ hσ y)) (hp_deriv σ hσ y) i) hLv_b x
    exact (((hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i).2.2.1 _).comp x hfd).add
      (hasDerivAt_charSourceIntegral hc hv hp hp_deriv ht ht x i)

private lemma abs_diagCharFlow_sub_of_state_le
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v₁ v₂ : ℝ → ℝ → (Fin n → ℝ)} (hv₁ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₁)
    (hv₂ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₂) {D : ℝ} (hD : 0 ≤ D)
    (hv_diff : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖v₁ t x - v₂ t x‖ ≤ D)
    {t τ : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) (hτ : τ ∈ Icc t₀ (t₀ + δ)) (x : ℝ) (i : Fin n) :
    |diagCharFlow lam v₁ i t₀ (t₀ + δ) t x τ - diagCharFlow lam v₂ i t₀ (t₀ + δ) t x τ| ≤
      2 * Llam_w * δ * D := by
  have hb := hc.2.2.1; have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hδ := hc.1.1; have hU := hc.2.1.1; have hKU := hc.2.1.2
  have hu₀_mem := hc.2.2.2.1.2.1; have hspeed_δ := hc.2.2.2.2.2.1
  obtain ⟨⟨_, hA₁0, _⟩, hfg₁, _⟩ := clComp_setup hc hv₁
  obtain ⟨_, hfg₂, _⟩ := clComp_setup hc hv₂
  have hpert (s : ℝ) (hs : s ∈ Icc t₀ (t₀ + δ)) (y : ℝ) :
      ‖lam s y (v₁ s y) i - lam s y (v₂ s y) i‖ ≤ Llam_w * D := by
    rw [Real.norm_eq_abs]
    exact (hb.abs_lam_sub_le_state hU hKU (convex_closedBall _ _)
      (closedBall_subset_thickenedCompact (hu₀_mem y)) hs y
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hv₁.2.1 s hs y, hc.1.2.1])
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hv₂.2.1 s hs y, hc.1.2.1]) i).trans
      (mul_le_mul_of_nonneg_left (hv_diff s hs y) hb'.1.2.2.2.1)
  have hgr := ODE.dist_nonautFlow_le ht hτ (hfg₁ i).1 (fun s hs y₁ y₂ ↦ hv₁.2.2 s hs y₁ y₂ i)
    (hfg₂ i).1 (fun s hs y₁ y₂ ↦ hv₂.2.2 s hs y₁ y₂ i) hpert x x
  rw [dist_self, Real.dist_eq] at hgr
  have hlen : |τ - t| ≤ δ := abs_le.mpr ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, ht.1]⟩
  have hexp2 : Real.exp ((Llam_x + Llam_w * (2 * B₀ + 1)) * |τ - t|) ≤ 2 :=
    (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hlen hA₁0).trans hspeed_δ)).trans_eq
      (Real.exp_log (by norm_num))
  rw [diagCharFlow_def, diagCharFlow_def]
  exact (hgr.trans (gronwallBound_zero_le_mul_exp hA₁0 (mul_nonneg hb'.1.2.2.2.1 hD)
    (abs_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_left hlen
      (mul_nonneg hb'.1.2.2.2.1 hD)) hexp2 (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hb'.1.2.2.2.1 hD) hδ.le)).trans_eq (by ring))

private lemma clPicardStep_sub_le
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {v₁ v₂ : ℝ → ℝ → (Fin n → ℝ)} (hv₁ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₁)
    (hv₁_lip_g : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ y₁ y₂ : ℝ, ∀ i : Fin n,
      |g t y₁ (v₁ t y₁) i - g t y₂ (v₁ t y₂) i| ≤ (Lg_x + Lg_w * (2 * B₀ + 1)) * |y₁ - y₂|)
    (hv₂ : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w v₂)
    {D : ℝ} (hD : 0 ≤ D) (hv_diff : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖v₁ t x - v₂ t x‖ ≤ D)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) :
    ‖clPicardStep lam g u₀ t₀ (t₀ + δ) v₁ t x - clPicardStep lam g u₀ t₀ (t₀ + δ) v₂ t x‖ ≤
      (1 / 2) * D := by
  have hb := hc.2.2.1; have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hδ := hc.1.1; have hB₀ := hc.1.2.2; have hU := hc.2.1.1; have hKU := hc.2.1.2
  have hu₀_c1 := hc.2.2.2.1.1; have hu₀_mem := hc.2.2.2.1.2.1; have hu₀_deriv := hc.2.2.2.1.2.2
  have hsrc_δ := hc.2.2.2.2.2.2.1; have hcon_δ := hc.2.2.2.2.2.2.2
  set t₁ := t₀ + δ; set A₂ := Lg_x + Lg_w * (2 * B₀ + 1)
  obtain ⟨⟨_, _, hA₂0, ht₀_mem⟩, hfg₁, _⟩ := clComp_setup hc hv₁
  obtain ⟨_, hfg₂, _⟩ := clComp_setup hc hv₂
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hflow_diff (τ : ℝ) (hτ : τ ∈ Icc t₀ t₁) :=
    abs_diagCharFlow_sub_of_state_le hc hv₁ hv₂ hD hv_diff ht hτ x i
  let Φ₁ := diagCharFlow lam v₁ i t₀ t₁ t x; let Φ₂ := diagCharFlow lam v₂ i t₀ t₁ t x
  have hpart1 : |u₀ (Φ₁ t₀) i - u₀ (Φ₂ t₀) i| ≤ 2 * B₀ * Llam_w * δ * D :=
    ((hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i).2.2.2 _ _).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (hflow_diff t₀ ht₀_mem) hB₀])
  have hpart2 : |(∫ τ in t₀..t, g τ (Φ₁ τ) (v₁ τ (Φ₁ τ)) i) -
      (∫ τ in t₀..t, g τ (Φ₂ τ) (v₂ τ (Φ₂ τ)) i)| ≤ (Lg_w + 2 * A₂ * Llam_w * δ) * δ * D := by
    have hint₁ : IntervalIntegrable (fun τ ↦ g τ (Φ₁ τ) (v₁ τ (Φ₁ τ)) i) volume t₀ t :=
      (((hfg₁ i).2.comp (continuousOn_id.prodMk ((clCharFlow_contOn hc hv₁ i).2 t ht x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
    have hint₂ : IntervalIntegrable (fun τ ↦ g τ (Φ₂ τ) (v₂ τ (Φ₂ τ)) i) volume t₀ t :=
      (((hfg₂ i).2.comp (continuousOn_id.prodMk ((clCharFlow_contOn hc hv₂ i).2 t ht x))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩).mono (uIcc_subset_Icc ht₀_mem ht)).intervalIntegrable
    rw [← integral_sub hint₁ hint₂, ← Real.norm_eq_abs]
    have hlen : |t - t₀| ≤ δ := by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; linarith [ht.2]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (Lg_w + 2 * A₂ * Llam_w * δ) * D) fun τ hτ ↦ ?_).trans (by
        nlinarith [mul_le_mul_of_nonneg_left hlen (mul_nonneg (add_nonneg hb'.1.2.2.2.2.2.2
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hA₂0) hb'.1.2.2.2.1) hδ.le)) hD)])
    have hτ_mem := uIcc_subset_Icc ht₀_mem ht (uIoc_subset_uIcc hτ)
    rw [Real.norm_eq_abs, ← sub_add_sub_cancel _ (g τ (Φ₂ τ) (v₁ τ (Φ₂ τ)) i)]
    have hsp := (hv₁_lip_g τ hτ_mem (Φ₁ τ) (Φ₂ τ) i).trans
      (by nlinarith [mul_le_mul_of_nonneg_left (hflow_diff τ hτ_mem) hA₂0] :
        A₂ * |Φ₁ τ - Φ₂ τ| ≤ 2 * A₂ * Llam_w * δ * D)
    have hst := (hb.abs_g_sub_le_state hU hKU (convex_closedBall _ _)
      (closedBall_subset_thickenedCompact (hu₀_mem (Φ₂ τ))) hτ_mem (Φ₂ τ)
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hv₁.2.1 τ hτ_mem (Φ₂ τ), hc.1.2.1])
      (by rw [mem_closedBall, dist_eq_norm]; linarith [hv₂.2.1 τ hτ_mem (Φ₂ τ), hc.1.2.1]) i).trans
      (mul_le_mul_of_nonneg_left (hv_diff τ hτ_mem (Φ₂ τ)) hb'.1.2.2.2.2.2.2)
    exact (abs_add_le _ _).trans (by linarith)
  have hle1 : 2 * A₂ * Llam_w * δ ≤ Llam_w := by
    nlinarith [mul_le_mul_of_nonneg_right hsrc_δ hb'.1.2.2.2.1]
  have hcoef : (2 * B₀ * Llam_w + Lg_w + 2 * A₂ * Llam_w * δ) * δ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by linarith [hb'.1.2.2.2.2.2.2]) hδ.le).trans hcon_δ
  dsimp only [clPicardStep]; rw [add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add hpart1 hpart2)).trans
    (by nlinarith [mul_le_mul_of_nonneg_right hcoef hD])

private lemma tendsto_div_two_pow (C : ℝ) : Tendsto (fun k : ℕ ↦ C / (2 : ℝ) ^ k) atTop (𝓝 0) := by
  simpa only [mul_zero, inv_pow, div_eq_mul_inv] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C :
      Tendsto (fun k : ℕ ↦ C * (2⁻¹ : ℝ) ^ k) atTop (𝓝 (C * 0)))

private lemma exists_uniform_limit_of_le_geometric_two {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [CompleteSpace E] {S : Set X} {F : ℕ → X → E} {C : ℝ}
    (hcont : ∀ k, ContinuousOn (F k) S)
    (hstep : ∀ k, ∀ x ∈ S, ‖F k x - F (k + 1) x‖ ≤ C / 2 / 2 ^ k) :
    ∃ f : X → E, ContinuousOn f S ∧ (∀ k, ∀ x ∈ S, ‖F k x - f x‖ ≤ C / 2 ^ k) ∧
      ∀ x ∈ S, Tendsto (fun k ↦ F k x) atTop (𝓝 (f x)) := by
  have hex (x : X) : ∃ y : E, x ∈ S →
      Tendsto (fun k ↦ F k x) atTop (𝓝 y) ∧ ∀ k, ‖F k x - y‖ ≤ C / 2 ^ k := by
    by_cases hx : x ∈ S
    · have hd (m : ℕ) : dist (F m x) (F (m + 1) x) ≤ C / 2 / 2 ^ m := by
        rw [dist_eq_norm]; exact hstep m x hx
      obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hd)
      exact ⟨y, fun _ ↦ ⟨hy, fun k ↦ by
        rw [← dist_eq_norm]; exact dist_le_of_le_geometric_two_of_tendsto hd hy k⟩⟩
    · exact ⟨0, fun h ↦ False.elim (hx h)⟩
  choose f hf using hex
  have hunif : TendstoUniformlyOn F f atTop S := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [(tendsto_order.mp (tendsto_div_two_pow C)).2 ε hε] with k hk x hx
    rw [dist_comm, dist_eq_norm]; exact ((hf x hx).2 k).trans_lt hk
  exact ⟨f, hunif.continuousOn (Frequently.of_forall hcont), fun k x hx ↦ (hf x hx).2 k,
    fun x hx ↦ (hf x hx).1⟩

private lemma clDerivOp_trapezoid_unif
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w) (hK₀ : IsCompact K₀)
    {uIter : ℕ → ℝ → ℝ → (Fin n → ℝ)} {u p : ℝ → ℝ → (Fin n → ℝ)}
    (huI : ∀ k, clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w (uIter k))
    (huI_val_lip : ∀ k, ∀ t ∈ Icc t₀ (t₀ + δ), ∀ y₁ y₂ : ℝ,
      ‖uIter k t y₁ - uIter k t y₂‖ ≤ (2 * B₀ + 1) * |y₁ - y₂|)
    (hu : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w u)
    (hu_dist : ∀ k, ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖uIter k t x - u t x‖ ≤ ρ / 2 ^ k)
    (hp : clDer t₀ δ B₀ p) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ q ∈ trapezoidCone t₀ (t₀ + δ) Mlam R,
      ‖clDerivOp lam g u₀ t₀ (t₀ + δ) (uIter k) p q.1 q.2 -
        clDerivOp lam g u₀ t₀ (t₀ + δ) u p q.1 q.2‖ ≤ ε := by
  have hδ := hc.1.1; have hB₀ := hc.1.2.2; have hb := hasUniformDiagC1Bounds_iff.mp hc.2.2.1
  set t₁ := t₀ + δ; set A₂ := Lg_x + Lg_w * (2 * B₀ + 1)
  set D_R := trapezoidCone t₀ t₁ Mlam R; set K_ρ := thickenedCompact K₀ ρ
  have hDR_comp : IsCompact D_R := isCompact_trapezoidCone t₀ t₁ Mlam R
  have hDR_sub : D_R ⊆ Icc t₀ t₁ ×ˢ univ := by
    simpa only [spaceTimeSlab_def] using trapezoidCone_subset_spaceTimeSlab t₀ t₁ Mlam R
  have hQ_comp : IsCompact (D_R ×ˢ K_ρ) := hDR_comp.prod (isCompact_thickenedCompact hK₀ ρ)
  obtain ⟨⟨_, _, hA₂0, _⟩, hfg_u, _⟩ := clComp_setup hc hu
  set η : ℝ := ε / (2 + 2 * B₀ * δ + 2 * δ + 2 * A₂ * δ ^ 2 + 1)
  have hη : 0 < η := div_pos hε (by positivity)
  have hcoord (i : Fin n) : ∃ Ni : ℕ, ∀ k ≥ Ni, ∀ q ∈ D_R,
      |clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2 i -
        clDerivOp lam g u₀ t₀ t₁ u p q.1 q.2 i| ≤ ε := by
    let emb : (ℝ × ℝ) × (Fin n → ℝ) → ℝ × ℝ × (Fin n → ℝ) := fun r ↦ (r.1.1, r.1.2, r.2)
    have hemb_c : Continuous emb := by fun_prop
    have hemb_m : MapsTo emb (D_R ×ˢ K_ρ) (Icc t₀ t₁ ×ˢ (univ : Set ℝ) ×ˢ U) :=
      fun r hr ↦ ⟨(hDR_sub hr.1).1, mem_univ _, hc.2.1.2 hr.2⟩
    have hp_fst : ContinuousOn (fun r : (ℝ × ℝ) × (Fin n → ℝ) ↦ p r.1.1 r.1.2) (D_R ×ˢ K_ρ) :=
      hp.1.comp continuous_fst.continuousOn fun r hr ↦ hDR_sub hr.1
    have hΨlam_uc := hQ_comp.uniformContinuousOn_of_continuous
      (((hb.2.2.2.2.1 i).1.comp hemb_c.continuousOn hemb_m).add
        (((hb.2.2.2.2.1 i).2.1.comp hemb_c.continuousOn hemb_m).clm_apply hp_fst))
    have hΨg_uc := hQ_comp.uniformContinuousOn_of_continuous
      (((hb.2.2.2.2.1 i).2.2.1.comp hemb_c.continuousOn hemb_m).add
        (((hb.2.2.2.2.1 i).2.2.2.comp hemb_c.continuousOn hemb_m).clm_apply hp_fst))
    have hu₀'_uc := (hDR_comp.image continuous_snd).uniformContinuousOn_of_continuous
      (hu₀_coord_lip_and_cont hc.2.2.2.1.1 hc.2.2.2.1.2.2 i).2.1.continuousOn
    obtain ⟨θ₁, hθ₁, huc₁⟩ := Metric.uniformContinuousOn_iff.mp hΨlam_uc η hη
    obtain ⟨θ₂, hθ₂, huc₂⟩ := Metric.uniformContinuousOn_iff.mp hΨg_uc η hη
    obtain ⟨θ₃, hθ₃, huc₃⟩ := Metric.uniformContinuousOn_iff.mp hu₀'_uc η hη
    set θ := min θ₁ (min θ₂ θ₃)
    set C_raw : ℝ := 2 * Llam_w * δ + (2 * B₀ + 1) * (2 * Llam_w * δ) + 1
    set C_step : ℝ := C_raw * ρ
    obtain ⟨Ni, hNi⟩ := Filter.eventually_atTop.mp
      ((tendsto_order.mp (tendsto_div_two_pow C_step)).2 θ (lt_min hθ₁ (lt_min hθ₂ hθ₃)))
    have hLw_nn := hb.1.2.2.2.1
    have hnn : 0 ≤ (2 * B₀ + 1) * (2 * Llam_w * δ) := by positivity
    have h1_raw : 2 * Llam_w * δ ≤ C_raw := by linarith
    have h2_raw : (2 * B₀ + 1) * (2 * Llam_w * δ) + 1 ≤ C_raw := by
      linarith [mul_nonneg hLw_nn hδ.le]
    refine ⟨Ni, fun k hk q hq ↦ ?_⟩
    have hqt : q.1 ∈ Icc t₀ t₁ := (hDR_sub hq).1; have hsmall : C_step / (2 : ℝ) ^ k < θ := hNi k hk
    let Φk := diagCharFlow lam (uIter k) i t₀ t₁ q.1 q.2
    let Φ := diagCharFlow lam u i t₀ t₁ q.1 q.2
    have htrap_k (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) : (σ, Φk σ) ∈ D_R := by
      obtain ⟨_, hfg_k, _⟩ := clComp_setup hc (huI k)
      exact diagCharFlow_mem_trapezoidCone hq hσ
        (by simpa only [spaceTimeSlab_def] using (hfg_k i).1)
        (fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using (huI k).2.2 s hs y₁ y₂ i)
        (fun s hs y ↦ (hb.2.2.2.2.2 s hs y _ (clProf_mem hc (huI k) s hs y) i).1)
    have htrap_u (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) : (σ, Φ σ) ∈ D_R :=
      diagCharFlow_mem_trapezoidCone hq hσ
        (by simpa only [spaceTimeSlab_def] using (hfg_u i).1)
        (fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using hu.2.2 s hs y₁ y₂ i)
        (fun s hs y ↦ (hb.2.2.2.2.2 s hs y _ (clProf_mem hc hu s hs y) i).1)
    have hpt_dist (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) :
        dist ((σ, Φk σ), uIter k σ (Φk σ)) ((σ, Φ σ), u σ (Φ σ)) < θ ∧ dist (Φk σ) (Φ σ) < θ := by
      have hσ_slab : σ ∈ Icc t₀ t₁ := ⟨hσ.1, hσ.2.trans hqt.2⟩
      have hρk : 0 ≤ ρ / (2 : ℝ) ^ k := by have := hc.1.2.1; positivity
      have hf_d := abs_diagCharFlow_sub_of_state_le hc (huI k) hu hρk (hu_dist k) hqt hσ_slab q.2 i
      have hd_Φ : |Φk σ - Φ σ| ≤ C_step / 2 ^ k :=
        (hf_d.trans (mul_le_mul_of_nonneg_right h1_raw hρk)).trans_eq (mul_div_assoc' C_raw ρ _)
      have hd_u : ‖uIter k σ (Φk σ) - u σ (Φ σ)‖ ≤ C_step / 2 ^ k := by
        have h1 := (huI_val_lip k σ hσ_slab (Φk σ) (Φ σ)).trans
          (mul_le_mul_of_nonneg_left hf_d (by positivity))
        have h2 := ((norm_sub_le_norm_sub_add_norm_sub (uIter k σ (Φk σ)) (uIter k σ (Φ σ))
          (u σ (Φ σ))).trans (add_le_add h1 (hu_dist k σ hσ_slab (Φ σ)))).trans_eq
            (by ring : _ = ((2 * B₀ + 1) * (2 * Llam_w * δ) + 1) * (ρ / 2 ^ k))
        exact (h2.trans (mul_le_mul_of_nonneg_right h2_raw hρk)).trans_eq (mul_div_assoc' C_raw ρ _)
      have hd_q : dist (σ, Φk σ) (σ, Φ σ) < θ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
        exact hd_Φ.trans_lt hsmall
      exact ⟨max_lt hd_q (by rw [dist_eq_norm]; exact hd_u.trans_lt hsmall),
        by rw [Real.dist_eq]; exact hd_Φ.trans_lt hsmall⟩
    have hLv_near (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) :
        |clFieldDx lam (uIter k) p i σ (Φk σ) - clFieldDx lam u p i σ (Φ σ)| ≤ η :=
      le_of_lt <| by
        simpa only [Real.dist_eq, Pi.add_apply, Function.comp_apply, clFieldDx] using
          huc₁ ((σ, Φk σ), uIter k σ (Φk σ))
            ⟨htrap_k σ hσ, clProf_mem hc (huI k) σ ⟨hσ.1, hσ.2.trans hqt.2⟩ _⟩
            ((σ, Φ σ), u σ (Φ σ)) ⟨htrap_u σ hσ, clProf_mem hc hu σ ⟨hσ.1, hσ.2.trans hqt.2⟩ _⟩
            ((hpt_dist σ hσ).1.trans_le (min_le_left _ _))
    have hLg_near (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) :
        |clFieldDx g (uIter k) p i σ (Φk σ) - clFieldDx g u p i σ (Φ σ)| ≤ η :=
      le_of_lt <| by
        simpa only [Real.dist_eq, Pi.add_apply, Function.comp_apply, clFieldDx] using
          huc₂ ((σ, Φk σ), uIter k σ (Φk σ))
            ⟨htrap_k σ hσ, clProf_mem hc (huI k) σ ⟨hσ.1, hσ.2.trans hqt.2⟩ _⟩
            ((σ, Φ σ), u σ (Φ σ)) ⟨htrap_u σ hσ, clProf_mem hc hu σ ⟨hσ.1, hσ.2.trans hqt.2⟩ _⟩
            ((hpt_dist σ hσ).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hu₀'_near : |deriv (fun y ↦ u₀ y i) (Φk t₀) - deriv (fun y ↦ u₀ y i) (Φ t₀)| ≤ η :=
      le_of_lt <| by
        simpa only [Real.dist_eq] using huc₃ (Φk t₀)
          (mem_image_of_mem Prod.snd (htrap_k t₀ ⟨le_rfl, hqt.1⟩)) (Φ t₀)
          (mem_image_of_mem Prod.snd (htrap_u t₀ ⟨le_rfl, hqt.1⟩))
          ((hpt_dist t₀ ⟨le_rfl, hqt.1⟩).2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    exact ((abs_clDerivOp_sub_le hc (huI k) hp hu hp hqt q.2 i hη.le hη.le hη.le hu₀'_near
      hLv_near hLg_near).trans_eq (by ring)).trans
      (mul_courantLaxStep_le (a := 2 + 2 * B₀ * δ + 2 * δ + 2 * A₂ * δ ^ 2)
        (by positivity) le_rfl hε.le)
  choose N hN using hcoord
  refine ⟨Finset.univ.sup N, fun k hk q hq ↦ (pi_norm_le_iff_of_nonneg hε.le).mpr fun i ↦ ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact hN i k ((Finset.le_sup (Finset.mem_univ i)).trans hk) q hq

private lemma clTimeDeriv_of_fixedPoints
    (hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    {u p : ℝ → ℝ → (Fin n → ℝ)} (hu : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w u)
    (hp : clDer t₀ δ B₀ p) (hp_deriv : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, HasDerivAt (u t) (p t x) x)
    (hu_fix : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ∀ i : Fin n,
      u t x i = clPicardStep lam g u₀ t₀ (t₀ + δ) u t x i)
    (hp_fix : ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ∀ i : Fin n,
      p t x i = clDerivOp lam g u₀ t₀ (t₀ + δ) u p t x i)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀ + δ)) (x : ℝ) (i : Fin n) :
    HasDerivWithinAt (fun τ ↦ u τ x i)
      (g t x (u t x) i - lam t x (u t x) i * p t x i) (Icc t₀ (t₀ + δ)) t := by
  set t₁ := t₀ + δ; have ht₀₁ : t₀ ≤ t₁ := by linarith [hc.1.1]
  obtain ⟨⟨_, _, _, ht₀_mem⟩, hfg, _⟩ := clComp_setup hc hu
  obtain ⟨hLv_c, _, hLv_b, _⟩ := clComp_field_cont_bound hc hu hp i
  have hv_dlam (σ : ℝ) (hσ : σ ∈ Icc t₀ t₁) (y : ℝ) :
      HasDerivAt (fun z ↦ lam σ z (u σ z) i) (clFieldDx lam u p i σ y) y :=
    hc.2.2.1.hasDerivAt_lam_comp hc.2.1.1 hσ (hc.2.1.2 (clProf_mem hc hu σ hσ y))
      (hp_deriv σ hσ y) i
  let γ : ℝ → ℝ → ℝ := fun z τ ↦ diagCharFlow lam u i t₀ t₁ t₀ z τ
  let Ψ : ℝ → ℝ → ℝ := fun s z ↦ u₀ z i + ∫ τ in t₀..s, g τ (γ z τ) (u τ (γ z τ)) i
  let Ψt : ℝ → ℝ → ℝ := fun s z ↦ g s (γ z s) (u s (γ z s)) i
  let Ψz : ℝ → ℝ → ℝ := fun s z ↦ deriv (fun y ↦ u₀ y i) z +
    ∫ τ in t₀..s, clFieldDx g u p i τ (γ z τ) * clJacFactor lam t₀ t₁ u p i t₀ z τ
  have hfc := (clCharFlow_contOn hc hu i).1
  have hγ_slab_c : ContinuousOn (fun q : ℝ × ℝ ↦ γ q.2 q.1) (spaceTimeSlab t₀ t₁) :=
    hfc.comp (continuousOn_const.prodMk (continuousOn_snd.prodMk continuousOn_fst))
      fun q hq ↦ ⟨ht₀_mem, mem_univ _, mem_spaceTimeSlab.mp hq⟩
  have hΨt_c : ContinuousOn (uncurry Ψt) (spaceTimeSlab t₀ t₁) :=
    ((hfg i).2.comp (continuousOn_fst.prodMk hγ_slab_c)
      fun q hq ↦ ⟨(mem_spaceTimeSlab (p := q)).mp hq, mem_univ _⟩).congr fun _ _ ↦ rfl
  have hΨ_dt (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : ℝ) :
      HasDerivWithinAt (fun r ↦ Ψ r z) (Ψt s z) (Icc t₀ t₁) s := by
    have hgz_c : ContinuousOn (fun τ ↦ g τ (γ z τ) (u τ (γ z τ)) i) (Icc t₀ t₁) :=
      (hfg i).2.comp (continuousOn_id.prodMk ((clCharFlow_contOn hc hu i).2 t₀ ht₀_mem z))
        fun τ hτ ↦ ⟨hτ, mem_univ _⟩
    let gz_ext : ℝ → ℝ := fun r ↦ g (projIcc t₀ t₁ ht₀₁ r) (γ z (projIcc t₀ t₁ ht₀₁ r))
      (u (projIcc t₀ t₁ ht₀₁ r) (γ z (projIcc t₀ t₁ ht₀₁ r))) i
    have hgz_ext_c : Continuous gz_ext :=
      hgz_c.comp_continuous (continuous_subtypeVal.comp (continuous_projIcc (h := ht₀₁)))
        fun r ↦ (projIcc t₀ t₁ ht₀₁ r).property
    have hEq (r : ℝ) (hr : r ∈ Icc t₀ t₁) : Ψ r z = u₀ z i + ∫ τ in t₀..r, gz_ext τ :=
      congrArg (u₀ z i + ·) (integral_congr fun τ hτ ↦ by
        dsimp only [gz_ext]; rw [projIcc_of_mem ht₀₁ (uIcc_subset_Icc ht₀_mem hr hτ)])
    have hd : HasDerivAt (fun r ↦ u₀ z i + ∫ τ in t₀..r, gz_ext τ) (Ψt s z) s := by
      simpa only [gz_ext, Ψt, projIcc_of_mem ht₀₁ hs] using
        (hgz_ext_c.integral_hasStrictDerivAt t₀ s).hasDerivAt.const_add (u₀ z i)
    exact hd.hasDerivWithinAt.congr hEq (hEq s hs)
  have hΨ_dz (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : ℝ) : HasDerivAt (fun w ↦ Ψ s w) (Ψz s z) z :=
    ((hu₀_coord_lip_and_cont hc.2.2.2.1.1 hc.2.2.2.1.2.2 i).2.2.1 z).add
      (hasDerivAt_charSourceIntegral hc hu hp hp_deriv ht₀_mem hs z i)
  let z₀ := diagCharFlow lam u i t₀ t₁ t x t₀
  have hcocycle (s τ : ℝ) (hs : s ∈ Icc t₀ t₁) (hτ : τ ∈ Icc t₀ t₁) :
      γ (diagCharFlow lam u i t₀ t₁ s x t₀) τ = diagCharFlow lam u i t₀ t₁ s x τ := by
    simp only [γ, diagCharFlow_def]
    exact ODE.nonautFlow_comp hs ht₀_mem hτ (hfg i).1 (fun r hr y₁ y₂ ↦ hu.2.2 r hr y₁ y₂ i) x
  have hu_eq_Ψ (s : ℝ) (hs : s ∈ Icc t₀ t₁) :
      u s x i = Ψ s (diagCharFlow lam u i t₀ t₁ s x t₀) := by
    rw [hu_fix s hs x i]; dsimp only [Ψ, clPicardStep]
    exact congrArg (u₀ _ i + ·) (integral_congr fun τ hτ ↦ by
      rw [hcocycle s τ hs (uIcc_subset_Icc ht₀_mem hs hτ)])
  have hfderiv := hasFDerivWithinAt_spaceTimeSlab_of_partials hΨt_c hΨ_dt hΨ_dz ht z₀
  have hinit_t : HasDerivWithinAt (fun s ↦ diagCharFlow lam u i t₀ t₁ s x t₀)
      (-lam t x (u t x) i * clJacFactor lam t₀ t₁ u p i t x t₀) (Icc t₀ t₁) t := by
    simpa only [diagCharFlow_def, clJacFactor] using
      hasDerivWithinAt_nonautFlow_initTime_scalar ht ht₀_mem (hfg i).1 hLv_c hv_dlam hLv_b x
  have hcomp := hfderiv.comp_hasDerivWithinAt t
    ((hasDerivAt_id' t).hasDerivWithinAt.prodMk hinit_t) (fun s hs ↦ mem_spaceTimeSlab.mpr hs)
  change HasDerivWithinAt (fun s ↦ Ψ s (diagCharFlow lam u i t₀ t₁ s x t₀)) _ (Icc t₀ t₁) t at hcomp
  refine (hcomp.congr hu_eq_Ψ (hu_eq_Ψ t ht)).congr_deriv ?_
  have hγt : γ z₀ t = x := (hcocycle t t ht ht).trans (diagCharFlow_self _ _ _ ht x)
  have hJ_Ψz : clJacFactor lam t₀ t₁ u p i t x t₀ * Ψz t z₀ = p t x i := by
    rw [hp_fix t ht x i]; dsimp only [Ψz, clDerivOp]
    rw [mul_add, mul_comm (clJacFactor ..) (deriv (fun y ↦ u₀ y i) z₀),
      ← intervalIntegral.integral_const_mul]
    refine congrArg (deriv (fun y ↦ u₀ y i) z₀ * clJacFactor lam t₀ t₁ u p i t x t₀ + ·)
      (integral_congr fun τ hτ ↦ ?_)
    have hτ_mem := uIcc_subset_Icc ht₀_mem ht hτ; have hΦ_c := (clCharFlow_contOn hc hu i).2 t ht x
    have hLv_int (a b : ℝ) (ha : a ∈ Icc t₀ t₁) (hb' : b ∈ Icc t₀ t₁) :
        IntervalIntegrable
          (fun σ ↦ clFieldDx lam u p i σ (diagCharFlow lam u i t₀ t₁ t x σ)) volume a b :=
      ((hLv_c.comp (continuousOn_id.prodMk hΦ_c) fun σ hσ ↦ ⟨hσ, mem_univ _⟩).mono
        (uIcc_subset_Icc ha hb')).intervalIntegrable
    have hJ_mul : clJacFactor lam t₀ t₁ u p i t x t₀ * clJacFactor lam t₀ t₁ u p i t₀ z₀ τ =
        clJacFactor lam t₀ t₁ u p i t x τ := by
      dsimp only [clJacFactor]
      have hcongr : ∫ σ in t₀..τ, clFieldDx lam u p i σ (diagCharFlow lam u i t₀ t₁ t₀ z₀ σ) =
          ∫ σ in t₀..τ, clFieldDx lam u p i σ (diagCharFlow lam u i t₀ t₁ t x σ) :=
        integral_congr fun σ hσ ↦ by
          change clFieldDx lam u p i σ (γ (diagCharFlow lam u i t₀ t₁ t x t₀) σ) = _
          rw [hcocycle t σ ht (uIcc_subset_Icc ht₀_mem hτ_mem hσ)]
      rw [hcongr, ← Real.exp_add,
        integral_add_adjacent_intervals (hLv_int t t₀ ht ht₀_mem) (hLv_int t₀ τ ht₀_mem hτ_mem)]
    rw [hcocycle t τ ht hτ_mem, ← mul_assoc,
      mul_comm (clJacFactor lam t₀ t₁ u p i t x t₀) (clFieldDx g u p i τ _), mul_assoc, hJ_mul]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, one_mul, Ψt, hγt]
  rw [← hJ_Ψz]; ring

end CLOps
end CourantLaxHelpers

/-- **Quantitative Courant–Lax local `C^1_b` existence**: on the explicit positive time step
`δ = courantLaxStep ρ (Tmax - t₀) B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w`, the diagonal system admits a
classical compactly enclosed `C^1_b` slab solution `u` on `[t₀, t₀ + δ]` staying within `ρ / 2` of
`u₀` inside `thickenedCompact K₀ ρ ⊆ U` with spatial derivative bounded by `2 * B₀ + 1`. -/
theorem exists_isCompactlyEnclosedDiagSolOn {n : ℕ} {U K₀ : Set (Fin n → ℝ)}
    {lam g : ℝ → ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {u₀ : ℝ → (Fin n → ℝ)}
    {t₀ Tmax ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w : ℝ}
    (hU : IsOpen U) (hK₀ : IsCompact K₀) (hρ : 0 < ρ)
    (hKU : thickenedCompact K₀ ρ ⊆ U) (ht₀ : t₀ < Tmax)
    (hb : HasUniformDiagC1Bounds U (thickenedCompact K₀ ρ) t₀ Tmax lam g
      Mlam Llam_x Llam_w Mg Lg_x Lg_w)
    (hB₀ : 0 ≤ B₀) (hu₀_c1 : ContDiff ℝ 1 u₀) (hu₀_mem : ∀ x, u₀ x ∈ K₀)
    (hu₀_deriv : ∀ x i, |deriv (fun y ↦ u₀ y i) x| ≤ B₀) :
    let δ := courantLaxStep ρ (Tmax - t₀) B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w
    ∃ u : ℝ → ℝ → (Fin n → ℝ),
      IsCompactlyEnclosedDiagSolOn U lam g u₀ t₀ (t₀ + δ) u ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ‖u t x - u₀ x‖ ≤ ρ / 2 ∧
        u t x ∈ thickenedCompact K₀ ρ) ∧
      ∀ t ∈ Icc t₀ (t₀ + δ), ∀ x : ℝ, ∀ i : Fin n,
        |deriv (fun y ↦ u t y i) x| ≤ 2 * B₀ + 1 := by
  intro δ
  have hb' := hasUniformDiagC1Bounds_iff.mp hb
  have hδ : 0 < δ := courantLaxStep_pos hρ (sub_pos.mpr ht₀) hB₀ hb'.1.2.1 hb'.1.2.2.1
    hb'.1.2.2.2.1 hb'.1.2.2.2.2.1 hb'.1.2.2.2.2.2.1 hb'.1.2.2.2.2.2.2
  have hδ_hor : δ ≤ Tmax - t₀ := courantLaxStep_le_horizon ..
  set t₁ := t₀ + δ; have ht₀₁ : t₀ < t₁ := by linarith
  have hbδ := hb.mono_slab ht₀₁.le (Icc_subset_Icc_right (by linarith))
  have hbδ' := hasUniformDiagC1Bounds_iff.mp hbδ
  have hc : clCtx U K₀ lam g u₀ t₀ δ ρ B₀ Mlam Llam_x Llam_w Mg Lg_x Lg_w :=
    ⟨⟨hδ, hρ, hB₀⟩, ⟨hU, hKU⟩, hbδ, ⟨hu₀_c1, hu₀_mem, hu₀_deriv⟩,
      mul_courantLaxStep_enclosure hρ hB₀ hb'.1.2.1 hb'.1.2.2.2.2.1,
      mul_courantLaxStep_speed hB₀ hb'.1.2.2.1 hb'.1.2.2.2.1,
      mul_courantLaxStep_source hB₀ hb'.1.2.2.2.2.2.1 hb'.1.2.2.2.2.2.2,
      mul_courantLaxStep_contract hB₀ hb'.1.2.2.2.1 hb'.1.2.2.2.2.2.2⟩
  let uIter : ℕ → ℝ → ℝ → (Fin n → ℝ) :=
    Nat.rec (fun _ x ↦ u₀ x) fun _ uk ↦ clPicardStep lam g u₀ t₀ t₁ uk
  let pIter : ℕ → ℝ → ℝ → (Fin n → ℝ) :=
    Nat.rec (fun _ x i ↦ deriv (fun y ↦ u₀ y i) x) fun k pk ↦
      clDerivOp lam g u₀ t₀ t₁ (uIter k) pk
  have hIter (k : ℕ) : ContinuousOn (uncurry (uIter k)) (Icc t₀ t₁ ×ˢ univ) ∧
      (∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, ‖uIter k t x - u₀ x‖ ≤ ρ / 2) ∧
      (∀ x : ℝ, uIter k t₀ x = u₀ x) ∧ clDer t₀ δ B₀ (pIter k) ∧
      ∀ t ∈ Icc t₀ t₁, ∀ x : ℝ, HasDerivAt (uIter k t) (pIter k t x) x := by
    induction k with
    | zero =>
      refine ⟨(hu₀_c1.continuous.comp continuous_snd).continuousOn,
        fun _ _ _ ↦ by simp [uIter, (half_pos hρ).le], fun _ ↦ rfl,
        ⟨continuousOn_pi.mpr fun i ↦ ((hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i).2.1.comp
          continuous_snd).continuousOn,
         fun _ _ x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
          rw [Real.norm_eq_abs]; change |deriv (fun y ↦ u₀ y i) x| ≤ 2 * B₀ + 1
          linarith [hu₀_deriv x i]⟩,
        fun _ _ x ↦ hasDerivAt_pi.mpr fun i ↦
          (hu₀_coord_lip_and_cont hu₀_c1 hu₀_deriv i).2.2.1 x⟩
    | succ k ih => exact clPicardStep_step_props hc ih.1 ih.2.1 ih.2.2.2.1 ih.2.2.2.2
  have hIter_prof (k : ℕ) :=
    clLip_of_hasDerivAt hc (hIter k).1 (hIter k).2.1 (hIter k).2.2.2.1 (hIter k).2.2.2.2
  have hu_step (k : ℕ) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
      ‖uIter k t x - uIter (k + 1) t x‖ ≤ ρ / 2 / 2 ^ k := by
    induction k generalizing t x with
    | zero => rw [pow_zero, div_one, norm_sub_rev]; exact (hIter 1).2.1 t ht x
    | succ k ih =>
      exact (clPicardStep_sub_le hc (hIter_prof k).1 (hIter_prof k).2 (hIter_prof (k + 1)).1
        (by positivity : 0 ≤ ρ / 2 / 2 ^ k) (fun s hs y ↦ ih s hs y) ht x).trans_eq (by ring)
  obtain ⟨u_raw, hu_raw_c, hu_raw_d, hu_raw_lim⟩ :=
    exists_uniform_limit_of_le_geometric_two (S := Icc t₀ t₁ ×ˢ (univ : Set ℝ))
      (F := fun k q ↦ uIter k q.1 q.2) (C := ρ) (fun k ↦ (hIter k).1)
      (fun k q hq ↦ hu_step k q.1 hq.1 q.2)
  let u : ℝ → ℝ → (Fin n → ℝ) := fun t x ↦ u_raw (t, x)
  have hu_dist (k : ℕ) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
      ‖uIter k t x - u t x‖ ≤ ρ / 2 ^ k := hu_raw_d k (t, x) ⟨ht, mem_univ x⟩
  have hu_lim (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
      Tendsto (fun k ↦ uIter k t x) atTop (𝓝 (u t x)) := hu_raw_lim (t, x) ⟨ht, mem_univ x⟩
  have hu_ball (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) : ‖u t x - u₀ x‖ ≤ ρ / 2 :=
    le_of_tendsto (((hu_lim t ht x).sub_const (u₀ x)).norm)
      (Eventually.of_forall fun k ↦ (hIter k).2.1 t ht x)
  have hu_mem (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) : u t x ∈ thickenedCompact K₀ ρ :=
    mem_thickenedCompact.mpr ⟨u₀ x, hu₀_mem x, (hu_ball t ht x).trans (by linarith)⟩
  have hu_init (x : ℝ) : u t₀ x = u₀ x :=
    tendsto_nhds_unique (hu_lim t₀ (left_mem_Icc.mpr ht₀₁.le) x)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ((hIter k).2.2.1 x).symm))
  have hpt_lim {t : ℝ} (ht : t ∈ Icc t₀ t₁) (y : ℝ) (i : Fin n) :
      Tendsto (fun k ↦ lam t y (uIter k t y) i) atTop (𝓝 (lam t y (u t y) i)) := by
    have hc_lam : ContinuousOn (fun w : Fin n → ℝ ↦ lam t y w i) U :=
      (((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hbδ'.2.1).comp
        (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
        fun w hw ↦ ⟨ht, mem_univ _, hw⟩)
    exact (hc_lam.continuousAt (hU.mem_nhds (hKU (hu_mem t ht y)))).tendsto.comp (hu_lim t ht y)
  have hu_prof : clProf lam u₀ t₀ δ ρ B₀ Llam_x Llam_w u :=
    ⟨hu_raw_c, hu_ball, fun t ht y₁ y₂ i ↦
      le_of_tendsto (((hpt_lim ht y₁ i).sub (hpt_lim ht y₂ i)).norm)
        (Eventually.of_forall fun k ↦ (hIter_prof k).1.2.2 t ht y₁ y₂ i)⟩
  have hu_fix (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
      u t x i = clPicardStep lam g u₀ t₀ t₁ u t x i := by
    suffices h0 : ‖u t x - clPicardStep lam g u₀ t₀ t₁ u t x‖ ≤ 0 from
      congrFun (sub_eq_zero.mp (norm_le_zero_iff.mp h0)) i
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_div_two_pow ρ) fun k ↦ ?_
    have h1 : ‖u t x - uIter (k + 1) t x‖ ≤ ρ / 2 ^ (k + 1) := by
      rw [norm_sub_rev]; exact hu_dist (k + 1) t ht x
    have h2 := clPicardStep_sub_le hc (hIter_prof k).1 (hIter_prof k).2 hu_prof
      (by positivity : 0 ≤ ρ / 2 ^ k) (hu_dist k) ht x
    refine ((norm_sub_le_norm_sub_add_norm_sub (u t x) (uIter (k + 1) t x)
      (clPicardStep lam g u₀ t₀ t₁ u t x)).trans (add_le_add h1 h2)).trans_eq ?_
    rw [pow_succ, ← div_div]; ring
  let qIter : ℕ → ℝ → ℝ → (Fin n → ℝ) :=
    Nat.rec (fun _ _ _ ↦ 0) fun _ qk ↦ clDerivOp lam g u₀ t₀ t₁ u qk
  have hqIter (k : ℕ) : clDer t₀ δ B₀ (qIter k) := by
    induction k with
    | zero =>
      exact ⟨continuousOn_const, fun _ _ _ ↦ by
        change ‖(0 : Fin n → ℝ)‖ ≤ 2 * B₀ + 1; rw [norm_zero]; positivity⟩
    | succ k ih =>
      obtain ⟨hqc, hqb⟩ := clDerivOp_cont_and_bound hc hu_prof ih
      exact ⟨hqc, fun t ht x ↦ (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simpa only [Real.norm_eq_abs] using hqb t ht x i⟩
  have hq_step (k : ℕ) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) :
      ‖qIter k t x - qIter (k + 1) t x‖ ≤ (2 * (2 * B₀ + 1)) / 2 / 2 ^ k := by
    induction k generalizing t x with
    | zero =>
      change ‖0 - qIter 1 t x‖ ≤ _
      simpa only [pow_zero, div_one, zero_sub, norm_neg,
        mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using (hqIter 1).2 t ht x
    | succ k ih =>
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (clDerivOp_sub_le hc hu_prof (hqIter k) (hqIter (k + 1)) ht x
        (by positivity : 0 ≤ (2 * (2 * B₀ + 1)) / 2 / 2 ^ k)
        (fun _ σ hσ ↦ ih σ ⟨hσ.1, hσ.2.trans ht.2⟩ _) i).trans_eq (by ring)
  obtain ⟨p_raw, hp_raw_c, hp_raw_d, hp_raw_lim⟩ :=
    exists_uniform_limit_of_le_geometric_two (S := Icc t₀ t₁ ×ˢ (univ : Set ℝ))
      (F := fun k q ↦ qIter k q.1 q.2) (C := 2 * (2 * B₀ + 1)) (fun k ↦ (hqIter k).1)
      (fun k q hq ↦ hq_step k q.1 hq.1 q.2)
  let p : ℝ → ℝ → (Fin n → ℝ) := fun t x ↦ p_raw (t, x)
  have hp_der : clDer t₀ δ B₀ p :=
    ⟨hp_raw_c, fun t ht x ↦ le_of_tendsto ((hp_raw_lim (t, x) ⟨ht, mem_univ x⟩).norm)
      (Eventually.of_forall fun k ↦ (hqIter k).2 t ht x)⟩
  have hp_fix (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
      p t x i = clDerivOp lam g u₀ t₀ t₁ u p t x i := by
    suffices h0 : ‖p t x - clDerivOp lam g u₀ t₀ t₁ u p t x‖ ≤ 0 from
      congrFun (sub_eq_zero.mp (norm_le_zero_iff.mp h0)) i
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_div_two_pow (2 * (2 * B₀ + 1))) fun k ↦ ?_
    have h1 : ‖p t x - qIter (k + 1) t x‖ ≤ 2 * (2 * B₀ + 1) / 2 ^ (k + 1) := by
      rw [norm_sub_rev]; exact hp_raw_d (k + 1) (t, x) ⟨ht, mem_univ x⟩
    have h2 : ‖qIter (k + 1) t x - clDerivOp lam g u₀ t₀ t₁ u p t x‖ ≤
        (1 / 2) * (2 * (2 * B₀ + 1) / 2 ^ k) :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact clDerivOp_sub_le hc hu_prof (hqIter k) hp_der ht x (by positivity)
          (fun _ σ hσ ↦ hp_raw_d k (σ, _) ⟨⟨hσ.1, hσ.2.trans ht.2⟩, mem_univ _⟩) j
    refine ((norm_sub_le_norm_sub_add_norm_sub (p t x) (qIter (k + 1) t x)
      (clDerivOp lam g u₀ t₀ t₁ u p t x)).trans (add_le_add h1 h2)).trans_eq ?_
    rw [pow_succ, ← div_div]; ring
  have huI_val_lip (k : ℕ) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (y₁ y₂ : ℝ) :
      ‖uIter k t y₁ - uIter k t y₂‖ ≤ (2 * B₀ + 1) * |y₁ - y₂| := by
    simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ ↦ ((hIter k).2.2.2.2 t ht y).hasDerivWithinAt)
      (fun y _ ↦ (hIter k).2.2.2.1.2 t ht y) (mem_univ y₂) (mem_univ y₁)
  have hDR_sub (R : ℝ) : trapezoidCone t₀ t₁ Mlam R ⊆ Icc t₀ t₁ ×ˢ univ := by
    simpa only [spaceTimeSlab_def] using trapezoidCone_subset_spaceTimeSlab t₀ t₁ Mlam R
  let pDiffSup (R : ℝ) (k : ℕ) : ℝ :=
    sSup ((fun q : ℝ × ℝ ↦ ‖pIter k q.1 q.2 - p q.1 q.2‖) '' trapezoidCone t₀ t₁ Mlam R)
  have hpDiff_bdd (R : ℝ) (k : ℕ) :
      BddAbove ((fun q : ℝ × ℝ ↦ ‖pIter k q.1 q.2 - p q.1 q.2‖) '' trapezoidCone t₀ t₁ Mlam R) :=
    (isCompact_trapezoidCone t₀ t₁ Mlam R).bddAbove_image
      (continuous_norm.comp_continuousOn (((hIter k).2.2.2.1.1.sub hp_der.1).mono (hDR_sub R)))
  have hpIter_trapezoid (R : ℝ) (hR : 0 ≤ R) : Tendsto (pDiffSup R) atTop (𝓝 0) := by
    set D_R := trapezoidCone t₀ t₁ Mlam R
    have hDR_ne : D_R.Nonempty := ⟨(t₁, 0), mem_trapezoidCone.mpr ⟨ht₀₁.le, le_rfl, by simp [hR]⟩⟩
    let e : ℕ → ℝ := fun k ↦ sSup ((fun q : ℝ × ℝ ↦
      ‖clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2 -
        clDerivOp lam g u₀ t₀ t₁ u p q.1 q.2‖) '' D_R)
    have he_bdd (k : ℕ) : BddAbove ((fun q : ℝ × ℝ ↦
        ‖clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2 -
           clDerivOp lam g u₀ t₀ t₁ u p q.1 q.2‖) '' D_R) :=
      (isCompact_trapezoidCone t₀ t₁ Mlam R).bddAbove_image (continuous_norm.comp_continuousOn
        (((clDerivOp_cont_and_bound hc (hIter_prof k).1 hp_der).1.sub
          (clDerivOp_cont_and_bound hc hu_prof hp_der).1).mono (hDR_sub R)))
    have hd_nn (k : ℕ) : 0 ≤ pDiffSup R k :=
      (norm_nonneg _).trans (le_csSup (hpDiff_bdd R k) (mem_image_of_mem _ hDR_ne.some_mem))
    have he_nn (k : ℕ) : 0 ≤ e k :=
      (norm_nonneg _).trans (le_csSup (he_bdd k) (mem_image_of_mem _ hDR_ne.some_mem))
    have he_lim : Tendsto e atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := clDerivOp_trapezoid_unif hc hK₀ (fun k ↦ (hIter_prof k).1) huI_val_lip
        hu_prof hu_dist hp_der R (half_pos hε)
      refine ⟨N, fun k hk ↦ ?_⟩; rw [Real.dist_eq, sub_zero, abs_of_nonneg (he_nn k)]
      exact (csSup_le (hDR_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hN k hk q hq)).trans_lt
        (half_lt_self hε)
    refine tendsto_of_le_half_add hd_nn (fun k ↦ csSup_le (hDR_ne.image _) ?_) he_lim
    rintro _ ⟨q, hq, rfl⟩
    have hqt : q.1 ∈ Icc t₀ t₁ := (hDR_sub R hq).1
    obtain ⟨_, hfg_k, _⟩ := clComp_setup hc (hIter_prof k).1
    have htrap (σ : ℝ) (hσ : σ ∈ Icc t₀ q.1) (j : Fin n) :
        (σ, diagCharFlow lam (uIter k) j t₀ t₁ q.1 q.2 σ) ∈ D_R :=
      diagCharFlow_mem_trapezoidCone hq hσ
        (by simpa only [spaceTimeSlab_def] using (hfg_k j).1)
        (fun s hs y₁ y₂ ↦ by simpa only [Real.norm_eq_abs] using (hIter_prof k).1.2.2 s hs y₁ y₂ j)
        (fun s hs y ↦ (hbδ'.2.2.2.2.2 s hs y _ (clProf_mem hc (hIter_prof k).1 s hs y) j).1)
    have h1 : ‖clDerivOp lam g u₀ t₀ t₁ (uIter k) (pIter k) q.1 q.2 -
        clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2‖ ≤ (1 / 2) * pDiffSup R k :=
      (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (hd_nn k))).mpr fun j ↦ by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact clDerivOp_sub_le hc (hIter_prof k).1 (hIter k).2.2.2.1 hp_der hqt q.2 (hd_nn k)
          (fun m σ hσ ↦ le_csSup (hpDiff_bdd R k) (mem_image_of_mem _ (htrap σ hσ m))) j
    have h2 : ‖clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2 - p q.1 q.2‖ ≤ e k := by
      rw [show p q.1 q.2 = clDerivOp lam g u₀ t₀ t₁ u p q.1 q.2 from funext (hp_fix q.1 hqt q.2)]
      exact le_csSup (he_bdd k) (mem_image_of_mem _ hq)
    exact (norm_sub_le_norm_sub_add_norm_sub (pIter (k + 1) q.1 q.2)
      (clDerivOp lam g u₀ t₀ t₁ (uIter k) p q.1 q.2) (p q.1 q.2)).trans (add_le_add h1 h2)
  have hp_deriv_i (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
      HasDerivAt (fun y ↦ u t y i) (p t x i) x := by
    have hps_c : Continuous fun z : ℝ ↦ p t z i :=
      ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hp_der.1).comp_continuous
        (continuous_const.prodMk continuous_id) fun z ↦ ⟨ht, mem_univ z⟩
    have hftc (y : ℝ) : u t y i = u t x i + ∫ z in x..y, p t z i := by
      set R : ℝ := max |x| |y|
      have hz_mem (z : ℝ) (hz : z ∈ uIcc x y) : (t, z) ∈ trapezoidCone t₀ t₁ Mlam R := by
        refine mem_trapezoidCone.mpr ⟨ht.1, ht.2, (?_ : |z| ≤ R).trans
          (le_add_of_nonneg_right (mul_nonneg hb'.1.2.1 (sub_nonneg.mpr ht.2)))⟩
        rcases le_total x y with hxy | hyx
        · rw [uIcc_of_le hxy] at hz
          exact abs_le.mpr ⟨by linarith [neg_abs_le x, le_max_left |x| |y|, hz.1],
            by linarith [le_abs_self y, le_max_right |x| |y|, hz.2]⟩
        · rw [uIcc_of_ge hyx] at hz
          exact abs_le.mpr ⟨by linarith [neg_abs_le y, le_max_right |x| |y|, hz.1],
            by linarith [le_abs_self x, le_max_left |x| |y|, hz.2]⟩
      have hpk_c (k : ℕ) : Continuous fun z : ℝ ↦ pIter k t z i :=
        ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn
          (hIter k).2.2.2.1.1).comp_continuous (continuous_const.prodMk continuous_id)
          fun z ↦ ⟨ht, mem_univ z⟩
      have hint_lim : Tendsto (fun k : ℕ ↦ ∫ z in x..y, pIter k t z i) atTop
          (𝓝 (∫ z in x..y, p t z i)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have herr : Tendsto (fun k : ℕ ↦ pDiffSup R k * |y - x|) atTop (𝓝 0) := by
          simpa only [zero_mul] using
            (hpIter_trapezoid R ((abs_nonneg x).trans (le_max_left _ _))).mul_const |y - x|
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp herr).2 ε hε)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, ← integral_sub ((hpk_c k).intervalIntegrable x y)
          (hps_c.intervalIntegrable x y), ← Real.norm_eq_abs]
        refine (intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_).trans_lt (hN k hk)
        exact (norm_le_pi_norm (pIter k t z - p t z) i).trans
          (le_csSup (hpDiff_bdd R k) (mem_image_of_mem _ (hz_mem z (uIoc_subset_uIcc hz))))
      have hlhs_lim : Tendsto (fun k : ℕ ↦ uIter k t x i + ∫ z in x..y, pIter k t z i) atTop
          (𝓝 (u t y i)) := by
        refine (((ContinuousLinearMap.proj (R := ℝ) i).continuous.tendsto _).comp
          (hu_lim t ht y)).congr' (Eventually.of_forall fun k ↦ ?_)
        have hsub := integral_eq_sub_of_hasDerivAt
          (fun z _ ↦ hasDerivAt_pi.mp ((hIter k).2.2.2.2 t ht z) i)
          ((hpk_c k).intervalIntegrable x y)
        dsimp only [Function.comp_def, ContinuousLinearMap.proj_apply]; linarith
      exact tendsto_nhds_unique hlhs_lim
        ((((ContinuousLinearMap.proj (R := ℝ) i).continuous.tendsto _).comp
          (hu_lim t ht x)).add hint_lim)
    exact ((hps_c.integral_hasStrictDerivAt x x).hasDerivAt.const_add
      (u t x i)).congr_of_eventuallyEq (Eventually.of_forall hftc)
  have hp_deriv (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) : HasDerivAt (u t) (p t x) x :=
    hasDerivAt_pi.mpr (hp_deriv_i t ht x)
  let q : ℝ → ℝ → (Fin n → ℝ) := fun t x i ↦ g t x (u t x) i - lam t x (u t x) i * p t x i
  have hq_deriv_i (t : ℝ) (ht : t ∈ Icc t₀ t₁) (x : ℝ) (i : Fin n) :
      HasDerivWithinAt (fun τ ↦ u τ x i) (q t x i) (Icc t₀ t₁) t :=
    clTimeDeriv_of_fixedPoints hc hu_prof hp_der hp_deriv hu_fix hp_fix ht x i
  obtain ⟨_, hfg_u, _⟩ := clComp_setup hc hu_prof
  have hq_cont : ContinuousOn (uncurry q) (spaceTimeSlab t₀ t₁) := by
    rw [spaceTimeSlab_def]
    exact continuousOn_pi.mpr fun i ↦ (hfg_u i).2.sub ((hfg_u i).1.mul
      ((ContinuousLinearMap.proj (R := ℝ) i).continuous.comp_continuousOn hp_der.1))
  have hu_c1 : ContDiffOn ℝ 1 (uncurry u) (spaceTimeSlab t₀ t₁) :=
    contDiffOn_spaceTimeSlab_of_partials ht₀₁ hq_cont (by rw [spaceTimeSlab_def]; exact hp_der.1)
      (fun t ht x ↦ hasDerivWithinAt_pi.mpr (hq_deriv_i t ht x)) hp_deriv
  obtain ⟨R₀, hR₀⟩ := (isCompact_thickenedCompact hK₀ ρ).isBounded.exists_norm_le
  set M_slab : ℝ := max 0 (max R₀ (max (2 * B₀ + 1) (Mg + Mlam * (2 * B₀ + 1))))
  have hsol : IsClassicalDiagSolOn U lam g u₀ t₀ t₁ u :=
    isClassicalDiagSolOn_iff.mpr ⟨ht₀₁.le, hu_c1, fun t ht x ↦ hKU (hu_mem t ht x), hu_init,
      fun t ht x i ↦ ⟨q t x i, p t x i, hq_deriv_i t ht x i, hp_deriv_i t ht x i, by simp [q]⟩⟩
  have hbd : IsBoundedC1Slab u t₀ t₁ := by
    refine isBoundedC1Slab_iff.mpr ⟨ht₀₁.le, hu_c1, M_slab, le_max_left _ _, fun t ht x i ↦ ?_⟩
    rw [(hq_deriv_i t ht x i).derivWithin (uniqueDiffOn_Icc ht₀₁ t ht), (hp_deriv_i t ht x i).deriv]
    have hv_le : |u t x i| ≤ M_slab :=
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (u t x) i).trans (hR₀ _ (hu_mem t ht x))).trans
        ((le_max_left _ _).trans (le_max_right 0 _))
    have hp_le : |p t x i| ≤ 2 * B₀ + 1 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (p t x) i).trans (hp_der.2 t ht x)
    have hq_le : |q t x i| ≤ Mg + Mlam * (2 * B₀ + 1) := by
      dsimp only [q]
      refine (abs_sub _ _).trans (add_le_add (hbδ'.2.2.2.2.2 t ht x _ (hu_mem t ht x) i).2.2.2.1 ?_)
      rw [abs_mul]
      exact mul_le_mul (hbδ'.2.2.2.2.2 t ht x _ (hu_mem t ht x) i).1 hp_le (abs_nonneg _) hb'.1.2.1
    exact ⟨hv_le, hq_le.trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right 0 _))), hp_le.trans ((le_max_left _ _).trans ((le_max_right _ _).trans
      (le_max_right 0 _)))⟩
  refine ⟨u, isCompactlyEnclosedDiagSolOn_iff.mpr
      ⟨hsol, hbd, thickenedCompact K₀ ρ, isCompact_thickenedCompact hK₀ ρ, hKU, hu_mem⟩,
    fun t ht x ↦ ⟨hu_ball t ht x, hu_mem t ht x⟩, fun t ht x i ↦ ?_⟩
  rw [(hp_deriv_i t ht x i).deriv]
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (p t x) i).trans (hp_der.2 t ht x)

end DiagonalHyperbolic
