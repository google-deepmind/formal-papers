module

public import PaperLib.Probability.AffineTermStructure.RiccatiLevy.CoreApprox

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Probability.Process.Progressive
import TauCeti.Probability.Process.TimeAverage

/-!
# Feynman–Kac Riccati Pricing for CBI Martingale Problems

This module formalizes, proving
`laplacePricing_of_martingaleProblem` and `isConservativeCBIFamily_of_expNegTest_martingale`:
any nonnegative càdlàg Markov family solving the Stroock–Varadhan martingale problem for
`cbiGenerator params` satisfies the exponential-affine Laplace-pricing semigroup identity along all
nonnegative global forward Riccati ODE solutions, and hence forms a conservative CBI family.

*:
:
  `ProbabilityTheory.laplacePricing_of_martingaleProblem`,
  `ProbabilityTheory.isConservativeCBIFamily_of_expNegTest_martingale`.
-/
@[expose] public section
noncomputable section
open Filter Function MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology
namespace ProbabilityTheory

private lemma intervalIntegrable_comp_cadlag_fk {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (a b : ℝ) :
    IntervalIntegrable (fun s : ℝ ↦ f (x s.toNNReal)) volume a b := by
  let yPath : SkorokhodSpace ℝ := ⟨fun u ↦ f (x u),
    ⟨fun u ↦ hf.continuousAt.comp_continuousWithinAt (hx.isRightContinuous u),
      fun u ↦ by
        obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT u
        exact ⟨f l, hf.continuousAt.tendsto.comp hl⟩⟩⟩
  exact yPath.intervalIntegrable a b

private lemma abs_sub_le_add_abs (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  simpa only [Real.norm_eq_abs] using norm_sub_le a b

private lemma mul_exp_neg_le_inv {b y : ℝ} (hb : 0 < b) (_hy : 0 ≤ y) :
    y * Real.exp (-b * y) ≤ 1 / b := by
  have hm := mul_le_mul_of_nonneg_right
    (show b * y ≤ Real.exp (b * y) by linarith [Real.add_one_le_exp (b * y)])
    (Real.exp_pos (-b * y)).le
  rw [← Real.exp_add, show b * y + -b * y = 0 by ring, Real.exp_zero, mul_assoc] at hm
  exact (le_div_iff₀' hb).mpr hm

private lemma discount_sub_eq_integral_of_isCadlag
    {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {fα α : ℝ → ℝ} (hfα_cont : Continuous fα)
    (hα_deriv : ∀ s : ℝ, HasDerivAt α (-fα s) s) (κ : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) :
    let A_fn : ℝ → ℝ := fun u ↦ Real.exp (-α u - κ * ∫ r in (0 : ℝ)..u, x r.toNNReal)
    Continuous A_fn ∧
      A_fn b - A_fn a = ∫ s in a..b, (fα s - κ * x s.toNNReal) * A_fn s := by
  intro A_fn
  let g : ℝ → ℝ := fun u ↦ x u.toNNReal
  have hg_sm : StronglyMeasurable g :=
    (stronglyMeasurable_of_isRightContinuous hx.isRightContinuous).comp_measurable
      continuous_real_toNNReal.measurable
  have hprim_cont : Continuous (fun u : ℝ ↦ ∫ r in (0 : ℝ)..u, g r) :=
    intervalIntegral.continuous_primitive
      (fun u v ↦ intervalIntegrable_comp_cadlag_fk continuous_id hx u v) 0
  have hα_cont : Continuous α :=
    Differentiable.continuous fun s ↦ (hα_deriv s).differentiableAt
  have hA_cont : Continuous A_fn :=
    Real.continuous_exp.comp (hα_cont.neg.sub (continuous_const.mul hprim_cont))
  refine ⟨hA_cont, ?_⟩
  have hderiv : ∀ s ∈ Ioo a b,
      HasDerivWithinAt A_fn ((fα s - κ * g s) * A_fn s) (Ioi s) s := fun s hs ↦ by
    have hg_cwa : ContinuousWithinAt g (Ioi s) s :=
      (hx.isRightContinuous s.toNNReal).comp
        continuous_real_toNNReal.continuousAt.continuousWithinAt
        fun u (hu : s < u) ↦ (Real.toNNReal_lt_toNNReal_iff_of_nonneg (ha.trans hs.1.le)).mpr hu
    have hI_d : HasDerivWithinAt (fun u ↦ ∫ r in (0 : ℝ)..u, g r) (g s) (Ici s) s :=
      intervalIntegral.integral_hasDerivWithinAt_right
        (intervalIntegrable_comp_cadlag_fk continuous_id hx 0 s)
        hg_sm.stronglyMeasurableAtFilter hg_cwa
    have hexp_d := (((hα_deriv s).hasDerivWithinAt (s := Ioi s)).neg.sub
      ((hI_d.mono Ioi_subset_Ici_self).const_mul κ)).exp
    exact hexp_d.congr_deriv (by
      simp only [Pi.neg_apply, Pi.sub_apply, A_fn, g]
      ring)
  have hint : IntervalIntegrable (fun s ↦ (fα s - κ * g s) * A_fn s) volume a b := by
    obtain ⟨Cx, _, hCx⟩ := (isBounded_image_Iic_of_isCadlag hx b.toNNReal).exists_pos_norm_le
    obtain ⟨CA, _, hCA⟩ :=
      (isCompact_Icc.image_of_continuousOn
        (hA_cont.continuousOn : ContinuousOn A_fn (Icc a b))).isBounded.exists_pos_norm_le
    obtain ⟨Cf, _, hCf⟩ :=
      (isCompact_Icc.image_of_continuousOn
        (hfα_cont.continuousOn : ContinuousOn fα (Icc a b))).isBounded.exists_pos_norm_le
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    refine IntegrableOn.of_bound measure_Ioc_lt_top
      (((hfα_cont.stronglyMeasurable.sub (hg_sm.const_mul κ)).mul
        hA_cont.stronglyMeasurable).aestronglyMeasurable)
      ((Cf + |κ| * Cx) * CA) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_Icc : s ∈ Icc a b := Ioc_subset_Icc_self hs
    have hgs : |g s| ≤ Cx := by
      simpa [Real.norm_eq_abs, g] using hCx (x s.toNNReal)
        ⟨s.toNNReal, Real.toNNReal_mono hs.2, rfl⟩
    have hAs : |A_fn s| ≤ CA := by
      simpa [Real.norm_eq_abs] using hCA (A_fn s) ⟨s, hs_Icc, rfl⟩
    have hfs : |fα s| ≤ Cf := by
      simpa [Real.norm_eq_abs] using hCf (fα s) ⟨s, hs_Icc, rfl⟩
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : |fα s - κ * g s| ≤ Cf + |κ| * Cx := by
      refine (abs_sub_le_add_abs _ _).trans (add_le_add hfs ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hgs (abs_nonneg κ)
    exact mul_le_mul h1 hAs (abs_nonneg _)
      ((abs_nonneg (fα s - κ * g s)).trans h1)
  let _ := ha
  exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hA_cont.continuousOn hderiv
    hint).symm

private theorem laplacePricing_of_pos_lam
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      IsMartingaleProblemSolution (cbiGenerator params) atsTestDomain ℱ R (P x))
    {κ lam : ℝ} (hκ : 0 ≤ κ) (hlam : 0 < lam) {σ : ℝ → ℝ}
    (hσ : ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + params.branchingMechanism y) lam σ)
    (hσ_nn : ∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) :
    ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) =
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s)) - σ (t : ℝ) * x) := by
  let _ : IsProbabilityMeasure (P x) := hmarkov.isProbabilityMeasure hx
  rcases eq_or_ne t 0 with rfl | ht_ne
  · simp only [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, neg_zero, zero_sub,
      hσ.apply_zero]
    have hcongr : (fun ω ↦ Real.exp (-(lam * R 0 ω))) =ᵐ[P x]
        fun _ ↦ Real.exp (-(lam * x)) :=
      (hmarkov.ae_init hx).mono fun _ hω ↦ by simp [hω]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
  · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht_ne
    let T : ℝ := (t : ℝ)
    have hT_pos : 0 < T := NNReal.coe_pos.mpr ht_pos
    obtain ⟨B_max, hB_max_pos, hB_max_bd⟩ :=
      (isCompact_Icc.image_of_continuousOn (hσ.continuousOn_Icc T)).isBounded.exists_pos_norm_le
    have hσ_le_B : ∀ u ∈ Icc 0 T, σ u ≤ B_max := fun u hu ↦ by
      have hm := hB_max_bd (σ u) ⟨u, hu, rfl⟩
      rw [Real.norm_of_nonneg (hσ_nn hu.1)] at hm
      exact hm
    obtain ⟨K_low, _, hK_low⟩ :=
      params.branchingMechanism_ge_neg_linear_on_Icc (show 0 ≤ B_max + 1 by linarith)
    let m₀ : ℝ := lam * Real.exp (-K_low * T)
    have hm₀_pos : 0 < m₀ := mul_pos hlam (Real.exp_pos _)
    have hσ_ge_m : ∀ u ∈ Icc 0 T, m₀ ≤ σ u := by
      let g_low : ℝ → ℝ := fun u ↦ Real.exp (K_low * u) * σ u
      have hg_cont : ContinuousOn g_low (Icc 0 T) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          (hσ.continuousOn_Icc T)
      have hg_deriv : ∀ u ∈ Ioo 0 T,
          HasDerivAt g_low (Real.exp (K_low * u) *
            ((κ + params.branchingMechanism (σ u)) + K_low * σ u)) u := fun u hu ↦ by
        have he : HasDerivAt (fun r : ℝ ↦ Real.exp (K_low * r))
            (K_low * Real.exp (K_low * u)) u := by
          simpa [mul_comm] using ((hasDerivAt_id' u).const_mul K_low).exp
        exact (he.mul (hσ.hasDerivAt hu.1)).congr_deriv (by ring)
      have hg_mono : MonotoneOn g_low (Icc 0 T) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hg_cont
          (fun u hu ↦ by
            rw [interior_Icc] at hu
            exact (hg_deriv u hu).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [interior_Icc] at hu
            rw [(hg_deriv u hu).deriv]
            refine mul_nonneg (Real.exp_pos _).le ?_
            have hmem : σ u ∈ Icc 0 (B_max + 1) :=
              ⟨hσ_nn hu.1.le, (hσ_le_B u (Ioo_subset_Icc_self hu)).trans (by linarith)⟩
            linarith [hK_low (σ u) hmem])
      intro u hu
      have hge0 := hg_mono ⟨le_rfl, hT_pos.le⟩ hu hu.1
      dsimp only [g_low] at hge0
      rw [mul_zero, Real.exp_zero, one_mul, hσ.apply_zero] at hge0
      have h1 : lam * Real.exp (-K_low * u) ≤ σ u := by
        have hm := mul_le_mul_of_nonneg_right hge0 (Real.exp_pos (-K_low * u)).le
        rwa [mul_right_comm, ← Real.exp_add, show K_low * u + -K_low * u = 0 by ring,
          Real.exp_zero, one_mul] at hm
      have h2 : Real.exp (-K_low * T) ≤ Real.exp (-K_low * u) :=
        Real.exp_le_exp.mpr (by nlinarith [hu.2])
      exact (mul_le_mul_of_nonneg_left h2 hlam.le).trans h1
    let clampT (z : ℝ) : ℝ := max 0 (min T z)
    have hclamp_mem : ∀ z : ℝ, clampT z ∈ Icc 0 T := fun _ ↦
      ⟨le_max_left _ _, max_le hT_pos.le (min_le_left _ _)⟩
    have hclamp_eq : ∀ z ∈ Icc 0 T, clampT z = z := fun z hz ↦ by
      simp [clampT, min_eq_right hz.2, max_eq_right hz.1]
    let β : ℝ → ℝ := fun s ↦ σ (clampT (T - s))
    have hβ_cont : Continuous β :=
      (hσ.continuousOn_Icc T).comp_continuous
        (continuous_const.max (continuous_const.min (continuous_const.sub continuous_id)))
        fun z ↦ hclamp_mem (T - z)
    have hβ_bounds : ∀ s : ℝ, m₀ ≤ β s ∧ β s ≤ B_max := fun s ↦
      ⟨hσ_ge_m _ (hclamp_mem (T - s)), hσ_le_B _ (hclamp_mem (T - s))⟩
    have hβ_deriv : ∀ s ∈ Ioo 0 T,
        HasDerivAt β (-(κ + params.branchingMechanism (β s))) s := fun s hs ↦ by
      have hTs_pos : 0 < T - s := sub_pos.mpr hs.2
      have hTs_mem : T - s ∈ Icc 0 T := ⟨hTs_pos.le, by linarith [hs.1]⟩
      have hd_raw : HasDerivAt (fun z : ℝ ↦ σ (T - z))
          (-(κ + params.branchingMechanism (σ (T - s)))) s :=
        ((hσ.hasDerivAt hTs_pos).comp s ((hasDerivAt_id' s).const_sub T)).congr_deriv (by ring)
      have hev : β =ᶠ[𝓝 s] fun z ↦ σ (T - z) := by
        filter_upwards [Ioo_mem_nhds hs.1 hs.2] with z hz
        dsimp only [β]
        rw [hclamp_eq (T - z) ⟨by linarith [hz.2], by linarith [hz.1]⟩]
      have hβs : β s = σ (T - s) := by
        dsimp only [β]
        rw [hclamp_eq (T - s) hTs_mem]
      rw [hβs]
      exact hd_raw.congr_of_eventuallyEq hev
    let gF : ℝ → ℝ := fun u ↦ params.immigrationMechanism (σ (clampT u))
    have hgF_cont : Continuous gF :=
      params.continuousOn_immigrationMechanism.comp_continuous
        ((hσ.continuousOn_Icc T).comp_continuous
          (continuous_const.max (continuous_const.min continuous_id)) hclamp_mem)
        fun u ↦ hm₀_pos.le.trans (hσ_ge_m _ (hclamp_mem u))
    let fα : ℝ → ℝ := fun s ↦ params.immigrationMechanism (β s)
    have hfα_cont : Continuous fα :=
      params.continuousOn_immigrationMechanism.comp_continuous hβ_cont
        fun s ↦ hm₀_pos.le.trans (hβ_bounds s).1
    let α : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..(T - s), gF u
    have hα_deriv : ∀ s : ℝ, HasDerivAt α (-fα s) s := fun s ↦ by
      have hd := (hgF_cont.integral_hasStrictDerivAt 0 (T - s)).hasDerivAt.comp s
        ((hasDerivAt_id' s).const_sub T)
      exact hd.congr_deriv (by
        dsimp only [gF, fα, β]
        ring)
    have hα_anti : Antitone α :=
      antitone_of_deriv_nonpos (fun s ↦ (hα_deriv s).differentiableAt) fun s ↦ by
        rw [(hα_deriv s).deriv, neg_nonpos]
        exact params.immigrationMechanism_nonneg (hm₀_pos.le.trans (hβ_bounds s).1)
    have hα_T : α T = 0 := by simp [α]
    have hα_0 : α 0 = ∫ u in (0 : ℝ)..T, params.immigrationMechanism (σ u) := by
      dsimp only [α, gF]
      rw [sub_zero]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hT_pos.le] at hu
      rw [hclamp_eq u hu]
    obtain ⟨R_max, hR_max_pos, hR_max_bd⟩ :=
      (isCompact_Icc.image_of_continuousOn
        (params.continuousOn_branchingMechanism.mono
          (Icc_subset_Ici_self : Icc 0 B_max ⊆ Ici 0))).isBounded.exists_pos_norm_le
    have hR_le : ∀ b ∈ Icc m₀ B_max, |params.branchingMechanism b| ≤ R_max := fun b hb ↦ by
      simpa [Real.norm_eq_abs] using hR_max_bd (params.branchingMechanism b)
        ⟨b, ⟨hm₀_pos.le.trans hb.1, hb.2⟩, rfl⟩
    let F_max : ℝ := params.immigrationMechanism B_max
    have hF_max_nn : 0 ≤ F_max := params.immigrationMechanism_nonneg hB_max_pos.le
    have hF_le : ∀ b ∈ Icc m₀ B_max, |params.immigrationMechanism b| ≤ F_max := fun b hb ↦ by
      rw [abs_of_nonneg (params.immigrationMechanism_nonneg (hm₀_pos.le.trans hb.1))]
      exact params.immigrationMechanism_mono (hm₀_pos.le.trans hb.1) hB_max_pos.le hb.2
    let A_proc (u : ℝ) (ω : Ω) : ℝ :=
      Real.exp (-α u - κ * ∫ r in (0 : ℝ)..u, R r.toNNReal ω)
    let A_clamp (u : ℝ≥0) (ω : Ω) : ℝ := min 1 (A_proc (u : ℝ) ω)
    have hadp_I := (hmarkov.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
      fun ω ↦ (hmarkov.isCadlag ω).isRightContinuous).stronglyAdapted_timeIntegral
    have hA_clamp_sm : ∀ u : ℝ≥0, StronglyMeasurable[ℱ u] (A_clamp u) := fun u ↦
      (continuous_const.min continuous_id).comp_stronglyMeasurable
        (Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub ((hadp_I u).const_mul κ)))
    have hA_clamp_bd : ∀ (u : ℝ≥0) (ω : Ω), ‖A_clamp u ω‖ ≤ 1 := fun u ω ↦ by
      have hpos : 0 < A_clamp u ω := lt_min zero_lt_one (Real.exp_pos _)
      rw [Real.norm_of_nonneg hpos.le]
      exact min_le_left _ _
    let Y (u : ℝ≥0) (ω : Ω) : ℝ := A_proc (u : ℝ) ω * expNegTest (β (u : ℝ)) (R u ω)
    have hY_sm : ∀ u : ℝ≥0, StronglyMeasurable (Y u) := fun u ↦
      ((Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_const.sub ((hadp_I u).const_mul κ))).mul
        ((contDiff_expNegTest (β (u : ℝ)) (n := 2)).continuous.comp_stronglyMeasurable
          (hmarkov.stronglyAdapted u))).mono (ℱ.le u)
    have hY_bd : ∀ u ≤ t, ∀ᵐ ω ∂(P x), ‖Y u ω‖ ≤ 1 := fun u hut ↦ by
      filter_upwards [hmarkov.ae_nonneg hx] with ω hω
      have hα_nn : 0 ≤ α (u : ℝ) := hα_T ▸ hα_anti (NNReal.coe_le_coe.mpr hut)
      have hI_nn : 0 ≤ κ * ∫ r in (0 : ℝ)..(u : ℝ), R r.toNNReal ω :=
        mul_nonneg hκ (intervalIntegral.integral_nonneg u.coe_nonneg fun r _ ↦ hω r.toNNReal)
      have hA_le1 : A_proc (u : ℝ) ω ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have he_pos : 0 < expNegTest (β (u : ℝ)) (R u ω) := by
        rw [expNegTest_apply]
        exact Real.exp_pos _
      have he_le1 : expNegTest (β (u : ℝ)) (R u ω) ≤ 1 := by
        rw [expNegTest_apply]
        exact Real.exp_le_one_iff.mpr (by nlinarith [(hβ_bounds (u : ℝ)).1, hω u])
      dsimp only [Y]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le he_pos.le)]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le he_le1).trans hA_le1
    have hY_int : ∀ u ≤ t, Integrable (Y u) (P x) := fun u hut ↦
      Integrable.of_bound (hY_sm u).aestronglyMeasurable 1 (hY_bd u hut)
    obtain ⟨hp_grid, hsum_grid, htend_grid⟩ := uniformGrid_Ico_props hT_pos
    let δ (n : ℕ) : ℝ := T / ((n : ℝ) + 1)
    let k_fn (n : ℕ) (r : ℝ) : ℕ := min n ⌊r / δ n⌋₊
    let p_fn (n : ℕ) (k : ℕ) : ℝ := (k : ℝ) * δ n
    let τ_fn (n k : ℕ) : ℝ≥0 := (p_fn n k).toNNReal
    have hp_nonneg : ∀ (n k : ℕ), 0 ≤ p_fn n k := fun n k ↦
      mul_nonneg k.cast_nonneg (div_pos hT_pos (by positivity)).le
    have hτ_coe : ∀ (n k : ℕ), (τ_fn n k : ℝ) = p_fn n k := fun n k ↦
      Real.coe_toNNReal _ (hp_nonneg n k)
    have hτ_zero : ∀ n : ℕ, τ_fn n 0 = 0 := fun n ↦ by simp [τ_fn, p_fn]
    have hτ_end : ∀ n : ℕ, τ_fn n (n + 1) = t := fun n ↦ by
      apply NNReal.coe_injective
      rw [hτ_coe n (n + 1)]
      dsimp only [p_fn, δ, T]
      push_cast
      field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]
    let S1 (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (n + 1),
      (A_proc (p_fn n (k + 1)) ω - A_proc (p_fn n k) ω) *
        expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)
    let S2 (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (n + 1),
      A_proc (p_fn n k) ω *
        (expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) -
          expNegTest (β (p_fn n k)) (R (τ_fn n (k + 1)) ω))
    let S3 (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ Finset.range (n + 1),
      A_proc (p_fn n k) ω *
        ∫ r in (p_fn n k)..(p_fn n (k + 1)),
          cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)
    have hS_sm : ∀ n : ℕ, StronglyMeasurable (fun ω ↦ S1 n ω + S2 n ω + S3 n ω) := fun n ↦ by
      have hA_sm_k : ∀ k : ℕ, StronglyMeasurable (fun ω ↦ A_proc (p_fn n k) ω) := fun k ↦ by
        have heq : (fun ω ↦ A_proc (p_fn n k) ω) =
            fun ω ↦ Real.exp (-α (p_fn n k) -
              κ * ∫ r in (0 : ℝ)..(τ_fn n k : ℝ), R r.toNNReal ω) := by
          simp_rw [A_proc, hτ_coe n k]
        rw [heq]
        exact Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_const.sub (((hadp_I (τ_fn n k)).mono (ℱ.le _)).const_mul κ))
      have hfn_eq : (fun ω ↦ S1 n ω + S2 n ω + S3 n ω) =
          ∑ k ∈ Finset.range (n + 1), fun ω ↦
            (A_proc (p_fn n (k + 1)) ω - A_proc (p_fn n k) ω) *
              expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) +
            A_proc (p_fn n k) ω *
              (expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) -
                expNegTest (β (p_fn n k)) (R (τ_fn n (k + 1)) ω)) +
            A_proc (p_fn n k) ω *
              ∫ r in (p_fn n k)..(p_fn n (k + 1)),
                cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω) := by
        funext ω
        dsimp only [S1, S2, S3]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        simp [Finset.sum_apply]
      rw [hfn_eq]
      refine Finset.stronglyMeasurable_sum (Finset.range (n + 1)) fun k _ ↦ ?_
      have ht1 : StronglyMeasurable (fun ω ↦ (A_proc (p_fn n (k + 1)) ω - A_proc (p_fn n k) ω) *
          expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)) :=
        ((hA_sm_k (k + 1)).sub (hA_sm_k k)).mul
          ((contDiff_expNegTest _ (n := 2)).continuous.comp_stronglyMeasurable
            ((hmarkov.stronglyAdapted _).mono (ℱ.le _)))
      have ht2 : StronglyMeasurable (fun ω ↦ A_proc (p_fn n k) ω *
          (expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) -
            expNegTest (β (p_fn n k)) (R (τ_fn n (k + 1)) ω))) :=
        (hA_sm_k k).mul (((contDiff_expNegTest _ (n := 2)).continuous.comp_stronglyMeasurable
          ((hmarkov.stronglyAdapted _).mono (ℱ.le _))).sub
          ((contDiff_expNegTest _ (n := 2)).continuous.comp_stronglyMeasurable
            ((hmarkov.stronglyAdapted _).mono (ℱ.le _))))
      let b_k : ℝ := β (p_fn n k)
      have hLb_cont : Continuous (cbiGenerator params (expNegTest b_k)) := by
        rw [funext (cbiGenerator_expNegTest params b_k), expNegTest_def]
        fun_prop
      let Z_k : ℝ≥0 → Ω → ℝ := fun u ω ↦ cbiGenerator params (expNegTest b_k) (R u ω)
      have hadp_Z : StronglyAdapted ℱ Z_k := fun u ↦
        hLb_cont.comp_stronglyMeasurable (hmarkov.stronglyAdapted u)
      have hrc_Z : ∀ ω, IsRightContinuous (fun u : ℝ≥0 ↦ Z_k u ω) := fun ω u ↦
        hLb_cont.continuousAt.comp_continuousWithinAt ((hmarkov.isCadlag ω).isRightContinuous u)
      have hadp_IZ := (hadp_Z.isStronglyProgressive_of_isRightContinuous hrc_Z)
        |>.stronglyAdapted_timeIntegral
      have hdiff_I : (fun ω ↦ ∫ r in (p_fn n k)..(p_fn n (k + 1)), Z_k r.toNNReal ω) =
          fun ω ↦ (∫ r in (0 : ℝ)..(τ_fn n (k + 1) : ℝ), Z_k r.toNNReal ω) -
            ∫ r in (0 : ℝ)..(τ_fn n k : ℝ), Z_k r.toNNReal ω := funext fun ω ↦ by
        rw [hτ_coe n (k + 1), hτ_coe n k]
        exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω) 0 (p_fn n k))
          (intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω)
            (p_fn n k) (p_fn n (k + 1))))
      have ht3 : StronglyMeasurable (fun ω ↦ A_proc (p_fn n k) ω *
          ∫ r in (p_fn n k)..(p_fn n (k + 1)), Z_k r.toNNReal ω) :=
        (hA_sm_k k).mul (hdiff_I ▸ (((hadp_IZ (τ_fn n (k + 1))).mono (ℱ.le _)).sub
          ((hadp_IZ (τ_fn n k)).mono (ℱ.le _))))
      exact (ht1.add ht2).add ht3
    have hβ_ftc : ∀ (a b y : ℝ), 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ y →
        expNegTest (β b) y - expNegTest (β a) y =
          ∫ r in a..b, (κ + params.branchingMechanism (β r)) * y *
            Real.exp (-β r * y) := fun a b y ha hab hb _hy ↦ by
      have hd : ∀ r ∈ Ioo a b, HasDerivAt (fun s ↦ Real.exp (-β s * y))
          ((κ + params.branchingMechanism (β r)) * y * Real.exp (-β r * y)) r := fun r hr ↦
        ((((hβ_deriv r ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩).neg).mul_const y).exp).congr_deriv
          (by
            simp only [Pi.neg_apply]
            ring)
      have hc_int : Continuous (fun r ↦
          (κ + params.branchingMechanism (β r)) * y * Real.exp (-β r * y)) :=
        ((continuous_const.add
          (params.continuousOn_branchingMechanism.comp_continuous hβ_cont
            fun s ↦ hm₀_pos.le.trans (hβ_bounds s).1)).mul continuous_const).mul
          (Real.continuous_exp.comp (hβ_cont.neg.mul continuous_const))
      have hcont_exp : ContinuousOn (fun s ↦ Real.exp (-β s * y)) (Icc a b) :=
        (Real.continuous_exp.comp (hβ_cont.neg.mul continuous_const)).continuousOn
      rw [expNegTest_apply, expNegTest_apply]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont_exp hd
        (hc_int.intervalIntegrable a b)).symm
    let C2 : ℝ := (κ + R_max) / m₀
    let C3 : ℝ := R_max / m₀ + F_max
    have hC2_nn : 0 ≤ C2 := div_nonneg (add_nonneg hκ hR_max_pos.le) hm₀_pos.le
    have hC3_nn : 0 ≤ C3 := add_nonneg (div_nonneg hR_max_pos.le hm₀_pos.le) hF_max_nn
    have hL_exp_bd : ∀ (r y : ℝ), 0 ≤ y →
        |cbiGenerator params (expNegTest (β r)) y| ≤ C3 := fun r y hy ↦ by
      rw [cbiGenerator_expNegTest, expNegTest_apply, abs_mul, abs_neg,
        abs_of_pos (Real.exp_pos _)]
      have hsum_le :
          |params.branchingMechanism (β r) * y + params.immigrationMechanism (β r)| ≤
            R_max * y + F_max := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (hF_le _ (hβ_bounds r)))
        rw [abs_mul, abs_of_nonneg hy]
        exact mul_le_mul_of_nonneg_right (hR_le _ (hβ_bounds r)) hy
      have hy_bd : y * Real.exp (-β r * y) ≤ 1 / m₀ :=
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [(hβ_bounds r).1])) hy).trans
          (mul_exp_neg_le_inv hm₀_pos hy)
      have he_le1 : Real.exp (-β r * y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(hβ_bounds r).1, hm₀_pos])
      calc |params.branchingMechanism (β r) * y + params.immigrationMechanism (β r)| *
            Real.exp (-β r * y)
          ≤ (R_max * y + F_max) * Real.exp (-β r * y) :=
            mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le
        _ = R_max * (y * Real.exp (-β r * y)) + F_max * Real.exp (-β r * y) := by ring
        _ ≤ R_max * (1 / m₀) + F_max * 1 := add_le_add
            (mul_le_mul_of_nonneg_left hy_bd hR_max_pos.le)
            (mul_le_mul_of_nonneg_left he_le1 hF_max_nn)
        _ = C3 := by
            dsimp only [C3]
            ring
    let C_unif : ℝ := 2 + T * (C2 + C3)
    have hS_bd_ae : ∀ n : ℕ, ∀ᵐ ω ∂(P x), ‖S1 n ω + S2 n ω + S3 n ω‖ ≤ C_unif := fun n ↦ by
      filter_upwards [hmarkov.ae_nonneg hx] with ω hω
      have hA_Icc : ∀ u ∈ Icc 0 T, 0 ≤ A_proc u ω ∧ A_proc u ω ≤ 1 := fun u hu ↦ by
        have hα_nn : 0 ≤ α u := hα_T ▸ hα_anti hu.2
        have hI_nn : 0 ≤ κ * ∫ r in (0 : ℝ)..u, R r.toNNReal ω :=
          mul_nonneg hκ (intervalIntegral.integral_nonneg hu.1 fun r _ ↦ hω r.toNNReal)
        exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith)⟩
      let I_fn (u : ℝ) : ℝ := κ * ∫ r in (0 : ℝ)..u, R r.toNNReal ω
      have hI_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → I_fn a ≤ I_fn b := fun {a b} ha hab ↦ by
        refine mul_le_mul_of_nonneg_left ?_ hκ
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_cadlag_fk continuous_id (hmarkov.isCadlag ω) 0 a)
          (intervalIntegrable_comp_cadlag_fk continuous_id (hmarkov.isCadlag ω) a b)
        dsimp only [id_eq] at hadj
        have hpos_ab : 0 ≤ ∫ r in a..b, R r.toNNReal ω :=
          intervalIntegral.integral_nonneg hab fun r _ ↦ hω r.toNNReal
        linarith
      have hS1_le : |S1 n ω| ≤ 2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm_le : ∀ k ∈ Finset.range (n + 1),
            |(A_proc (p_fn n (k + 1)) ω - A_proc (p_fn n k) ω) *
              expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)| ≤
            (Real.exp (-α (p_fn n (k + 1))) - Real.exp (-α (p_fn n k))) +
              (Real.exp (-I_fn (p_fn n k)) - Real.exp (-I_fn (p_fn n (k + 1)))) :=
          fun k hk ↦ by
            have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hstep := hp_grid n k hk_le
            have he_le1 : |expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)| ≤ 1 := by
              rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr
                (by nlinarith [(hβ_bounds (p_fn n (k + 1))).1, hω (τ_fn n (k + 1))])
            rw [abs_mul]
            refine (mul_le_of_le_one_right (abs_nonneg _) he_le1).trans ?_
            have hsplit : A_proc (p_fn n (k + 1)) ω - A_proc (p_fn n k) ω =
                (Real.exp (-α (p_fn n (k + 1))) - Real.exp (-α (p_fn n k))) *
                  Real.exp (-I_fn (p_fn n (k + 1))) +
                Real.exp (-α (p_fn n k)) *
                  (Real.exp (-I_fn (p_fn n (k + 1))) - Real.exp (-I_fn (p_fn n k))) := by
              dsimp only [A_proc, I_fn]
              simp_rw [sub_eq_add_neg, Real.exp_add]
              ring
            have hd_α : 0 ≤ Real.exp (-α (p_fn n (k + 1))) - Real.exp (-α (p_fn n k)) :=
              sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg (hα_anti hstep.1)))
            have hd_I : 0 ≤ Real.exp (-I_fn (p_fn n k)) - Real.exp (-I_fn (p_fn n (k + 1))) :=
              sub_nonneg.mpr (Real.exp_le_exp.mpr
                (neg_le_neg (hI_mono (hp_nonneg n k) hstep.1)))
            have he_I1 : Real.exp (-I_fn (p_fn n (k + 1))) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by
                have h0 : I_fn 0 = 0 := by simp [I_fn]
                rw [← h0]
                exact hI_mono le_rfl (hp_nonneg n (k + 1))))
            have he_α1 : Real.exp (-α (p_fn n k)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (neg_nonpos.mpr
                (hα_T ▸ hα_anti (hstep.1.trans hstep.2)))
            rw [hsplit]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg hd_α, abs_of_pos (Real.exp_pos _)]
              exact mul_le_of_le_one_right hd_α he_I1
            · rw [abs_mul, abs_of_pos (Real.exp_pos _),
                show Real.exp (-I_fn (p_fn n (k + 1))) - Real.exp (-I_fn (p_fn n k)) =
                  -(Real.exp (-I_fn (p_fn n k)) - Real.exp (-I_fn (p_fn n (k + 1)))) by ring,
                abs_neg, abs_of_nonneg hd_I]
              exact mul_le_of_le_one_left hd_I he_α1
        have hsum_le := Finset.sum_le_sum hterm_le
        rw [Finset.sum_add_distrib,
          Finset.sum_range_sub (fun k ↦ Real.exp (-α (p_fn n k))),
          Finset.sum_range_sub' (fun k ↦ Real.exp (-I_fn (p_fn n k)))] at hsum_le
        have hpn_T : p_fn n (n + 1) = T := by
          rw [← hτ_coe n (n + 1), hτ_end n]
        have hp0_0 : p_fn n 0 = 0 := by simp [p_fn]
        rw [hpn_T, hp0_0, hα_T, neg_zero, Real.exp_zero] at hsum_le
        have hI0 : I_fn 0 = 0 := by simp [I_fn]
        rw [hI0, neg_zero, Real.exp_zero] at hsum_le
        linarith [Real.exp_pos (-α 0), Real.exp_pos (-I_fn T)]
      have hsum_len : ∑ k ∈ Finset.range (n + 1), (p_fn n (k + 1) - p_fn n k) = T := by
        rw [Finset.sum_range_sub (p_fn n)]
        have hpn_T : p_fn n (n + 1) = T := by rw [← hτ_coe n (n + 1), hτ_end n]
        simp [hpn_T, p_fn]
      have hS2_le : |S2 n ω| ≤ T * C2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ Finset.range (n + 1),
              |A_proc (p_fn n k) ω *
                (expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) -
                  expNegTest (β (p_fn n k)) (R (τ_fn n (k + 1)) ω))|
            ≤ ∑ k ∈ Finset.range (n + 1), (p_fn n (k + 1) - p_fn n k) * C2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hstep := hp_grid n k hk_le
              have hA_b := hA_Icc (p_fn n k) ⟨hp_nonneg n k, hstep.1.trans hstep.2⟩
              rw [abs_mul, abs_of_nonneg hA_b.1]
              refine (mul_le_of_le_one_left (abs_nonneg _) hA_b.2).trans ?_
              rw [hβ_ftc (p_fn n k) (p_fn n (k + 1)) (R (τ_fn n (k + 1)) ω)
                (hp_nonneg n k) hstep.1 hstep.2 (hω _)]
              refine (intervalIntegral.abs_integral_le_integral_abs hstep.1).trans ?_
              have hc_int : Continuous (fun r ↦
                  |(κ + params.branchingMechanism (β r)) * R (τ_fn n (k + 1)) ω *
                    Real.exp (-β r * R (τ_fn n (k + 1)) ω)|) :=
                Continuous.abs (((continuous_const.add
                  (params.continuousOn_branchingMechanism.comp_continuous hβ_cont
                    fun s ↦ hm₀_pos.le.trans (hβ_bounds s).1)).mul continuous_const).mul
                  (Real.continuous_exp.comp (hβ_cont.neg.mul continuous_const)))
              calc ∫ r in (p_fn n k)..(p_fn n (k + 1)),
                    |(κ + params.branchingMechanism (β r)) * R (τ_fn n (k + 1)) ω *
                      Real.exp (-β r * R (τ_fn n (k + 1)) ω)|
                  ≤ ∫ _ in (p_fn n k)..(p_fn n (k + 1)), C2 :=
                    intervalIntegral.integral_mono_on hstep.1
                      (hc_int.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
                      fun r _ ↦ by
                        rw [abs_mul, abs_mul, abs_of_nonneg (hω _), abs_of_pos (Real.exp_pos _),
                          mul_assoc]
                        have h1 : |κ + params.branchingMechanism (β r)| ≤ κ + R_max :=
                          (abs_add_le _ _).trans
                            (add_le_add (abs_of_nonneg hκ).le (hR_le _ (hβ_bounds r)))
                        have h2 : R (τ_fn n (k + 1)) ω *
                            Real.exp (-β r * R (τ_fn n (k + 1)) ω) ≤ 1 / m₀ :=
                          (mul_le_mul_of_nonneg_left
                            (Real.exp_le_exp.mpr
                              (by nlinarith [(hβ_bounds r).1, hω (τ_fn n (k + 1))]))
                            (hω _)).trans (mul_exp_neg_le_inv hm₀_pos (hω _))
                        exact (mul_le_mul h1 h2 (by positivity [hω (τ_fn n (k + 1))])
                          (add_nonneg hκ hR_max_pos.le)).trans_eq (div_eq_mul_one_div _ _).symm
                _ = (p_fn n (k + 1) - p_fn n k) * C2 := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = T * C2 := by rw [← Finset.sum_mul, hsum_len]
      have hS3_le : |S3 n ω| ≤ T * C3 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ k ∈ Finset.range (n + 1),
              |A_proc (p_fn n k) ω *
                ∫ r in (p_fn n k)..(p_fn n (k + 1)),
                  cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)|
            ≤ ∑ k ∈ Finset.range (n + 1), (p_fn n (k + 1) - p_fn n k) * C3 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hstep := hp_grid n k hk_le
              have hA_b := hA_Icc (p_fn n k) ⟨hp_nonneg n k, hstep.1.trans hstep.2⟩
              rw [abs_mul, abs_of_nonneg hA_b.1]
              refine (mul_le_of_le_one_left (abs_nonneg _) hA_b.2).trans ?_
              have hLb_cont : Continuous (cbiGenerator params (expNegTest (β (p_fn n k)))) := by
                rw [funext (cbiGenerator_expNegTest params (β (p_fn n k))), expNegTest_def]
                fun_prop
              refine (intervalIntegral.abs_integral_le_integral_abs hstep.1).trans ?_
              calc ∫ r in (p_fn n k)..(p_fn n (k + 1)),
                    |cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)|
                  ≤ ∫ _ in (p_fn n k)..(p_fn n (k + 1)), C3 :=
                    intervalIntegral.integral_mono_on hstep.1
                      ((intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω) _ _).abs)
                      (continuous_const.intervalIntegrable _ _)
                      fun r _ ↦ hL_exp_bd (p_fn n k) _ (hω r.toNNReal)
                _ = (p_fn n (k + 1) - p_fn n k) * C3 := by
                    rw [intervalIntegral.integral_const, smul_eq_mul]
          _ = T * C3 := by rw [← Finset.sum_mul, hsum_len]
      rw [Real.norm_eq_abs]
      dsimp only [C_unif]
      linarith [abs_add_le (S1 n ω + S2 n ω) (S3 n ω), abs_add_le (S1 n ω) (S2 n ω)]
    have hS_tend_ae : ∀ᵐ ω ∂(P x), Tendsto (fun n ↦ S1 n ω + S2 n ω + S3 n ω) atTop (𝓝 0) := by
      filter_upwards [hmarkov.ae_nonneg hx] with ω hω
      have hdisc_all : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
          Continuous (fun u ↦ A_proc u ω) ∧
          A_proc b ω - A_proc a ω =
            ∫ r in a..b, (fα r - κ * R r.toNNReal ω) * A_proc r ω := fun {a b} ha hab ↦
        discount_sub_eq_integral_of_isCadlag (hmarkov.isCadlag ω) hfα_cont hα_deriv κ ha hab
      have hA_cont_ω : Continuous (fun u ↦ A_proc u ω) := (hdisc_all le_rfl le_rfl).1
      let g_tot (n k : ℕ) (r : ℝ) : ℝ :=
        (fα r - κ * R r.toNNReal ω) * A_proc r ω *
            expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) +
          A_proc (p_fn n k) ω * ((κ + params.branchingMechanism (β r)) *
            R (τ_fn n (k + 1)) ω * Real.exp (-β r * R (τ_fn n (k + 1)) ω)) +
          A_proc (p_fn n k) ω *
            cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)
      obtain ⟨Cx, hCx_pos, hCx⟩ :=
        (isBounded_image_Iic_of_isCadlag (hmarkov.isCadlag ω) t).exists_pos_norm_le
      have hR_le_Cx : ∀ u ≤ t, R u ω ≤ Cx := fun u hut ↦ by
        have hm := hCx (R u ω) ⟨u, hut, rfl⟩
        rwa [Real.norm_of_nonneg (hω u)] at hm
      have hg_meas : ∀ (n k : ℕ), StronglyMeasurable (g_tot n k) := fun n k ↦ by
        have hgR_sm : StronglyMeasurable (fun r : ℝ ↦ R r.toNNReal ω) :=
          (stronglyMeasurable_of_isRightContinuous
            (hmarkov.isCadlag ω).isRightContinuous).comp_measurable
            continuous_real_toNNReal.measurable
        have hLb_cont : Continuous (cbiGenerator params (expNegTest (β (p_fn n k)))) := by
          rw [funext (cbiGenerator_expNegTest params (β (p_fn n k))), expNegTest_def]
          fun_prop
        have hc2 : Continuous (fun r : ℝ ↦ A_proc (p_fn n k) ω *
            ((κ + params.branchingMechanism (β r)) * R (τ_fn n (k + 1)) ω *
              Real.exp (-β r * R (τ_fn n (k + 1)) ω))) :=
          continuous_const.mul (((continuous_const.add
            (params.continuousOn_branchingMechanism.comp_continuous hβ_cont
              fun s ↦ hm₀_pos.le.trans (hβ_bounds s).1)).mul continuous_const).mul
            (Real.continuous_exp.comp (hβ_cont.neg.mul continuous_const)))
        exact (((hfα_cont.stronglyMeasurable.sub (hgR_sm.const_mul κ)).mul
          hA_cont_ω.stronglyMeasurable).mul_const _).add hc2.stronglyMeasurable |>.add
          ((hLb_cont.stronglyMeasurable.comp_measurable hgR_sm.measurable).const_mul _)
      let C_ω : ℝ := (F_max + κ * Cx) + C2 + C3
      have hg_bd : ∀ (n : ℕ), ∀ k ≤ n, ∀ r ∈ Icc 0 T, |g_tot n k r| ≤ C_ω :=
        fun n k hk_le r hr ↦ by
          have hstep := hp_grid n k hk_le
          have hA_r : 0 ≤ A_proc r ω ∧ A_proc r ω ≤ 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
              have h1 : 0 ≤ α r := hα_T ▸ hα_anti hr.2
              have h2 : 0 ≤ κ * ∫ u in (0 : ℝ)..r, R u.toNNReal ω :=
                mul_nonneg hκ (intervalIntegral.integral_nonneg hr.1 fun u _ ↦ hω u.toNNReal)
              linarith)⟩
          have hA_pk : 0 ≤ A_proc (p_fn n k) ω ∧ A_proc (p_fn n k) ω ≤ 1 :=
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by
              have h1 : 0 ≤ α (p_fn n k) := hα_T ▸ hα_anti (hstep.1.trans hstep.2)
              have h2 : 0 ≤ κ * ∫ u in (0 : ℝ)..(p_fn n k), R u.toNNReal ω :=
                mul_nonneg hκ (intervalIntegral.integral_nonneg (hp_nonneg n k)
                  fun u _ ↦ hω u.toNNReal)
              linarith)⟩
          have hr_t : r.toNNReal ≤ t := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]
            exact hr.2
          have hb1 : |(fα r - κ * R r.toNNReal ω) * A_proc r ω *
              expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)| ≤ F_max + κ * Cx := by
            have he1 : |expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)| ≤ 1 := by
              rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_one_iff.mpr
                (by nlinarith [(hβ_bounds (p_fn n (k + 1))).1, hω (τ_fn n (k + 1))])
            rw [abs_mul, abs_mul, abs_of_nonneg hA_r.1]
            refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) hA_r.1) he1).trans
              ((mul_le_of_le_one_right (abs_nonneg _) hA_r.2).trans ?_)
            refine (abs_sub_le_add_abs _ _).trans (add_le_add (hF_le _ (hβ_bounds r)) ?_)
            rw [abs_mul, abs_of_nonneg hκ, abs_of_nonneg (hω _)]
            exact mul_le_mul_of_nonneg_left (hR_le_Cx _ hr_t) hκ
          have hb2 : |A_proc (p_fn n k) ω * ((κ + params.branchingMechanism (β r)) *
              R (τ_fn n (k + 1)) ω * Real.exp (-β r * R (τ_fn n (k + 1)) ω))| ≤ C2 := by
            rw [abs_mul, abs_of_nonneg hA_pk.1]
            refine (mul_le_of_le_one_left (abs_nonneg _) hA_pk.2).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (hω _), abs_of_pos (Real.exp_pos _), mul_assoc]
            have h1 : |κ + params.branchingMechanism (β r)| ≤ κ + R_max :=
              (abs_add_le _ _).trans (add_le_add (abs_of_nonneg hκ).le (hR_le _ (hβ_bounds r)))
            have h2 : R (τ_fn n (k + 1)) ω *
                Real.exp (-β r * R (τ_fn n (k + 1)) ω) ≤ 1 / m₀ :=
              (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by nlinarith [(hβ_bounds r).1, hω (τ_fn n (k + 1))]))
                (hω _)).trans (mul_exp_neg_le_inv hm₀_pos (hω _))
            exact (mul_le_mul h1 h2 (by positivity [hω (τ_fn n (k + 1))])
              (add_nonneg hκ hR_max_pos.le)).trans_eq (div_eq_mul_one_div _ _).symm
          have hb3 : |A_proc (p_fn n k) ω *
              cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)| ≤ C3 := by
            rw [abs_mul, abs_of_nonneg hA_pk.1]
            exact (mul_le_of_le_one_left (abs_nonneg _) hA_pk.2).trans
              (hL_exp_bd (p_fn n k) _ (hω _))
          dsimp only [g_tot, C_ω]
          linarith [abs_add_le
            ((fα r - κ * R r.toNNReal ω) * A_proc r ω *
                expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) +
              A_proc (p_fn n k) ω * ((κ + params.branchingMechanism (β r)) *
                R (τ_fn n (k + 1)) ω * Real.exp (-β r * R (τ_fn n (k + 1)) ω)))
            (A_proc (p_fn n k) ω *
              cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)),
            abs_add_le
              ((fα r - κ * R r.toNNReal ω) * A_proc r ω *
                expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω))
              (A_proc (p_fn n k) ω * ((κ + params.branchingMechanism (β r)) *
                R (τ_fn n (k + 1)) ω * Real.exp (-β r * R (τ_fn n (k + 1)) ω)))]
      have hg_int : ∀ n : ℕ, ∀ k ∈ Finset.range (n + 1),
          IntervalIntegrable (g_tot n k) volume (p_fn n k) (p_fn n (k + 1)) := fun n k hk ↦ by
        have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hstep := hp_grid n k hk_le
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hstep.1]
        refine IntegrableOn.of_bound measure_Ioc_lt_top (hg_meas n k).aestronglyMeasurable C_ω ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs]
        exact hg_bd n k hk_le r ⟨(hp_nonneg n k).trans hr.1.le, hr.2.trans hstep.2⟩
      have hS_eq_int : ∀ n : ℕ,
          S1 n ω + S2 n ω + S3 n ω = ∫ r in Ico 0 T, g_tot n (k_fn n r) r := fun n ↦ by
        rw [← hsum_grid n (g_tot n) (hg_int n)]
        have hS1_rw : S1 n ω = ∑ k ∈ Finset.range (n + 1),
            ∫ r in (p_fn n k)..(p_fn n (k + 1)),
              (fα r - κ * R r.toNNReal ω) * A_proc r ω *
                expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [(hdisc_all (hp_nonneg n k) (hp_grid n k hk_le).1).2,
              ← intervalIntegral.integral_mul_const]
        have hS2_rw : S2 n ω = ∑ k ∈ Finset.range (n + 1),
            ∫ r in (p_fn n k)..(p_fn n (k + 1)),
              A_proc (p_fn n k) ω * ((κ + params.branchingMechanism (β r)) *
                R (τ_fn n (k + 1)) ω * Real.exp (-β r * R (τ_fn n (k + 1)) ω)) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            have hstep := hp_grid n k hk_le
            rw [hβ_ftc (p_fn n k) (p_fn n (k + 1)) (R (τ_fn n (k + 1)) ω)
              (hp_nonneg n k) hstep.1 hstep.2 (hω _), ← intervalIntegral.integral_const_mul]
        have hS3_rw : S3 n ω = ∑ k ∈ Finset.range (n + 1),
            ∫ r in (p_fn n k)..(p_fn n (k + 1)),
              A_proc (p_fn n k) ω *
                cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω) :=
          Finset.sum_congr rfl fun k _ ↦ (intervalIntegral.integral_const_mul _ _).symm
        rw [hS1_rw, hS2_rw, hS3_rw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hstep := hp_grid n k hk_le
        have hi1 : IntervalIntegrable (fun r ↦ (fα r - κ * R r.toNNReal ω) * A_proc r ω *
            expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)) volume
            (p_fn n k) (p_fn n (k + 1)) := by
          obtain ⟨CA, _, hCA⟩ := (isCompact_Icc.image_of_continuousOn
            (hA_cont_ω.continuousOn : ContinuousOn (fun u ↦ A_proc u ω) (Icc 0 T))).isBounded
            |>.exists_pos_norm_le
          have hgR_sm : StronglyMeasurable (fun r : ℝ ↦ R r.toNNReal ω) :=
            (stronglyMeasurable_of_isRightContinuous
              (hmarkov.isCadlag ω).isRightContinuous).comp_measurable
              continuous_real_toNNReal.measurable
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hstep.1]
          refine IntegrableOn.of_bound measure_Ioc_lt_top
            (((hfα_cont.stronglyMeasurable.sub (hgR_sm.const_mul κ)).mul
              hA_cont_ω.stronglyMeasurable).mul_const _).aestronglyMeasurable
            ((F_max + κ * Cx) * CA) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hr_Icc : r ∈ Icc 0 T := ⟨(hp_nonneg n k).trans hr.1.le, hr.2.trans hstep.2⟩
          have hr_t : r.toNNReal ≤ t := by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr_Icc.1]
            exact hr_Icc.2
          have he1 : |expNegTest (β (p_fn n (k + 1))) (R (τ_fn n (k + 1)) ω)| ≤ 1 := by
            rw [expNegTest_apply, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr
              (by nlinarith [(hβ_bounds (p_fn n (k + 1))).1, hω (τ_fn n (k + 1))])
          have hAs : |A_proc r ω| ≤ CA := by
            simpa [Real.norm_eq_abs] using hCA (A_proc r ω) ⟨r, hr_Icc, rfl⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) he1).trans ?_
          have h1 : |fα r - κ * R r.toNNReal ω| ≤ F_max + κ * Cx := by
            refine (abs_sub_le_add_abs _ _).trans (add_le_add (hF_le _ (hβ_bounds r)) ?_)
            rw [abs_mul, abs_of_nonneg hκ, abs_of_nonneg (hω _)]
            exact mul_le_mul_of_nonneg_left (hR_le_Cx _ hr_t) hκ
          exact mul_le_mul h1 hAs (abs_nonneg _)
            ((abs_nonneg (fα r - κ * R r.toNNReal ω)).trans h1)
        have hi2 : IntervalIntegrable (fun r ↦ A_proc (p_fn n k) ω *
            ((κ + params.branchingMechanism (β r)) * R (τ_fn n (k + 1)) ω *
              Real.exp (-β r * R (τ_fn n (k + 1)) ω))) volume (p_fn n k) (p_fn n (k + 1)) :=
          (continuous_const.mul (((continuous_const.add
            (params.continuousOn_branchingMechanism.comp_continuous hβ_cont
              fun s ↦ hm₀_pos.le.trans (hβ_bounds s).1)).mul continuous_const).mul
            (Real.continuous_exp.comp (hβ_cont.neg.mul continuous_const)))).intervalIntegrable _ _
        have hLb_cont : Continuous (cbiGenerator params (expNegTest (β (p_fn n k)))) := by
          rw [funext (cbiGenerator_expNegTest params (β (p_fn n k))), expNegTest_def]
          fun_prop
        have hi3 : IntervalIntegrable (fun r ↦ A_proc (p_fn n k) ω *
            cbiGenerator params (expNegTest (β (p_fn n k))) (R r.toNNReal ω)) volume
            (p_fn n k) (p_fn n (k + 1)) :=
          (intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω) _ _).const_mul _
        rw [← intervalIntegral.integral_add hi1 hi2,
          ← intervalIntegral.integral_add (hi1.add hi2) hi3]
      simp_rw [hS_eq_int]
      have hlim := tendsto_integral_filter_of_dominated_convergence
        (l := atTop) (F := fun n r ↦ g_tot n (k_fn n r) r) (fun _ ↦ C_ω)
        (Eventually.of_forall fun n ↦ by
          have hk_meas : Measurable (k_fn n) :=
            Measurable.min measurable_const ((show Monotone (Nat.floor : ℝ → ℕ) from
              fun _ _ h ↦ Nat.floor_mono h).measurable.comp (measurable_id.div_const _))
          have hsum_sm : StronglyMeasurable (fun r : ℝ ↦
              ∑ k ∈ Finset.range (n + 1), if k_fn n r = k then g_tot n k r else 0) := by
            have hfn_eq : (fun r : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
                if k_fn n r = k then g_tot n k r else 0) =
                ∑ k ∈ Finset.range (n + 1),
                  fun r : ℝ ↦ if k_fn n r ∈ ({k} : Set ℕ) then g_tot n k r else 0 := by
              funext r
              simp [Finset.sum_apply]
            rw [hfn_eq]
            exact Finset.stronglyMeasurable_sum (Finset.range (n + 1)) fun k _ ↦
              StronglyMeasurable.ite (hk_meas (measurableSet_singleton k))
                (hg_meas n k) stronglyMeasurable_const
          refine hsum_sm.aestronglyMeasurable.congr (ae_of_all _ fun r ↦ ?_)
          have hmem : k_fn n r ∈ Finset.range (n + 1) :=
            Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_left _ _))
          simp [Finset.sum_ite_eq, hmem])
        (Eventually.of_forall fun n ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
          rw [Real.norm_eq_abs]
          exact hg_bd n (k_fn n r) (min_le_left _ _) r ⟨hr.1, hr.2.le⟩)
        (integrableOn_const (measure_Ico_lt_top (μ := volume)).ne)
        (f := fun _ ↦ (0 : ℝ)) ?_
      · simpa using hlim
      · filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
        obtain ⟨hp_lim, hq_lim, hτq_lim⟩ := htend_grid r hr
        have hR_rc : ContinuousWithinAt (fun t ↦ R t ω) (Ici r.toNNReal) r.toNNReal := by
          rw [Metric.continuousWithinAt_iff]
          intro ε hε
          obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp
            ((hmarkov.isCadlag ω).isRightContinuous r.toNNReal) ε hε
          refine ⟨δ, hδ, fun t ht hd ↦ ?_⟩
          rcases eq_or_lt_of_le (mem_Ici.mp ht) with rfl | hgt
          · simpa using hε
          · exact h hgt hd
        have hR_lim : Tendsto (fun n ↦ R (τ_fn n (k_fn n r + 1)) ω) atTop (𝓝 (R r.toNNReal ω)) :=
          hR_rc.tendsto.comp hτq_lim
        have hβp_lim : Tendsto (fun n ↦ β (p_fn n (k_fn n r))) atTop (𝓝 (β r)) :=
          hβ_cont.continuousAt.tendsto.comp hp_lim
        have hβq_lim : Tendsto (fun n ↦ β (p_fn n (k_fn n r + 1))) atTop (𝓝 (β r)) :=
          hβ_cont.continuousAt.tendsto.comp hq_lim
        have hAp_lim : Tendsto (fun n ↦ A_proc (p_fn n (k_fn n r)) ω) atTop (𝓝 (A_proc r ω)) :=
          hA_cont_ω.continuousAt.tendsto.comp hp_lim
        have ht1 : Tendsto (fun n ↦ (fα r - κ * R r.toNNReal ω) * A_proc r ω *
            expNegTest (β (p_fn n (k_fn n r + 1))) (R (τ_fn n (k_fn n r + 1)) ω)) atTop
            (𝓝 ((fα r - κ * R r.toNNReal ω) * A_proc r ω *
              Real.exp (-β r * R r.toNNReal ω))) := by
          simp_rw [expNegTest_apply]
          exact (Real.continuous_exp.continuousAt.tendsto.comp
            (hβq_lim.neg.mul hR_lim)).const_mul _
        have ht2 : Tendsto (fun n ↦ A_proc (p_fn n (k_fn n r)) ω *
            ((κ + params.branchingMechanism (β r)) * R (τ_fn n (k_fn n r + 1)) ω *
              Real.exp (-β r * R (τ_fn n (k_fn n r + 1)) ω))) atTop
            (𝓝 (A_proc r ω * ((κ + params.branchingMechanism (β r)) * R r.toNNReal ω *
              Real.exp (-β r * R r.toNNReal ω)))) :=
          hAp_lim.mul ((hR_lim.const_mul _).mul
            (Real.continuous_exp.continuousAt.tendsto.comp (hR_lim.const_mul (-β r))))
        have hRb_lim : Tendsto (fun n ↦ params.branchingMechanism (β (p_fn n (k_fn n r))))
            atTop (𝓝 (params.branchingMechanism (β r))) :=
          (params.continuousOn_branchingMechanism (β r)
            (hm₀_pos.le.trans (hβ_bounds r).1)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβp_lim
              (Eventually.of_forall fun n ↦ hm₀_pos.le.trans (hβ_bounds _).1))
        have hFb_lim : Tendsto (fun n ↦ params.immigrationMechanism (β (p_fn n (k_fn n r))))
            atTop (𝓝 (params.immigrationMechanism (β r))) :=
          (params.continuousOn_immigrationMechanism (β r)
            (hm₀_pos.le.trans (hβ_bounds r).1)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hβp_lim
              (Eventually.of_forall fun n ↦ hm₀_pos.le.trans (hβ_bounds _).1))
        have ht3 : Tendsto (fun n ↦ A_proc (p_fn n (k_fn n r)) ω *
            cbiGenerator params (expNegTest (β (p_fn n (k_fn n r)))) (R r.toNNReal ω)) atTop
            (𝓝 (A_proc r ω * (-(params.branchingMechanism (β r) * R r.toNNReal ω + fα r) *
              Real.exp (-β r * R r.toNNReal ω)))) := by
          simp_rw [cbiGenerator_expNegTest, expNegTest_apply]
          exact hAp_lim.mul ((((hRb_lim.mul_const _).add hFb_lim).neg).mul
            (Real.continuous_exp.continuousAt.tendsto.comp (hβp_lim.neg.mul_const _)))
        have htot := (ht1.add ht2).add ht3
        have hzero_alg :
            (fα r - κ * R r.toNNReal ω) * A_proc r ω * Real.exp (-β r * R r.toNNReal ω) +
            A_proc r ω * ((κ + params.branchingMechanism (β r)) * R r.toNNReal ω *
              Real.exp (-β r * R r.toNNReal ω)) +
            A_proc r ω * (-(params.branchingMechanism (β r) * R r.toNNReal ω + fα r) *
              Real.exp (-β r * R r.toNNReal ω)) = 0 := by ring
        rwa [hzero_alg] at htot
    have hint_diff_eq : ∀ n : ℕ,
        ∫ ω, (Y t ω - Y 0 ω) ∂(P x) = ∫ ω, (S1 n ω + S2 n ω + S3 n ω) ∂(P x) := fun n ↦ by
      let D_dynk (k : ℕ) (ω : Ω) : ℝ :=
        A_clamp (τ_fn n k) ω *
          (dynkinProcess (cbiGenerator params) R (expNegTest (β (p_fn n k))) (τ_fn n (k + 1)) ω -
            dynkinProcess (cbiGenerator params) R (expNegTest (β (p_fn n k))) (τ_fn n k) ω)
      have hD_int_zero : ∀ k ∈ Finset.range (n + 1),
          Integrable (D_dynk k) (P x) ∧ ∫ ω, D_dynk k ω ∂(P x) = 0 := fun k hk ↦ by
        have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hstep_τ : τ_fn n k ≤ τ_fn n (k + 1) :=
          Real.toNNReal_mono (hp_grid n k hk_le).1
        have hβ_pos : 0 < β (p_fn n k) := hm₀_pos.trans_le (hβ_bounds _).1
        have hm_β := (hmart hx (expNegTest_mem_atsTestDomain hβ_pos)).2
        let M_k := dynkinProcess (cbiGenerator params) R (expNegTest (β (p_fn n k)))
        have hdiff_int : Integrable (M_k (τ_fn n (k + 1)) - M_k (τ_fn n k)) (P x) :=
          (hm_β.integrable _).sub (hm_β.integrable _)
        have hprod_int : Integrable (A_clamp (τ_fn n k) *
            (M_k (τ_fn n (k + 1)) - M_k (τ_fn n k))) (P x) :=
          hdiff_int.mono (((hA_clamp_sm (τ_fn n k)).mono (ℱ.le _)).aestronglyMeasurable.mul
            hdiff_int.aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by
              rw [Pi.mul_apply, norm_mul]
              exact mul_le_of_le_one_left (norm_nonneg _) (hA_clamp_bd (τ_fn n k) ω))
        refine ⟨hprod_int, ?_⟩
        have hce : (P x)[D_dynk k | ℱ (τ_fn n k)] =ᵐ[P x] 0 := by
          have hp := condExp_mul_of_stronglyMeasurable_left (hA_clamp_sm (τ_fn n k))
            hprod_int hdiff_int
          have hsub_ce := condExp_sub (m := ℱ (τ_fn n k))
            (hm_β.integrable (τ_fn n (k + 1))) (hm_β.integrable (τ_fn n k))
          have hm_ce := hm_β.condExp_ae_eq hstep_τ
          have hself_ce : (P x)[M_k (τ_fn n k) | ℱ (τ_fn n k)] = M_k (τ_fn n k) :=
            condExp_of_stronglyMeasurable (ℱ.le _) (hm_β.stronglyAdapted _) (hm_β.integrable _)
          filter_upwards [hp, hsub_ce, hm_ce] with ω hp_ω hsub_ω hm_ω
          change (P x)[(A_clamp (τ_fn n k) *
            (M_k (τ_fn n (k + 1)) - M_k (τ_fn n k))) | ℱ (τ_fn n k)] ω = 0
          rw [hp_ω, Pi.mul_apply, hsub_ω, Pi.sub_apply, hm_ω, hself_ce, sub_self, mul_zero]
        rw [← integral_condExp (ℱ.le (τ_fn n k)) (f := D_dynk k), integral_congr_ae hce]
        simp
      have hae_tel : (fun ω ↦ Y t ω - Y 0 ω) =ᵐ[P x]
          fun ω ↦ (S1 n ω + S2 n ω + S3 n ω) + ∑ k ∈ Finset.range (n + 1), D_dynk k ω := by
        filter_upwards [hmarkov.ae_nonneg hx] with ω hω
        have htel : Y t ω - Y 0 ω =
            ∑ k ∈ Finset.range (n + 1), (Y (τ_fn n (k + 1)) ω - Y (τ_fn n k) ω) := by
          rw [Finset.sum_range_sub (fun k ↦ Y (τ_fn n k) ω), hτ_end n, hτ_zero n]
        rw [htel]
        dsimp only [S1, S2, S3]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hstep := hp_grid n k hk_le
        have hA_le1 : A_proc (p_fn n k) ω ≤ 1 := Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ α (p_fn n k) := hα_T ▸ hα_anti (hstep.1.trans hstep.2)
          have h2 : 0 ≤ κ * ∫ u in (0 : ℝ)..(p_fn n k), R u.toNNReal ω :=
            mul_nonneg hκ (intervalIntegral.integral_nonneg (hp_nonneg n k)
              fun u _ ↦ hω u.toNNReal)
          linarith)
        have hclamp_k : A_clamp (τ_fn n k) ω = A_proc (p_fn n k) ω := by
          dsimp only [A_clamp]
          rw [hτ_coe n k, min_eq_right hA_le1]
        let b_k : ℝ := β (p_fn n k)
        have hLb_cont : Continuous (cbiGenerator params (expNegTest b_k)) := by
          rw [funext (cbiGenerator_expNegTest params b_k), expNegTest_def]
          fun_prop
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω) 0 (p_fn n k))
          (intervalIntegrable_comp_cadlag_fk hLb_cont (hmarkov.isCadlag ω)
            (p_fn n k) (p_fn n (k + 1)))
        dsimp only [Y, D_dynk, dynkinProcess_apply]
        rw [hclamp_k, hτ_coe n (k + 1), hτ_coe n k]
        dsimp only [b_k] at hadj
        rw [← hadj]
        ring
      have hsum_D_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (n + 1), D_dynk k ω) (P x) := by
        have hfn_eq : (fun ω ↦ ∑ k ∈ Finset.range (n + 1), D_dynk k ω) =
            ∑ k ∈ Finset.range (n + 1), D_dynk k :=
          funext fun ω ↦ (Finset.sum_apply ω _ _).symm
        rw [hfn_eq]
        exact Finset.sum_induction D_dynk (fun g ↦ Integrable g (P x)) (fun _ _ h1 h2 ↦ h1.add h2)
          (integrable_zero _ _ _) (fun k hk ↦ (hD_int_zero k hk).1)
      have hS_int : Integrable (fun ω ↦ S1 n ω + S2 n ω + S3 n ω) (P x) :=
        Integrable.of_bound (hS_sm n).aestronglyMeasurable C_unif (hS_bd_ae n)
      rw [integral_congr_ae hae_tel, integral_add hS_int hsum_D_int,
        integral_finsetSum _ fun k hk ↦ (hD_int_zero k hk).1]
      have hsum0 : ∑ k ∈ Finset.range (n + 1), ∫ ω, D_dynk k ω ∂(P x) = 0 :=
        Finset.sum_eq_zero fun k hk ↦ (hD_int_zero k hk).2
      rw [hsum0, add_zero]
    have hlim_zero : Tendsto (fun n ↦ ∫ ω, (S1 n ω + S2 n ω + S3 n ω) ∂(P x)) atTop (𝓝 0) := by
      have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ C_unif)
        (fun n ↦ (hS_sm n).aestronglyMeasurable) (integrable_const C_unif)
        hS_bd_ae hS_tend_ae
      simpa using hdct
    have hdiff_zero : ∫ ω, (Y t ω - Y 0 ω) ∂(P x) = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr hint_diff_eq) hlim_zero
    have hYt_eq_Y0 : ∫ ω, Y t ω ∂(P x) = ∫ ω, Y 0 ω ∂(P x) :=
      sub_eq_zero.mp ((integral_sub (hY_int t le_rfl)
        (hY_int 0 zero_le)).symm.trans hdiff_zero)
    have hYt_eval : ∫ ω, Y t ω ∂(P x) =
        ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) := by
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      have hβ_T : β T = lam := by
        dsimp only [β]
        rw [sub_self, hclamp_eq 0 ⟨le_rfl, hT_pos.le⟩, hσ.apply_zero]
      dsimp only [Y, A_proc, T] at hα_T hβ_T ⊢
      rw [hα_T, hβ_T, expNegTest_apply, ← Real.exp_add]
      exact congrArg Real.exp (by ring)
    have hY0_eval : ∫ ω, Y 0 ω ∂(P x) =
        Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s)) -
          σ (t : ℝ) * x) := by
      have hβ_0 : β 0 = σ T := by
        dsimp only [β]
        rw [sub_zero, hclamp_eq T ⟨hT_pos.le, le_rfl⟩]
      have hcongr : Y 0 =ᵐ[P x] fun _ ↦
          Real.exp (-(∫ s in (0 : ℝ)..T, params.immigrationMechanism (σ s)) - σ T * x) := by
        filter_upwards [hmarkov.ae_init hx] with ω hω
        dsimp only [Y, A_proc]
        rw [NNReal.coe_zero, intervalIntegral.integral_same, mul_zero, sub_zero, hα_0, hβ_0,
          expNegTest_apply, hω, ← Real.exp_add]
        exact congrArg Real.exp (by ring)
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, probReal_univ, one_mul]
    exact hYt_eval.symm.trans (hYt_eq_Y0.trans hY0_eval)

private theorem isConservative_of_pos_laplacePricing
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      IsMartingaleProblemSolution (cbiGenerator params) atsTestDomain ℱ R (P x)) :
    params.IsConservative := by
  intro ε hε
  by_contra hlt_top
  push Not at hlt_top
  have hfin := hlt_top.lt_top
  have hex_y₁ : ∃ y₁ ∈ Ioo 0 ε, 0 < params.branchingMechanism y₁ := by
    by_contra hnone
    push Not at hnone
    have htop_int :
        ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ = ∞ := by
      have hcongr : ∫⁻ y in Ioo 0 ε, (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ =
          ∫⁻ _ in Ioo 0 ε, (∞ : ℝ≥0∞) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
        rw [max_eq_left (hnone y hy), ENNReal.ofReal_zero, ENNReal.inv_zero]
      rw [hcongr, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr hε).ne']
    exact hfin.ne htop_int
  obtain ⟨y₁, ⟨hy₁_pos, hy₁_lt⟩, hRy₁_pos⟩ := hex_y₁
  have hR_pos_Ioc : ∀ y ∈ Ioc 0 y₁, 0 < params.branchingMechanism y := fun y ⟨hy0, hy_le⟩ ↦ by
    let θ : ℝ := y / y₁
    have hθ0 : 0 < θ := div_pos hy0 hy₁_pos
    have hθ1 : θ ≤ 1 := (div_le_one hy₁_pos).mpr hy_le
    have hc := params.concaveOn_branchingMechanism.2 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr hy₁_pos.le) (sub_nonneg.mpr hθ1) hθ0.le (sub_add_cancel 1 θ)
    simp only [smul_eq_mul, mul_zero, zero_add, params.branchingMechanism_zero] at hc
    rw [div_mul_cancel₀ y hy₁_pos.ne'] at hc
    exact (mul_pos hθ0 hRy₁_pos).trans_le hc
  have hinv_int : IntegrableOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹)
      (Ioo 0 y₁) volume := by
    have hcont : ContinuousOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹) (Ioo 0 y₁) :=
      (params.continuousOn_branchingMechanism.mono fun y (hy : y ∈ Ioo 0 y₁) ↦ hy.1.le).inv₀
        fun y hy ↦ (hR_pos_Ioc y (Ioo_subset_Ioc_self hy)).ne'
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioo, ?_⟩
    rw [HasFiniteIntegral]
    have hmono_set : ∫⁻ y in Ioo 0 y₁,
        (ENNReal.ofReal (max 0 (params.branchingMechanism y)))⁻¹ < ∞ :=
      (lintegral_mono_set (Ioo_subset_Ioo_right hy₁_lt.le)).trans_lt hfin
    refine (setLIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_).trans_lt hmono_set
    have hr := hR_pos_Ioc y (Ioo_subset_Ioc_self hy)
    rw [Real.eNorm_eq_ofReal (inv_pos.mpr hr).le, ENNReal.ofReal_inv_of_pos hr, max_eq_right hr.le]
  let T_hit : ℝ := (∫ y in Ioo 0 y₁, (params.branchingMechanism y)⁻¹) + 1
  have hT_pos : 0 < T_hit := by
    have hnn := setIntegral_nonneg (μ := volume) measurableSet_Ioo fun y hy ↦
      (inv_pos.mpr (hR_pos_Ioc y (Ioo_subset_Ioc_self hy))).le
    dsimp only [T_hit]
    linarith
  let lam_seq (n : ℕ) : ℝ := y₁ / ((n : ℝ) + 2)
  have hlam_pos : ∀ n : ℕ, 0 < lam_seq n := fun n ↦ div_pos hy₁_pos (by positivity)
  have hψ_ge_y₁ : ∀ n : ℕ, ∀ {ψ : ℝ → ℝ},
      ODE.IsGlobalODESolutionIci (fun _ y ↦ params.branchingMechanism y) (lam_seq n) ψ →
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 < ψ t) → y₁ ≤ ψ T_hit := by
    intro n ψ hψ hψ_pos
    by_contra hlt
    push Not at hlt
    let B_ge : Set ℝ := {s ∈ Icc 0 T_hit | y₁ ≤ ψ s}
    by_cases hB_ne : B_ge.Nonempty
    · have hB_bdd : BddAbove B_ge := ⟨T_hit, fun s hs ↦ hs.1.2⟩
      let ψ_ext : ℝ → ℝ := fun r ↦ ψ (max r 0)
      have hψ_ext_cont : Continuous ψ_ext :=
        hψ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun r ↦ le_max_right r 0
      have hB_closed : IsClosed B_ge := by
        have heq_set : B_ge = Icc 0 T_hit ∩ ψ_ext ⁻¹' Ici y₁ := by
          ext r
          simp only [B_ge, mem_ofPred_eq, mem_inter_iff, mem_Icc, mem_preimage, mem_Ici, ψ_ext]
          exact ⟨fun ⟨hr, hyr⟩ ↦ ⟨hr, by rwa [max_eq_left hr.1]⟩,
            fun ⟨hr, hyr⟩ ↦ ⟨hr, by rwa [max_eq_left hr.1] at hyr⟩⟩
        rw [heq_set]
        exact isClosed_Icc.inter (isClosed_Ici.preimage hψ_ext_cont)
      let s₀ : ℝ := sSup B_ge
      have hs₀_mem : s₀ ∈ B_ge := hB_closed.csSup_mem hB_ne hB_bdd
      have hs₀_lt : s₀ < T_hit := lt_of_le_of_ne hs₀_mem.1.2 fun heq ↦
        not_lt_of_ge (heq ▸ hs₀_mem.2) hlt
      have h_after : ∀ s ∈ Ioc s₀ T_hit, ψ s < y₁ := fun s hs ↦ by
        by_contra hge
        exact not_lt_of_ge
          (le_csSup hB_bdd ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hge⟩) hs.1
      have hmono_end : MonotoneOn ψ (Icc s₀ T_hit) :=
        monotoneOn_of_deriv_nonneg (convex_Icc s₀ T_hit)
          (hψ.continuousOn.mono fun s hs ↦ hs₀_mem.1.1.trans hs.1)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            exact (hψ.hasDerivAt (hs₀_mem.1.1.trans_lt hs.1)).differentiableAt
              |>.differentiableWithinAt)
          (fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hψ.hasDerivAt (hs₀_mem.1.1.trans_lt hs.1)).deriv]
            exact (hR_pos_Ioc (ψ s) ⟨hψ_pos (hs₀_mem.1.1.trans hs.1.le),
              (h_after s (Ioo_subset_Ioc_self hs)).le⟩).le)
      have hge_end := hmono_end ⟨le_rfl, hs₀_lt.le⟩ ⟨hs₀_lt.le, le_rfl⟩ hs₀_lt.le
      linarith [hs₀_mem.2]
    · have hψ_lt_all : ∀ s ∈ Icc 0 T_hit, ψ s < y₁ := fun s hs ↦ by
        by_contra hge
        exact hB_ne ⟨s, hs, not_lt.mp hge⟩
      have hstrict : StrictMonoOn ψ (Icc 0 T_hit) :=
        strictMonoOn_of_deriv_pos (convex_Icc 0 T_hit) (hψ.continuousOn_Icc T_hit)
          fun s hs ↦ by
            rw [interior_Icc] at hs
            rw [(hψ.hasDerivAt hs.1).deriv]
            exact hR_pos_Ioc (ψ s)
              ⟨hψ_pos hs.1.le, (hψ_lt_all s (Ioo_subset_Icc_self hs)).le⟩
      have hψ_im : ψ '' uIcc 0 T_hit ⊆ Icc (lam_seq n) (ψ T_hit) := by
        rw [uIcc_of_le hT_pos.le]
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨hψ.apply_zero ▸ hstrict.monotoneOn ⟨le_rfl, hT_pos.le⟩ hs hs.1,
          hstrict.monotoneOn hs ⟨hT_pos.le, le_rfl⟩ hs.2⟩
      have hinv_cont_sub : ContinuousOn (fun y : ℝ ↦ (params.branchingMechanism y)⁻¹)
          (ψ '' uIcc 0 T_hit) :=
        ((params.continuousOn_branchingMechanism.mono
          fun y (hy : y ∈ Icc (lam_seq n) (ψ T_hit)) ↦ (hlam_pos n).le.trans hy.1).inv₀
          fun y hy ↦ (hR_pos_Ioc y ⟨(hlam_pos n).trans_le hy.1,
            hy.2.trans hlt.le⟩).ne').mono hψ_im
      have hψ_cont_u : ContinuousOn ψ (uIcc 0 T_hit) := by
        rw [uIcc_of_le hT_pos.le]
        exact hψ.continuousOn_Icc T_hit
      have hψ'_cont_u : ContinuousOn (fun s ↦ params.branchingMechanism (ψ s)) (uIcc 0 T_hit) :=
        params.continuousOn_branchingMechanism.comp hψ_cont_u fun s hs ↦ by
          rw [uIcc_of_le hT_pos.le] at hs
          exact (hψ_pos hs.1).le
      have hsubst := intervalIntegral.integral_comp_mul_deriv'' (a := 0) (b := T_hit)
        hψ_cont_u
        (fun s hs ↦ by
          rw [min_eq_left hT_pos.le, max_eq_right hT_pos.le] at hs
          exact (hψ.hasDerivAt hs.1).hasDerivWithinAt)
        hψ'_cont_u hinv_cont_sub
      have hlhs_T : ∫ s in (0 : ℝ)..T_hit,
          ((fun y ↦ (params.branchingMechanism y)⁻¹) ∘ ψ) s *
            params.branchingMechanism (ψ s) = T_hit := by
        have hcongr : ∫ s in (0 : ℝ)..T_hit,
            ((fun y ↦ (params.branchingMechanism y)⁻¹) ∘ ψ) s *
              params.branchingMechanism (ψ s) = ∫ _ in (0 : ℝ)..T_hit, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hT_pos.le] at hs
          dsimp only [Function.comp_apply]
          exact inv_mul_cancel₀ (hR_pos_Ioc (ψ s) ⟨hψ_pos hs.1, (hψ_lt_all s hs).le⟩).ne'
        rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      rw [hlhs_T, hψ.apply_zero,
        intervalIntegral.integral_of_le (hψ.apply_zero ▸
          hstrict.monotoneOn ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le)] at hsubst
      have hmono_int : ∫ y in Ioc (lam_seq n) (ψ T_hit), (params.branchingMechanism y)⁻¹ ≤
          ∫ y in Ioo 0 y₁, (params.branchingMechanism y)⁻¹ :=
        setIntegral_mono_set hinv_int
          (ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦
            (inv_pos.mpr (hR_pos_Ioc y (Ioo_subset_Ioc_self hy))).le)
          (Eventually.of_forall fun _ hy ↦ ⟨(hlam_pos n).trans hy.1, hy.2.trans_lt hlt⟩)
      dsimp only [T_hit] at hsubst
      linarith
  let t_nn : ℝ≥0 := ⟨T_hit, hT_pos.le⟩
  let _ : IsProbabilityMeasure (P 1) := hmarkov.isProbabilityMeasure zero_le_one
  have hRHS_le : ∀ n : ℕ,
      ∫ ω, Real.exp (-lam_seq n * R t_nn ω) ∂(P 1) ≤ Real.exp (-y₁) := fun n ↦ by
    obtain ⟨ψ_n, _, hψ_ode, hψ_pos, _⟩ := exists_unique_riccati_psi_pos params (hlam_pos n)
    have hlap := laplacePricing_of_pos_lam hmarkov hmart le_rfl (hlam_pos n)
      (by simpa only [zero_add] using hψ_ode) (fun _ ht ↦ (hψ_pos ht).le) zero_le_one t_nn
    simp only [zero_mul, neg_zero, zero_sub, mul_one] at hlap
    simp_rw [neg_mul]
    rw [hlap]
    have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..(t_nn : ℝ), params.immigrationMechanism (ψ_n s) :=
      intervalIntegral.integral_nonneg t_nn.coe_nonneg fun s hs ↦
        params.immigrationMechanism_nonneg (hψ_pos hs.1).le
    have hge : y₁ ≤ ψ_n (t_nn : ℝ) := hψ_ge_y₁ n hψ_ode hψ_pos
    exact Real.exp_le_exp.mpr (by linarith)
  have hlam_tend0 : Tendsto lam_seq atTop (𝓝 0) := by
    have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)).const_mul y₁
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, lam_seq]
    push_cast
    ring
  have hLHS_tend1 : Tendsto (fun n : ℕ ↦ ∫ ω, Real.exp (-lam_seq n * R t_nn ω) ∂(P 1))
      atTop (𝓝 1) := by
    have hmeas_R : Measurable (R t_nn) :=
      ((hmarkov.stronglyAdapted t_nn).mono (ℱ.le t_nn)).measurable
    have hlim := tendsto_integral_of_dominated_convergence
      (F := fun (n : ℕ) (ω : Ω) ↦ Real.exp (-lam_seq n * R t_nn ω))
      (f := fun _ ↦ (1 : ℝ)) (bound := fun _ ↦ (1 : ℝ))
      (fun n ↦ (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).measurable.comp hmeas_R |>.aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ by
        filter_upwards [hmarkov.ae_nonneg zero_le_one] with ω hω
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [hlam_pos n, hω t_nn]))
      (ae_of_all _ fun ω ↦ by
        have htend := Real.continuous_exp.continuousAt.tendsto.comp
          (hlam_tend0.neg.mul_const (R t_nn ω))
        simpa [Function.comp_def] using htend)
    simpa [probReal_univ] using hlim
  have h1_le : 1 ≤ Real.exp (-y₁) :=
    le_of_tendsto_of_tendsto' hLHS_tend1 tendsto_const_nhds hRHS_le
  have hexp_lt1 : Real.exp (-y₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hy₁_pos)
  linarith

/-- Deriving the global exponential-affine Riccati Laplace-pricing formula from the
Stroock–Varadhan martingale problem on `atsTestDomain`. -/
theorem laplacePricing_of_martingaleProblem
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hmart : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      IsMartingaleProblemSolution (cbiGenerator params) atsTestDomain ℱ R (P x)) :
    ∀ ⦃κ : ℝ⦄, 0 ≤ κ → ∀ ⦃lam : ℝ⦄, 0 ≤ lam → ∀ σ : ℝ → ℝ,
      ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + params.branchingMechanism y) lam σ →
      (∀ ⦃t : ℝ⦄, 0 ≤ t → 0 ≤ σ t) →
      ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ t : ℝ≥0,
        ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - lam * R t ω) ∂(P x) =
          Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s)) -
            σ (t : ℝ) * x) := by
  intro κ hκ lam hlam σ hσ hσ_nn x hx t
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rcases eq_or_lt_of_le hκ with rfl | hκ_pos
    · have hcons := isConservative_of_pos_laplacePricing hmarkov hmart
      obtain ⟨σ₀, _, hσ₀_ode, _, hσ₀_uniq⟩ :=
        kawazu_watanabe_riccati_global_wellposed params le_rfl le_rfl (Or.inr (Or.inr hcons))
      have h0_ode : ODE.IsGlobalODESolutionIci
          (fun _ y ↦ (0 : ℝ) + params.branchingMechanism y) 0 (fun _ ↦ 0) :=
        ⟨continuousOn_const, rfl, fun u _ ↦ by
          simpa using hasDerivWithinAt_const u (Ici (0 : ℝ)) (0 : ℝ)⟩
      have hσ_eq0 : EqOn σ (fun _ ↦ 0) (Ici 0) :=
        (hσ₀_uniq σ hσ hσ_nn).trans (hσ₀_uniq (fun _ ↦ 0) h0_ode fun _ _ ↦ le_rfl).symm
      let _ : IsProbabilityMeasure (P x) := hmarkov.isProbabilityMeasure hx
      have hσ_t : σ (t : ℝ) = 0 := hσ_eq0 t.coe_nonneg
      have hint0 : ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s) = 0 := by
        have hc : ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s) =
            ∫ _ in (0 : ℝ)..(t : ℝ), (0 : ℝ) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le t.coe_nonneg] at hs
            rw [hσ_eq0 hs.1, params.immigrationMechanism_zero]
        rw [hc, intervalIntegral.integral_zero]
      rw [hσ_t, hint0]
      simp [probReal_univ]
    · let _ : IsProbabilityMeasure (P x) := hmarkov.isProbabilityMeasure hx
      have hd0 : HasDerivWithinAt σ κ (Ici 0) 0 := by
        have hd := hσ.hasDerivWithinAt (le_rfl : (0 : ℝ) ≤ 0)
        rwa [hσ.apply_zero, params.branchingMechanism_zero, add_zero] at hd
      have hslope : Tendsto (slope σ 0) (𝓝[>] 0) (𝓝 κ) :=
        (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp (hd0.mono Ioi_subset_Ici_self)
      obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hslope.eventually (Ioi_mem_nhds hκ_pos))
      let η_seq (n : ℕ) : ℝ := (δ₀ / 2) / ((n : ℝ) + 1)
      have hη_pos : ∀ n : ℕ, 0 < η_seq n := fun n ↦ div_pos (half_pos hδ₀_pos) (by positivity)
      have hση_pos : ∀ n : ℕ, 0 < σ (η_seq n) := fun n ↦ by
        have hlt : η_seq n < δ₀ := by
          have hle : η_seq n ≤ δ₀ / 2 :=
            div_le_self (half_pos hδ₀_pos).le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          linarith
        have hsl : 0 < slope σ 0 (η_seq n) := hδ₀_sub
          ⟨by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (hη_pos n)]
            exact hlt, hη_pos n⟩
        rwa [slope_def_field, sub_zero, hσ.apply_zero, sub_zero,
          div_pos_iff_of_pos_right (hη_pos n)] at hsl
      have hη_tend0 : Tendsto η_seq atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (δ₀ / 2)
        rw [mul_zero] at h0
        exact h0.congr fun n ↦ div_eq_mul_one_div (δ₀ / 2) ((n : ℝ) + 1) |>.symm
      have hn_eq : ∀ n : ℕ,
          ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
              σ (η_seq n) * R t ω) ∂(P x) =
            Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (s + η_seq n))) -
              σ ((t : ℝ) + η_seq n) * x) := fun n ↦ by
        let σ_n : ℝ → ℝ := fun u ↦ σ (u + η_seq n)
        have hσ_n_ode :
            ODE.IsGlobalODESolutionIci (fun _ y ↦ κ + params.branchingMechanism y)
              (σ (η_seq n)) σ_n := by
          refine ⟨hσ.continuousOn.comp (continuous_id.add continuous_const).continuousOn
            (fun u (hu : 0 ≤ u) ↦ add_nonneg hu (hη_pos n).le), by simp [σ_n],
            fun u (hu : 0 ≤ u) ↦ ?_⟩
          have hu_pos : 0 < u + η_seq n := add_pos_of_nonneg_of_pos hu (hη_pos n)
          exact (((hσ.hasDerivAt hu_pos).comp u
            ((hasDerivAt_id' u).add_const (η_seq n))).congr_deriv (by ring)).hasDerivWithinAt
        exact laplacePricing_of_pos_lam hmarkov hmart hκ (hση_pos n) hσ_n_ode
          (fun u hu ↦ hσ_nn (add_nonneg hu (hη_pos n).le)) hx t
      have hση_tend0 : Tendsto (fun n ↦ σ (η_seq n)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, hσ.apply_zero] using (hσ.continuousOn 0 le_rfl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hη_tend0
            (Eventually.of_forall fun n ↦ (hη_pos n).le))
      have hLHS_lim : Tendsto (fun n : ℕ ↦
          ∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) -
            σ (η_seq n) * R t ω) ∂(P x)) atTop
          (𝓝 (∫ ω, Real.exp (-(κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω) - 0 * R t ω)
            ∂(P x))) := by
        have hadp_I := (hmarkov.stronglyAdapted.isStronglyProgressive_of_isRightContinuous
          fun ω ↦ (hmarkov.isCadlag ω).isRightContinuous).stronglyAdapted_timeIntegral
        exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (Real.continuous_exp.comp_stronglyMeasurable
            ((((hadp_I t).mono (ℱ.le t)).const_mul κ).neg.sub
              (((hmarkov.stronglyAdapted t).mono (ℱ.le t)).const_mul _))).aestronglyMeasurable)
          (integrable_const 1)
          (fun n ↦ by
            filter_upwards [hmarkov.ae_nonneg hx] with ω hω
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            have hI : 0 ≤ κ * ∫ s in (0 : ℝ)..(t : ℝ), R s.toNNReal ω :=
              mul_nonneg hκ (intervalIntegral.integral_nonneg t.coe_nonneg fun s _ ↦ hω s.toNNReal)
            exact Real.exp_le_one_iff.mpr (by nlinarith [hση_pos n, hω t]))
          (ae_of_all _ fun ω ↦ Real.continuous_exp.continuousAt.tendsto.comp
            ((hση_tend0.mul_const (R t ω)).const_sub _))
      have hRHS_lim : Tendsto (fun n : ℕ ↦
          Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (s + η_seq n))) -
            σ ((t : ℝ) + η_seq n) * x)) atTop
          (𝓝 (Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s)) -
            σ (t : ℝ) * x))) := by
        have hFσ_ext : Continuous (fun u : ℝ ↦ params.immigrationMechanism (σ (max 0 u))) :=
          params.continuousOn_immigrationMechanism.comp_continuous
            (hσ.continuousOn.comp_continuous (continuous_const.max continuous_id)
              fun _ ↦ le_max_left _ _)
            fun u ↦ hσ_nn (le_max_left _ _)
        let G_prim (z : ℝ) : ℝ := ∫ u in (0 : ℝ)..z, params.immigrationMechanism (σ (max 0 u))
        have hG_cont : Continuous G_prim :=
          intervalIntegral.continuous_primitive
            (fun u v ↦ hFσ_ext.intervalIntegrable u v) 0
        have hint_shift : ∀ η ≥ 0,
            ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (s + η)) =
              G_prim ((t : ℝ) + η) - G_prim η := fun η hη ↦ by
          have hc : ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (s + η)) =
              ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (max 0 (s + η))) :=
            intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_le t.coe_nonneg] at hs
              rw [max_eq_right (add_nonneg hs.1 hη)]
          rw [hc, intervalIntegral.integral_comp_add_right
            (fun u ↦ params.immigrationMechanism (σ (max 0 u))) η, zero_add]
          exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
            (hFσ_ext.intervalIntegrable 0 η) (hFσ_ext.intervalIntegrable η ((t : ℝ) + η)))
        have hI_tend : Tendsto (fun n ↦
            ∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ (s + η_seq n))) atTop
            (𝓝 (∫ s in (0 : ℝ)..(t : ℝ), params.immigrationMechanism (σ s))) := by
          have hg1 : Tendsto (fun n ↦ G_prim ((t : ℝ) + η_seq n) - G_prim (η_seq n)) atTop
              (𝓝 (G_prim ((t : ℝ) + 0) - G_prim 0)) :=
            (hG_cont.continuousAt.tendsto.comp (hη_tend0.const_add (t : ℝ))).sub
              (hG_cont.continuousAt.tendsto.comp hη_tend0)
          have h0_eval := hint_shift 0 le_rfl
          simp only [add_zero] at h0_eval hg1
          rw [h0_eval]
          exact hg1.congr fun n ↦ (hint_shift (η_seq n) (hη_pos n).le).symm
        have hσt_tend : Tendsto (fun n ↦ σ ((t : ℝ) + η_seq n)) atTop (𝓝 (σ (t : ℝ))) := by
          have ht_lim : Tendsto (fun n ↦ (t : ℝ) + η_seq n) atTop (𝓝 (t : ℝ)) := by
            simpa using hη_tend0.const_add (t : ℝ)
          exact (hσ.continuousOn (t : ℝ) t.coe_nonneg).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
              (Eventually.of_forall fun n ↦ add_nonneg t.coe_nonneg (hη_pos n).le))
        exact Real.continuous_exp.continuousAt.tendsto.comp
          (hI_tend.neg.sub (hσt_tend.mul_const x))
      exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr fun n ↦ (hn_eq n).symm)
  · exact laplacePricing_of_pos_lam hmarkov hmart hκ hlam_pos hσ hσ_nn hx t

/-- Any nonnegative càdlàg Markov family whose decaying exponential Dynkin processes for
`cbiGenerator params` are martingales forms a conservative CBI family with parameters `params`. -/
theorem isConservativeCBIFamily_of_expNegTest_martingale
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {params : CBIParams}
    {ℱ : Filtration ℝ≥0 mΩ} {P : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hmarkov : IsNonnegCadlagMarkovFamily ℱ P R)
    (hexp : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃lam : ℝ⦄, 0 < lam →
      Martingale (dynkinProcess (cbiGenerator params) R (expNegTest lam)) ℱ (P x)) :
    IsConservativeCBIFamily params ℱ P R := by
  have hmart := isMartingaleProblemSolution_atsTestDomain_of_expNegTest hmarkov hexp
  exact ⟨hmarkov, hmart, laplacePricing_of_martingaleProblem hmarkov hmart⟩

end ProbabilityTheory
