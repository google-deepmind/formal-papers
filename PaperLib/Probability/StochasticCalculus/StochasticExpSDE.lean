module

public import PaperLib.Probability.StochasticCalculus.Novikov

import PaperLib.Probability.BrownianMotion.StrongMarkov
import PaperLib.Probability.StochasticCalculus.ItoFormula.Brownian
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Linear SDE Characterization of Brownian Stochastic Exponentials

This module proves that for every locally Brownian-integrable process `H` with respect to a
continuous filtered Brownian motion `(ℱ, W, P)`, the Doléans–Dade stochastic exponential
`Z = hW.stochasticExp H` satisfies the linear stochastic differential equation
$$Z_t = 1 + \int_0^t Z_s H_s \, \mathrm{d}W_s$$
up to `P`-indistinguishability:

1. **Product local integrability** (`locallyBrownianIntegrable_stochasticExp_mul`): sample-path
   continuity of `Z` gives `Z · H ∈ LocallyBrownianIntegrable ℱ P`.
2. **Simple bounded integrands**: on each holding interval `[u, v]` of a bounded simple integrand,
   applying the space-time Föllmer–Itô formula to the post-`u` shifted Brownian motion identifies
   `Z_v - Z_u` as the almost-sure limit of left-endpoint exponential Riemann–Itô sums, while
   dominated convergence under Doob's `L²` envelope identifies the same sums in `L²(P)` with the
   Itô integral of `1_{(u, v]} · Z · H`. Summing over intervals gives the linear SDE for simple
   bounded holdings.
3. **Unified `L²` / Doob-maximal transfer**: under a uniform horizon quadratic-variation bound,
   `L⁴`-uniform integrability and continuous-time Doob's `L²` maximal inequality pass the linear
   SDE from simple bounded holdings to bounded predictable integrands, and then to bounded-QV
   integrands via clamping.
4. **General localization**: stopping along the energy-hitting sequence
   `exists_isLocalizingSequence_itoQuadVar_le` yields global `P`-indistinguishability.

## Main declarations

* `TauCeti.Probability.IsFilteredPreBrownianReal.locallyBrownianIntegrable_stochasticExp_mul`
* `TauCeti.Probability.IsFilteredPreBrownianReal.stochasticExp_eq_one_add_localItoIntegral_indist`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}

/-- For any `H ∈ LocallyBrownianIntegrable ℱ P`, the product `Z · H` with `Z = hW.stochasticExp H`
is locally Brownian-integrable. -/
theorem locallyBrownianIntegrable_stochasticExp_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    LocallyBrownianIntegrable ℱ P (fun t ω ↦ hW.stochasticExp H t ω * H t ω) := by
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ hW.stochasticExp H t ω * H t ω) :=
    (hW.isStronglyPredictable_stochasticExp hH.isStronglyPredictable).mul hH.isStronglyPredictable
  refine ⟨hpred, ?_⟩
  filter_upwards [hW.ae_continuous_stochasticExp hc hH, hH.ae_memLp] with ω hcont hmem T
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 T) hcont.continuousOn
  rw [show Ioc (0 : ℝ) ↑T = Ioc ((0 : ℝ≥0) : ℝ) ↑T from rfl,
    Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have hmem' : MemLp (fun s ↦ H s ω) 2 (nnvolume.restrict (Ioc 0 T)) := by
    simpa only [show Ioc (0 : ℝ) ↑T = Ioc ((0 : ℝ≥0) : ℝ) ↑T from rfl,
      Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def] using hmem T
  refine (hmem'.const_mul C).mono
    (((hpred.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
  have hCs : |hW.stochasticExp H s ω| ≤ C := by
    simpa only [Real.norm_eq_abs] using hC s ⟨bot_le, hs.2⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hCs
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC0]
  exact mul_le_mul_of_nonneg_right hCs (abs_nonneg _)

end TauCeti.Probability.IsFilteredPreBrownianReal

section PrivateHelpers

/-- Pointwise bound `|F s ω| ≤ K` implies `itoQuadVar F t ≤ K² t` almost surely. -/
private lemma itoQuadVar_le_sq_mul_of_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {F : ℝ≥0 → Ω → ℝ} (hF : LocallyBrownianIntegrable ℱ P F)
    {K : ℝ} (hK0 : 0 ≤ K) (hFb : ∀ s ω, |F s ω| ≤ K) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, itoQuadVar F t ω ≤ K ^ 2 * (t : ℝ) :=
  hF.ae_integrableOn_sq.mono fun ω hsq ↦ by
    rw [itoQuadVar_apply]
    calc ∫ s in Ioc 0 t, (F s ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Ioc 0 t, K ^ 2 ∂nnvolume :=
          setIntegral_mono_on (hsq t)
            (integrableOn_const (by rw [nnvolume_Ioc]; exact ENNReal.coe_ne_top))
            measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hFb s ω)
      _ = K ^ 2 * (t : ℝ) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
            ENNReal.coe_toReal, mul_comm]

/-- Pathwise Föllmer–Itô identity for `(r, x) ↦ exp (c x - c² r / 2)` along a continuous path
with linear-clock pathwise quadratic variation on `[0, d]`. -/
private lemma tendsto_exp_ito
    {X : ℝ → ℝ} {d : ℝ} {κ : Type*} {l : Filter κ} {N : κ → ℕ} {τ : ∀ k, Fin (N k + 1) → ℝ}
    (hX : HasPathwiseQuadVarAlong X StieltjesFunction.id 0 d l τ) (hd : 0 ≤ d) (c : ℝ) :
    Tendsto (fun k ↦ ∑ i : Fin (N k),
        (c * Real.exp (c * X (τ k i.castSucc) - c ^ 2 * τ k i.castSucc / 2)) *
          (X (τ k i.succ) - X (τ k i.castSucc))) l
      (𝓝 (Real.exp (c * X d - c ^ 2 * d / 2) - Real.exp (c * X 0))) := by
  let F : ℝ → ℝ → ℝ := fun r x ↦ Real.exp (c * x - c ^ 2 * r / 2)
  have hF : ContDiff ℝ 2 (Function.uncurry F) :=
    Real.contDiff_exp.comp
      ((contDiff_const.mul contDiff_snd).sub ((contDiff_const.mul contDiff_fst).div_const 2))
  have hFx (r x : ℝ) : deriv (F r) x = c * F r x := by
    have h : HasDerivAt (F r) (Real.exp (c * x - c ^ 2 * r / 2) * (c * 1)) x :=
      (((hasDerivAt_id x).const_mul c).sub_const (c ^ 2 * r / 2)).exp
    simpa [F, mul_comm] using h.deriv
  have hFxx (r x : ℝ) : deriv (deriv (F r)) x = c ^ 2 * F r x := by
    have h : HasDerivAt (fun y ↦ c * F r y) (c * (c * F r x)) x :=
      ((((hasDerivAt_id x).const_mul c).sub_const (c ^ 2 * r / 2)).exp.const_mul c).congr_deriv
        (by dsimp only [F, id_eq]; ring)
    have heq : deriv (F r) = fun y ↦ c * F r y := funext (hFx r)
    rw [heq, h.deriv]; ring
  have hFt (r x : ℝ) : deriv (fun r' ↦ F r' x) r = -(c ^ 2 / 2) * F r x := by
    have h : HasDerivAt (fun r' ↦ F r' x)
        (Real.exp (c * x - c ^ 2 * r / 2) * (0 - c ^ 2 * 1 / 2)) r :=
      ((hasDerivAt_const r (c * x)).sub (((hasDerivAt_id r).const_mul (c ^ 2)).div_const 2)).exp
    simpa [F] using h.deriv.trans (by ring)
  have h := hX.tendsto_spacetime_ito hd hF
  rw [← Real.volume_eq_stieltjes_id, ← intervalIntegral.integral_of_le hd] at h
  simp_rw [hFx, hFxx, hFt, intervalIntegral.integral_const_mul] at h
  have hlim : (F d (X d) - F 0 (X 0) - -(c ^ 2 / 2) * (∫ s in (0 : ℝ)..d, F s (X s))) -
      1 / 2 * (c ^ 2 * (∫ s in (0 : ℝ)..d, F s (X s))) =
      Real.exp (c * X d - c ^ 2 * d / 2) - Real.exp (c * X 0) := by
    dsimp only [F]; rw [mul_zero, zero_div, sub_zero]; ring
  rwa [hlim] at h

/-- Dominated `L²((timeMeasure t).prod P)` convergence of left-endpoint dyadic/uniform simple
holdings `simpleHolding (σ k) (φ k + 1) (b k)` to `1_{(u, v]} · Z · ξ`. -/
private lemma tendsto_integral_sq_simpleHolding_sub_indicator {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {ξ S : Ω → ℝ} {u v t : ℝ≥0} (huv : u ≤ v) {K : ℝ} (hK0 : 0 ≤ K)
    (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω)) (hS_L2 : MemLp S 2 P)
    (hZ_le : ∀ᵐ ω ∂P, ∀ s ∈ Icc u v, |Z s ω| ≤ S ω) (hξ_bdd : ∀ ω, |ξ ω| ≤ K)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {G : ℝ≥0 → Ω → ℝ} (hG_def : G = fun s ω ↦ if s ∈ Ioc u v then Z s ω * ξ ω else 0)
    (hG_bi : BrownianIntegrable ℱ P G)
    {σ : ℕ → ℕ → ℝ≥0} (hσ_def : σ = fun k (i : ℕ) ↦
      u + (min i (φ k + 1) : ℝ≥0) * (v - u) / (φ k + 1 : ℝ≥0))
    (hσ_mono : ∀ k, Monotone (σ k)) (hσ_zero : ∀ k, σ k 0 = u) (hσ_last : ∀ k, σ k (φ k + 1) = v)
    (hσ_mem : ∀ k i, σ k i ∈ Icc u v)
    {b : ℕ → ℕ → Ω → ℝ} (hb_def : b = fun k i ω ↦ Z (σ k i) ω * ξ ω)
    (hb_bi : ∀ k, BrownianIntegrable ℱ P (simpleHolding (σ k) (φ k + 1) (b k))) :
    Tendsto (fun k ↦ ∫ p, (simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 -
      G p.1 p.2) ^ 2 ∂((timeMeasure t).prod P)) atTop (𝓝 0) := by
  have hδ : Tendsto (fun k : ℕ ↦ ((v - u : ℝ≥0) : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hφ.tendsto_atTop
  have hdom : Integrable (fun p : ℝ≥0 × Ω ↦ 4 * K ^ 2 * (S p.2) ^ 2) ((timeMeasure t).prod P) :=
    (integrable_const (4 * K ^ 2)).mul_prod hS_L2.integrable_sq
  rw [← integral_zero (μ := (timeMeasure t).prod P) (ℝ≥0 × Ω) ℝ]
  refine tendsto_integral_of_dominated_convergence (fun p ↦ 4 * K ^ 2 * (S p.2) ^ 2)
    (fun k ↦ ((((hb_bi k).memLp_timeMeasure t).sub
      (hG_bi.memLp_timeMeasure t)).aestronglyMeasurable.pow 2)) hdom (fun k ↦ ?_) ?_
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_le] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 : |simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2| ≤ K * S p.2 := by
      by_cases hex : ∃ i ∈ range (φ k + 1), p.1 ∈ Ioc (σ k i) (σ k (i + 1))
      · obtain ⟨i, hi, hsi⟩ := hex
        rw [simpleHolding_of_mem_Ioc ((hσ_mono k).monotoneOn _) (mem_range.mp hi) hsi p.2,
          hb_def, abs_mul, mul_comm]
        exact mul_le_mul (hξ_bdd p.2) (hp (σ k i) (hσ_mem k i)) (abs_nonneg _) hK0
      · rw [show simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 = 0 by
          rw [simpleHolding_def]; exact sum_eq_zero fun i hi ↦
            indicator_of_notMem (fun hsi ↦ hex ⟨i, hi, hsi⟩) _, abs_zero]
        exact mul_nonneg hK0 ((abs_nonneg _).trans (hp u ⟨le_rfl, huv⟩))
    have h2 : |G p.1 p.2| ≤ K * S p.2 := by
      rw [hG_def]; dsimp only
      by_cases hmem : p.1 ∈ Ioc u v
      · rw [ite_eq_left hmem, abs_mul, mul_comm]
        exact mul_le_mul (hξ_bdd p.2) (hp p.1 ⟨hmem.1.le, hmem.2⟩) (abs_nonneg _) hK0
      · rw [ite_eq_right hmem, abs_zero]
        exact mul_nonneg hK0 ((abs_nonneg _).trans (hp u ⟨le_rfl, huv⟩))
    have h3 : |simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2| ≤ 2 * K * S p.2 := by
      calc |simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2|
          ≤ |simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2| + |G p.1 p.2| := abs_sub _ _
        _ ≤ 2 * K * S p.2 := by linarith
    rw [← sq_abs]
    calc |simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2| ^ 2
        ≤ (2 * K * S p.2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = 4 * K ^ 2 * (S p.2) ^ 2 := by ring
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_cont] with p hcont
    by_cases hmem : p.1 ∈ Ioc u v
    · have hpt : Tendsto (fun k ↦ simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2) atTop
          (𝓝 (G p.1 p.2)) := by
        have hchoose (k : ℕ) : ∃ i < φ k + 1, p.1 ∈ Ioc (σ k i) (σ k (i + 1)) := by
          have haux : ∀ m : ℕ, σ k 0 < p.1 → p.1 ≤ σ k m →
              ∃ i < m, p.1 ∈ Ioc (σ k i) (σ k (i + 1)) := by
            intro m; induction m with
            | zero => intro h1 h2; exact absurd (h1.trans_le h2) (lt_irrefl _)
            | succ m ih =>
              intro h1 h2
              rcases le_or_gt p.1 (σ k m) with hle | hgt
              · obtain ⟨i, hi, hmemi⟩ := ih h1 hle
                exact ⟨i, Nat.lt_succ_of_lt hi, hmemi⟩
              · exact ⟨m, Nat.lt_succ_self m, hgt, h2⟩
          exact haux (φ k + 1) (hσ_zero k ▸ hmem.1) (hσ_last k ▸ hmem.2)
        choose idx hidx_lt hidx_mem using hchoose
        have hidx_tend : Tendsto (fun k ↦ σ k (idx k)) atTop (𝓝 p.1) := by
          rw [← NNReal.tendsto_coe, Metric.tendsto_nhds]; intro ε hε
          filter_upwards [hδ.eventually (Iio_mem_nhds hε)] with k hk
          rw [Real.dist_eq,
            abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (hidx_mem k).1.le)), neg_sub]
          have hstep : (σ k (idx k + 1) : ℝ) - (σ k (idx k) : ℝ) =
              ((v - u : ℝ≥0) : ℝ) / ((φ k : ℝ) + 1) := by
            have h1 : σ k (idx k + 1) =
                u + ((idx k + 1 : ℕ) : ℝ≥0) * (v - u) / (φ k + 1 : ℝ≥0) := by
              rw [hσ_def]; dsimp only
              rw [min_eq_left (by exact_mod_cast hidx_lt k :
                ((idx k + 1 : ℕ) : ℝ≥0) ≤ (φ k : ℝ≥0) + 1)]
            have h2 : σ k (idx k) = u + ((idx k : ℕ) : ℝ≥0) * (v - u) / (φ k + 1 : ℝ≥0) := by
              rw [hσ_def]; dsimp only
              rw [min_eq_left (by exact_mod_cast (hidx_lt k).le :
                ((idx k : ℕ) : ℝ≥0) ≤ (φ k : ℝ≥0) + 1)]
            rw [h1, h2]
            push_cast
            ring
          calc (p.1 : ℝ) - (σ k (idx k) : ℝ)
              ≤ (σ k (idx k + 1) : ℝ) - (σ k (idx k) : ℝ) :=
                sub_le_sub_right (NNReal.coe_le_coe.mpr (hidx_mem k).2) _
            _ = ((v - u : ℝ≥0) : ℝ) / ((φ k : ℝ) + 1) := hstep
            _ < ε := hk
        rw [hG_def]; dsimp only; rw [ite_eq_left hmem]
        refine (((hcont.tendsto p.1).comp hidx_tend).mul_const (ξ p.2)).congr fun k ↦ ?_
        rw [simpleHolding_of_mem_Ioc ((hσ_mono k).monotoneOn _) (hidx_lt k) (hidx_mem k) p.2,
          hb_def]
        rfl
      simpa only [Pi.zero_apply, sub_self, zero_pow two_ne_zero] using
        (hpt.sub (tendsto_const_nhds (x := G p.1 p.2))).pow 2
    · refine tendsto_const_nhds.congr fun k ↦ ?_
      have h0 : simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 = 0 := by
        rw [simpleHolding_def]
        refine sum_eq_zero fun i _ ↦ indicator_of_notMem (fun hsi ↦ hmem ?_) _
        exact ⟨(hσ_mem k i).1.trans_lt hsi.1, hsi.2.trans (hσ_mem k (i + 1)).2⟩
      rw [hG_def]; dsimp only; rw [ite_eq_right hmem, h0, sub_self, zero_pow two_ne_zero]

/-- Indicator-truncated product `1_{(u, v]} · Z · ξ` is `BrownianIntegrable` when `ξ` is bounded
and `ℱ_u`-measurable and `|Z_s| ≤ S ∈ L²(P)` on `[u, v]`. -/
private lemma brownianIntegrable_indicator_Ioc_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {Z : ℝ≥0 → Ω → ℝ}
    {ξ S : Ω → ℝ} {u v : ℝ≥0} {K : ℝ} (hK0 : 0 ≤ K)
    (hZ_pred : IsStronglyPredictable ℱ Z) (hS_L2 : MemLp S 2 P)
    (hZ_le : ∀ᵐ ω ∂P, ∀ s ∈ Icc u v, |Z s ω| ≤ S ω)
    (hξ_sm : StronglyMeasurable[ℱ u] ξ) (hξ_bdd : ∀ ω, |ξ ω| ≤ K) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ∈ Ioc u v then Z s ω * ξ ω else 0) := by
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc u v then Z s ω * ξ ω else 0
  let hunit : ℝ≥0 → Ω → ℝ := simpleHolding (fun i ↦ if i = 0 then u else v) 1 (fun _ ↦ ξ)
  have hG_eq : G = fun s ω ↦ Z s ω * hunit s ω := by
    ext s ω
    simp only [G, hunit, simpleHolding_def, Finset.sum_range_one, zero_add, Nat.one_ne_zero,
      ↓reduceIte, indicator_apply, mul_ite, mul_zero]
  have hG_pred : IsStronglyPredictable ℱ G := by
    rw [hG_eq]
    exact hZ_pred.mul (isStronglyPredictable_simpleHolding fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa only [↓reduceIte] using hξ_sm)
  refine ⟨hG_pred, fun T ↦ ?_⟩
  rw [show Ioc (0 : ℝ) ↑T = Ioc ((0 : ℝ≥0) : ℝ) ↑T from rfl,
    Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hdom : MemLp (fun p : ℝ≥0 × Ω ↦ K * S p.2) 2 ((timeMeasure T).prod P) := by
    have haesm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ K * S p.2) ((timeMeasure T).prod P) :=
      (hS_L2.aestronglyMeasurable.const_mul K).comp_snd
    exact (memLp_two_iff_integrable_sq haesm).mpr
      (((integrable_const (K ^ 2)).mul_prod hS_L2.integrable_sq).congr
        (.of_forall fun _ ↦ by ring))
  refine hdom.mono (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_le] with p hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [Function.uncurry, G]
  by_cases hmem : p.1 ∈ Ioc u v
  · rw [ite_eq_left hmem, abs_mul]
    have h1 : |Z p.1 p.2| ≤ S p.2 := hp p.1 ⟨hmem.1.le, hmem.2⟩
    rw [abs_of_nonneg (mul_nonneg hK0 ((abs_nonneg _).trans h1)), mul_comm]
    exact mul_le_mul (hξ_bdd p.2) h1 (abs_nonneg _) hK0
  · rw [ite_eq_right hmem, abs_zero]; exact abs_nonneg _

/-- Single-interval linear SDE: on `[u, v] ⊆ [0, t]` where `Z_s = Z_u exp(ξ (W_s - W_u) -
ξ² (s - u)/2)` with `ξ` bounded and `ℱ_u`-measurable and `|Z_s| ≤ S ∈ L²(P)`, the Itô integral
of `1_{(u, v]} · Z · ξ` over `[0, t]` equals `Z_v - Z_u` almost surely. -/
private lemma stochasticExp_sde_single_interval {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W Z : ℝ≥0 → Ω → ℝ} {ξ S : Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {u v t : ℝ≥0} (huv : u ≤ v) (hvt : v ≤ t) {K : ℝ} (hK0 : 0 ≤ K)
    (hZ_pred : IsStronglyPredictable ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ Z s ω))
    (hS_L2 : MemLp S 2 P) (hZ_le : ∀ᵐ ω ∂P, ∀ s ∈ Icc u v, |Z s ω| ≤ S ω)
    (hξ_sm : StronglyMeasurable[ℱ u] ξ) (hξ_bdd : ∀ ω, |ξ ω| ≤ K)
    (hZ_eq : ∀ᵐ ω ∂P, ∀ s ∈ Icc u v,
      Z s ω = Z u ω * Real.exp (ξ ω * (W s ω - W u ω) - (ξ ω) ^ 2 * ((s : ℝ) - (u : ℝ)) / 2)) :
    let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc u v then Z s ω * ξ ω else 0
    BrownianIntegrable ℱ P G ∧ hW.itoIntegral G t =ᵐ[P] fun ω ↦ Z v ω - Z u ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ if s ∈ Ioc u v then Z s ω * ξ ω else 0
  have hG_bi : BrownianIntegrable ℱ P G :=
    brownianIntegrable_indicator_Ioc_mul hK0 hZ_pred hS_L2 hZ_le hξ_sm hξ_bdd
  refine ⟨hG_bi, ?_⟩
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · have hG0 : G = 0 := by ext s ω; simp [G]
    change hW.itoIntegral G t =ᵐ[P] fun ω ↦ Z u ω - Z u ω
    rw [hG0]
    filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hω
    simpa only [Pi.zero_apply, sub_self] using hω
  let d : ℝ≥0 := v - u
  have hd_eq : u + d = v := add_tsub_cancel_of_le huv
  let grid (m : ℕ) (i : Fin (m + 1 + 1)) : ℝ≥0 := (i : ℝ≥0) * d / (m + 1 : ℝ≥0)
  have hgrid_mono (m : ℕ) : Monotone (grid m) := fun i j hij ↦ by
    dsimp only [grid]; gcongr; exact Fin.val_le_of_le hij
  have hgrid_zero (m : ℕ) : grid m 0 = 0 := by simp [grid]
  have hgrid_last (m : ℕ) : grid m (Fin.last (m + 1)) = d := by
    simp only [grid, Fin.val_last, Nat.cast_add, Nat.cast_one]
    exact mul_div_cancel_left₀ d (by positivity)
  have hgrid_mesh (m : ℕ) (i : Fin (m + 1)) :
      (grid m i.succ : ℝ) - (grid m i.castSucc : ℝ) ≤ (d : ℝ) / ((m : ℝ) + 1) := by
    simp only [grid, Fin.val_succ, Fin.val_castSucc, NNReal.coe_div, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)
  have hδ : Tendsto (fun m : ℕ ↦ (d : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hB : IsBrownianReal (shiftedBrownian W (fun _ ↦ (u : WithTop ℝ≥0))) P :=
    hW.isBrownianReal_shiftedBrownian hc (isStoppingTime_const ℱ u)
      (.of_forall fun _ ↦ WithTop.coe_ne_top)
  obtain ⟨φ, hφ, hqv_ae⟩ := hB.exists_strictMono_ae_hasPathwiseQuadVarAlong
    hgrid_mono hgrid_zero hgrid_last hgrid_mesh hδ
  let σ (k i : ℕ) : ℝ≥0 := u + (min i (φ k + 1) : ℝ≥0) * d / (φ k + 1 : ℝ≥0)
  let b (k i : ℕ) (ω : Ω) : ℝ := Z (σ k i) ω * ξ ω
  have hσ_mono (k : ℕ) : Monotone (σ k) := fun _ _ hij ↦ by
    dsimp only [σ]; gcongr
  have hσ_zero (k : ℕ) : σ k 0 = u := by simp [σ]
  have hσ_last (k : ℕ) : σ k (φ k + 1) = v := by
    simp only [σ, min_self, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel_left₀ d (by positivity), hd_eq]
  have hσ_mem (k i : ℕ) : σ k i ∈ Icc u v :=
    ⟨hσ_zero k ▸ hσ_mono k (Nat.zero_le i), by
      calc σ k i ≤ u + ((φ k : ℝ≥0) + 1) * d / (φ k + 1 : ℝ≥0) := by
            dsimp only [σ]; gcongr; exact min_le_right _ _
        _ = v := by rw [mul_div_cancel_left₀ d (by positivity), hd_eq]⟩
  have hb_sm (k i : ℕ) (_ : i < φ k + 1) : StronglyMeasurable[ℱ (σ k i)] (b k i) :=
    (hZ_pred.stronglyAdapted (σ k i)).mul (hξ_sm.mono (ℱ.mono (hσ_mem k i).1))
  have hb_L2 (k i : ℕ) (_ : i < φ k + 1) : MemLp (b k i) 2 P :=
    (hS_L2.const_mul K).mono (((hb_sm k i ‹_›).mono (ℱ.le _)).aestronglyMeasurable)
      (hZ_le.mono fun ω hω ↦ by
        dsimp only [b]
        have h1 : |Z (σ k i) ω| ≤ S ω := hω (σ k i) (hσ_mem k i)
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hK0 ((abs_nonneg _).trans h1)), mul_comm]
        exact mul_le_mul (hξ_bdd ω) h1 (abs_nonneg _) hK0)
  have hFollmer_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ simpleGains (σ k) (φ k + 1) (b k) W t ω)
      atTop (𝓝 (Z v ω - Z u ω)) := by
    filter_upwards [hqv_ae, hZ_eq] with ω hqv hZω
    have hexp := (tendsto_exp_ito hqv d.coe_nonneg (ξ ω)).const_mul (Z u ω)
    have hlim : Z u ω * (Real.exp (ξ ω * shiftedBrownian W (fun _ ↦ (u : WithTop ℝ≥0))
        ((d : ℝ).toNNReal) ω - ξ ω ^ 2 * (d : ℝ) / 2) -
        Real.exp (ξ ω * shiftedBrownian W (fun _ ↦ (u : WithTop ℝ≥0)) (0 : ℝ).toNNReal ω)) =
        Z v ω - Z u ω := by
      have hZv := hZω v ⟨huv, le_rfl⟩
      rw [Real.toNNReal_coe, Real.toNNReal_zero, shiftedBrownian_zero, mul_zero, Real.exp_zero,
        shiftedBrownian_const, add_comm d u, hd_eq, NNReal.coe_sub huv] at *
      rw [hZv]; ring
    rw [hlim] at hexp
    refine hexp.congr fun k ↦ ?_
    rw [mul_sum, simpleGains_def,
      ← Fin.sum_univ_eq_sum_range (fun j ↦
        b k j ω * (W (min (σ k (j + 1)) t) ω - W (min (σ k j) t) ω))]
    refine sum_congr rfl fun i _ ↦ ?_
    have hi_lt : i.val < φ k + 1 := i.isLt
    have hσi : σ k i.val = u + grid (φ k) i.castSucc := by
      simp [σ, grid, min_eq_left (by exact_mod_cast hi_lt.le :
        ((i.val : ℕ) : ℝ≥0) ≤ (φ k : ℝ≥0) + 1)]
    have hσs : σ k (i.val + 1) = u + grid (φ k) i.succ := by
      dsimp only [σ, grid]
      rw [min_eq_left (by exact_mod_cast hi_lt :
        ((i.val + 1 : ℕ) : ℝ≥0) ≤ (φ k : ℝ≥0) + 1), Fin.val_succ]
    have hZi : Z (σ k i.val) ω = Z u ω * Real.exp (ξ ω * (W (σ k i.val) ω - W u ω) -
        (ξ ω) ^ 2 * (grid (φ k) i.castSucc : ℝ) / 2) := by
      simpa only [hσi, NNReal.coe_add, add_sub_cancel_left] using hZω (σ k i.val) (hσ_mem k i.val)
    simp only [Real.toNNReal_coe, shiftedBrownian_const,
      min_eq_left ((hσ_mem k i.val).2.trans hvt), min_eq_left ((hσ_mem k (i.val + 1)).2.trans hvt),
      b, hZi]
    have h1 : grid (φ k) i.castSucc + u = σ k i.val := by rw [add_comm, hσi]
    have h2 : grid (φ k) i.succ + u = σ k (i.val + 1) := by rw [add_comm, hσs]
    rw [h1, h2]; ring
  have hL2_hold := tendsto_integral_sq_simpleHolding_sub_indicator (t := t) huv hK0 hZ_cont hS_L2
    hZ_le hξ_bdd hφ rfl hG_bi rfl hσ_mono hσ_zero hσ_last hσ_mem rfl
    (fun k ↦ brownianIntegrable_simpleHolding (hb_sm k) (hb_L2 k))
  have hL2_gains : Tendsto (fun k ↦ eLpNorm
      (simpleGains (σ k) (φ k + 1) (b k) W t - hW.itoIntegral G t) 2 P) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ (ENNReal.ofReal
        (∫ p, (simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2) ^ 2
          ∂((timeMeasure t).prod P))) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
          ((ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).comp hL2_hold)
    refine hupper.congr fun k ↦ Eq.symm ?_
    have hk_bi := brownianIntegrable_simpleHolding (hb_sm k) (hb_L2 k)
    have hlp : eLpNorm (simpleGains (σ k) (φ k + 1) (b k) W t - hW.itoIntegral G t) 2 P =
        eLpNorm (Function.uncurry (simpleHolding (σ k) (φ k + 1) (b k) - G)) 2
          ((timeMeasure t).prod P) := by
      rw [← hW.eLpNorm_itoIntegral_eq hc (hk_bi.sub hG_bi) t]
      refine eLpNorm_congr_ae ?_
      filter_upwards [(hW.itoIntegral_simpleHolding_indist hc ((hσ_mono k).monotoneOn _) (hb_sm k)
        (hb_L2 k)).ae_eq_eval t, (hW.itoIntegral_sub_indist hc hk_bi hG_bi).ae_eq_eval t]
        with ω h1 h2
      simp only [Pi.sub_apply, ← h1, h2]
    rw [hlp]
    have hd_lp := (hk_bi.memLp_timeMeasure t).sub (hG_bi.memLp_timeMeasure t)
    change eLpNorm (Function.uncurry (simpleHolding (σ k) (φ k + 1) (b k)) - Function.uncurry G) 2 _
      = _
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
      hd_lp.aestronglyMeasurable, ENNReal.toReal_ofNat]
    congr 1
    have hsq_int : Integrable (fun p : ℝ≥0 × Ω ↦
        (simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2) ^ 2) ((timeMeasure t).prod P) :=
      hd_lp.integrable_sq.congr (.of_forall fun _ ↦ rfl)
    rw [ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun p ↦ by
      change ‖simpleHolding (σ k) (φ k + 1) (b k) p.1 p.2 - G p.1 p.2‖ₑ ^ (2 : ℝ) = _
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  obtain ⟨ψ, hψ, hI_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) hL2_gains).exists_seq_tendsto_ae
  filter_upwards [hFollmer_ae, hI_ae] with ω hFω hIω
  exact tendsto_nhds_unique hIω (hFω.comp hψ.tendsto_atTop)

/-- Explicit exponential evolution of `hW.stochasticExp (simpleHolding τ n a)` on each subinterval
`[min (τ j) t, min (τ (j + 1)) t]` and constancy on `[min (τ n) t, t]`. -/
private lemma stochasticExp_simpleHolding_increment_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_L2 : ∀ j < n, MemLp (a j) 2 P) (t : ℝ≥0) :
    let H := simpleHolding τ n a
    let u (j : ℕ) : ℝ≥0 := min (τ j) t
    (∀ j < n, u j < u (j + 1) → ∀ᵐ ω ∂P, ∀ s ∈ Icc (u j) (u (j + 1)),
      hW.stochasticExp H s ω = hW.stochasticExp H (u j) ω *
        Real.exp (a j ω * (W s ω - W (u j) ω) - (a j ω) ^ 2 * ((s : ℝ) - (u j : ℝ)) / 2)) ∧
    hW.stochasticExp H (u n) =ᵐ[P] hW.stochasticExp H t := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H := simpleHolding τ n a
  let u (j : ℕ) : ℝ≥0 := min (τ j) t
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_simpleHolding ha_sm ha_L2
  have hH_loc := hH_bi.locallyBrownianIntegrable
  let Z₀ : ℝ≥0 → Ω → ℝ := fun s ω ↦ Real.exp (simpleGains τ n a W s ω - (1 / 2) * itoQuadVar H s ω)
  have hZ_eq_Z₀ : hW.stochasticExp H ≡ᵐ[P] Z₀ := by
    filter_upwards [(hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).trans
      (hW.itoIntegral_simpleHolding_indist hc hτ_mono ha_sm ha_L2)] with ω hω s
    dsimp only [Z₀]; rw [hW.stochasticExp_apply, hω s]
  refine ⟨fun j hj hlt ↦ ?_, ?_⟩
  · have huj_eq : u j = τ j := by
      refine min_eq_left (le_of_not_gt fun hgt ↦ hlt.ne ?_)
      dsimp only [u]
      rw [min_eq_right hgt.le,
        min_eq_right (hgt.le.trans (hτ_mono (Nat.le_of_lt hj) hj (Nat.le_succ j)))]
    filter_upwards [hZ_eq_Z₀, hH_loc.ae_integrableOn_sq] with ω hω hsq s hs
    rw [hω s, hω (u j)]; dsimp only [Z₀]; rw [← Real.exp_add]; congr 1
    have hsg : simpleGains τ n a W s ω - simpleGains τ n a W (u j) ω =
        a j ω * (W s ω - W (u j) ω) := by
      rw [simpleGains_def, simpleGains_def, ← sum_sub_distrib,
        sum_eq_single j (fun k hk hkj ↦ ?_) (fun h ↦ absurd (mem_range.mpr hj) h)]
      · have h1 : min (τ j) s = u j := by rw [huj_eq, min_eq_left (huj_eq ▸ hs.1)]
        have h2 : min (τ (j + 1)) s = s := min_eq_right (hs.2.trans (min_le_left _ _))
        have h3 : min (τ j) (u j) = u j := by rw [huj_eq, min_self]
        have h4 : min (τ (j + 1)) (u j) = u j := by
          rw [huj_eq, min_eq_right (hτ_mono (Nat.le_of_lt hj) hj (Nat.le_succ j))]
        rw [h1, h2, h3, h4]; ring
      · have hk_lt : k < n := mem_range.mp hk
        rcases lt_or_gt_of_ne hkj with hlt' | hgt'
        · have hk1 : τ (k + 1) ≤ u j := huj_eq ▸ hτ_mono hk_lt (Nat.le_of_lt hj) hlt'
          have hk0 : τ k ≤ u j := (hτ_mono (Nat.le_of_lt hk_lt) hk_lt (Nat.le_succ k)).trans hk1
          rw [min_eq_left (hk1.trans hs.1), min_eq_left (hk0.trans hs.1),
            min_eq_left hk1, min_eq_left hk0, sub_self]
        · have hk0 : u (j + 1) ≤ τ k :=
            (min_le_left _ _).trans (hτ_mono hj (Nat.le_of_lt hk_lt) hgt')
          have hk1 : u (j + 1) ≤ τ (k + 1) :=
            hk0.trans (hτ_mono (Nat.le_of_lt hk_lt) hk_lt (Nat.le_succ k))
          rw [min_eq_right (hs.2.trans hk1), min_eq_right (hs.2.trans hk0),
            min_eq_right (hlt.le.trans hk1), min_eq_right (hlt.le.trans hk0), sub_self, sub_self,
            mul_zero, sub_self]
    have hqv : itoQuadVar H s ω - itoQuadVar H (u j) ω = (a j ω) ^ 2 * ((s : ℝ) - (u j : ℝ)) := by
      rw [itoQuadVar_apply, itoQuadVar_apply, ← Ioc_union_Ioc_eq_Ioc (zero_le (a := u j)) hs.1,
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hsq (u j))
          ((hsq s).mono_set (Ioc_subset_Ioc_left (zero_le (a := u j)))), add_sub_cancel_left]
      have hcongr : ∫ r in Ioc (u j) s, (H r ω) ^ 2 ∂nnvolume =
          ∫ _ in Ioc (u j) s, (a j ω) ^ 2 ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
          have hr' : r ∈ Ioc (τ j) (τ (j + 1)) :=
            ⟨huj_eq ▸ hr.1, hr.2.trans (hs.2.trans (min_le_left _ _))⟩
          dsimp only [H]
          rw [simpleHolding_of_mem_Ioc hτ_mono hj hr' ω]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc,
        ENNReal.coe_toReal, NNReal.coe_sub hs.1, mul_comm]
    linarith
  · filter_upwards [hZ_eq_Z₀, hH_loc.ae_integrableOn_sq] with ω hω hsq
    rw [hω (u n), hω t]; dsimp only [Z₀]; congr 1
    have hsg : simpleGains τ n a W (u n) ω = simpleGains τ n a W t ω := by
      rw [simpleGains_def, simpleGains_def]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < n := mem_range.mp hj
      have h1 : min (τ (j + 1)) (u n) = min (τ (j + 1)) t := by
        dsimp only [u]; rw [← min_assoc, min_eq_left (hτ_mono hj_lt (Set.mem_Iic.mpr le_rfl) hj_lt)]
      have h2 : min (τ j) (u n) = min (τ j) t := by
        dsimp only [u]
        rw [← min_assoc,
          min_eq_left (hτ_mono (Nat.le_of_lt hj_lt) (Set.mem_Iic.mpr le_rfl) hj_lt.le)]
      rw [h1, h2]
    have hqv : itoQuadVar H (u n) ω = itoQuadVar H t ω := by
      rw [itoQuadVar_apply, itoQuadVar_apply,
        ← Ioc_union_Ioc_eq_Ioc (zero_le (a := u n)) (min_le_right (τ n) t),
        setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (hsq (u n))
          ((hsq t).mono_set (Ioc_subset_Ioc_left (zero_le (a := u n))))]
      have hzero : ∫ s in Ioc (u n) t, (H s ω) ^ 2 ∂nnvolume = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
          have hgt : τ n < s := by
            have := hs.1; dsimp only [u] at this; rw [min_lt_iff] at this
            exact this.resolve_right (not_lt_of_ge hs.2)
          have hHs : H s ω = 0 := by
            dsimp only [H]; rw [simpleHolding_def]
            exact sum_eq_zero fun j hj ↦ indicator_of_notMem
              (fun (hsj : s ∈ Ioc (τ j) (τ (j + 1))) ↦ not_lt_of_ge (hsj.2.trans
                (hτ_mono (mem_range.mp hj) (Set.mem_Iic.mpr le_rfl) (mem_range.mp hj))) hgt) _
          rw [hHs, zero_pow two_ne_zero]
      rw [hzero, add_zero]
    rw [hsg, hqv]

/-- Linear SDE for bounded simple holdings `H = simpleHolding τ n a`. -/
private lemma stochasticExp_sde_simpleHolding {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {K : ℝ} (hK0 : 0 ≤ K) {n : ℕ} {τ : ℕ → ℝ≥0} {a : ℕ → Ω → ℝ}
    (hτ0 : τ 0 = 0) (hτ_mono : MonotoneOn τ (Set.Iic n))
    (ha_sm : ∀ j < n, StronglyMeasurable[ℱ (τ j)] (a j))
    (ha_bdd : ∀ j < n, ∀ ω, |a j ω| ≤ K) (t : ℝ≥0) :
    hW.stochasticExp (simpleHolding τ n a) t =ᵐ[P] fun ω ↦ 1 +
      hW.localItoIntegral (fun s ω' ↦
        hW.stochasticExp (simpleHolding τ n a) s ω' * simpleHolding τ n a s ω') t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := simpleHolding τ n a
  have ha_L2 (j : ℕ) (hj : j < n) : MemLp (a j) 2 P :=
    MemLp.of_bound ((ha_sm j hj).mono (ℱ.le _)).aestronglyMeasurable K
      (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using ha_bdd j hj ω)
  have hH_bi : BrownianIntegrable ℱ P H := brownianIntegrable_simpleHolding ha_sm ha_L2
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hH_bdd (s : ℝ≥0) (ω : Ω) : |H s ω| ≤ K := by
    by_cases hex : ∃ j ∈ range n, s ∈ Ioc (τ j) (τ (j + 1))
    · obtain ⟨j, hj, hsj⟩ := hex
      dsimp only [H]
      rw [simpleHolding_of_mem_Ioc hτ_mono (mem_range.mp hj) hsj ω]
      exact ha_bdd j (mem_range.mp hj) ω
    · rw [show H s ω = 0 by
        dsimp only [H]; rw [simpleHolding_def]; exact sum_eq_zero fun j hj ↦
          indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _, abs_zero]; exact hK0
  let Z : ℝ≥0 → Ω → ℝ := hW.stochasticExp H
  have hqv_le := itoQuadVar_le_sq_mul_of_bdd hH_loc hK0 hH_bdd t
  have hZ_mart := (hW.martingale_stochasticExp_of_bdd hc hH_bi.isStronglyPredictable hK0 hH_bdd).1
  have hZ_cont := hW.ae_continuous_stochasticExp hc hH_loc
  have hZ_L2 : MemLp (Z t) 2 P := by
    simpa only [ENNReal.ofReal_ofNat] using
      (hW.memLp_stochasticExp_of_itoQuadVar_le hc hH_loc hqv_le one_le_two).1
  let S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |Z u ω|) '' Icc 0 t)
  have hS_L2 : MemLp S 2 P := hZ_mart.memLp_sSup_abs_Icc hZ_cont t hZ_L2
  have hZ_le_S : ∀ᵐ ω ∂P, ∀ s ∈ Icc 0 t, |Z s ω| ≤ S ω :=
    hZ_cont.mono fun ω hcont s hs ↦
      le_csSup (isCompact_Icc.image hcont.abs).bddAbove ⟨s, hs, rfl⟩
  obtain ⟨hincr, hZn_eq_Zt⟩ := stochasticExp_simpleHolding_increment_eq hW hc hτ_mono ha_sm ha_L2 t
  let u (j : ℕ) : ℝ≥0 := min (τ j) t
  let G (j : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if s ∈ Ioc (u j) (u (j + 1)) then Z s ω * a j ω else 0
  have hbi_zero : BrownianIntegrable ℱ P (0 : ℝ≥0 → Ω → ℝ) :=
    ⟨stronglyMeasurable_const, fun _ ↦ memLp_const 0⟩
  have hseg (j : ℕ) (hj : j < n) :
      BrownianIntegrable ℱ P (G j) ∧
      hW.itoIntegral (G j) t =ᵐ[P] fun ω ↦ Z (u (j + 1)) ω - Z (u j) ω := by
    have hle : u j ≤ u (j + 1) := min_le_min_right t (hτ_mono (Nat.le_of_lt hj) hj (Nat.le_succ j))
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hG0 : G j = 0 := by ext s ω; simp [G, heq]
      refine ⟨hG0 ▸ hbi_zero, ?_⟩
      filter_upwards [(hW.itoIntegral_zero_indist hc).ae_eq_eval t] with ω hω
      simpa [hG0, heq] using hω
    have huj_eq : u j = τ j := by
      refine min_eq_left (le_of_not_gt fun hgt ↦ hlt.ne ?_)
      dsimp only [u]
      rw [min_eq_right hgt.le,
        min_eq_right (hgt.le.trans (hτ_mono (Nat.le_of_lt hj) hj (Nat.le_succ j)))]
    exact stochasticExp_sde_single_interval hW hc hlt.le (min_le_right _ _) hK0
      (hW.isStronglyPredictable_stochasticExp hH_bi.isStronglyPredictable) hZ_cont hS_L2
      (hZ_le_S.mono fun ω hω s hs ↦ hω s ⟨bot_le, hs.2.trans (min_le_right _ _)⟩)
      (by have h := ha_sm j hj; rwa [← huj_eq] at h) (ha_bdd j hj) (hincr j hj hlt)
  have hsum (k : ℕ) (hk : k ≤ n) :
      BrownianIntegrable ℱ P (fun s ω ↦ ∑ j ∈ range k, G j s ω) ∧
      hW.itoIntegral (fun s ω ↦ ∑ j ∈ range k, G j s ω) t =ᵐ[P] fun ω ↦ Z (u k) ω - Z 0 ω := by
    induction k with
    | zero =>
      have hu0 : u 0 = 0 := by simp [u, hτ0]
      have hfn0 : (fun s ω ↦ ∑ j ∈ range 0, G j s ω) = (0 : ℝ≥0 → Ω → ℝ) := by
        ext s ω; simp
      rw [hfn0, hu0]
      refine ⟨hbi_zero, ?_⟩
      exact ((hW.itoIntegral_zero_indist hc).ae_eq_eval t).mono fun ω hω ↦ by
        simpa only [Pi.zero_apply, sub_self] using hω
    | succ k ih =>
      obtain ⟨hbi_k, heq_k⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨hbi_j, heq_j⟩ := hseg k hk
      have hrew : (fun s ω ↦ ∑ j ∈ range (k + 1), G j s ω) =
          (fun s ω ↦ ∑ j ∈ range k, G j s ω) + G k := by
        ext s ω; exact sum_range_succ _ k
      rw [hrew]
      refine ⟨hbi_k.add hbi_j, ?_⟩
      filter_upwards [(hW.itoIntegral_add_indist hc hbi_k hbi_j).ae_eq_eval t, heq_k, heq_j]
        with ω hadd h1 h2
      rw [hadd, Pi.add_apply, Pi.add_apply, h1, h2]; ring
  obtain ⟨hbi_tot, heq_tot⟩ := hsum n le_rfl
  have htot_eq : (fun s ω ↦ ∑ j ∈ range n, G j s ω) =
      fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then Z s ω * H s ω else 0 := by
    ext s ω
    by_cases hst : (s : WithTop ℝ≥0) ≤ t
    · rw [ite_eq_left hst]
      have hst' : s ≤ t := WithTop.coe_le_coe.mp hst
      dsimp only [H]; rw [simpleHolding_def, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      dsimp only [G]; rw [indicator_apply, mul_ite, mul_zero]
      have hiff : s ∈ Ioc (u j) (u (j + 1)) ↔ s ∈ Ioc (τ j) (τ (j + 1)) := by
        simp only [Set.mem_Ioc, u, min_lt_iff, le_min_iff, hst', not_lt_of_ge hst', or_false,
          and_true]
      simp only [hiff]
    · rw [ite_eq_right hst]
      have hgt : t < s := lt_of_not_ge (fun h ↦ hst (WithTop.coe_le_coe.mpr h))
      exact sum_eq_zero fun j _ ↦
        ite_eq_right fun hsj ↦ not_lt_of_ge (hsj.2.trans (min_le_right _ _)) hgt
  rw [htot_eq] at hbi_tot heq_tot
  have hstop := (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc
    (hW.locallyBrownianIntegrable_stochasticExp_mul hc hH_loc)
    (isStoppingTime_const ℱ t) hbi_tot).ae_eq_eval t
  filter_upwards [heq_tot, hZn_eq_Zt, hW.stochasticExp_zero_time_ae_eq hc hH_loc, hstop]
    with ω h1 h2 h3 h4
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (t : WithTop ℝ≥0)) le_rfl] at h4
  dsimp only [Z] at h1 h2 h4
  rw [Pi.one_apply] at h3
  rw [h4, h1, h2, h3]; ring

/-- Horizon-stopped `Z · H` is globally `BrownianIntegrable` whenever `itoQuadVar H t ≤ B` a.s. -/
private lemma brownianIntegrable_ite_stochasticExp_mul_of_itoQuadVar_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W H : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H)
    {t : ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hQB : ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ B) :
    BrownianIntegrable ℱ P (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then
      hW.stochasticExp H s ω * H s ω else 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let ZH_t : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp H s ω * H s ω else 0
  have hpred : IsStronglyPredictable ℱ ZH_t :=
    ((hW.locallyBrownianIntegrable_stochasticExp_mul hc hH).ite_le
      (isStoppingTime_const ℱ t)).isStronglyPredictable
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar H t ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((((isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted t).mono
          (ℱ.le t)).aestronglyMeasurable.const_mul _))
      (Real.exp ((1 / 2) * B))
      (hQB.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
  have hmart := hW.martingale_stochasticExp_min_of_novikov hc hH hNov
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ hW.stochasticExp H (min u t) ω) :=
    (hW.ae_continuous_stochasticExp hc hH).mono fun ω hω ↦
      hω.comp (continuous_id.min continuous_const)
  have hZ_L2 : MemLp (hW.stochasticExp H (min t t)) 2 P := by
    rw [min_self]
    simpa only [ENNReal.ofReal_ofNat] using
      (hW.memLp_stochasticExp_of_itoQuadVar_le hc hH hQB one_le_two).1
  let S : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t)
  have hS_L2 : MemLp S 2 P := hmart.memLp_sSup_abs_Icc hZ_cont t hZ_L2
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [show Ioc (0 : ℝ) ↑T = Ioc ((0 : ℝ≥0) : ℝ) ↑T from rfl,
    Measure.comap_coe_nnreal_restrict_Ioc, ← nnvolume_def]
  have haesm := (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable
    (μ := (nnvolume.restrict (Ioc 0 T)).prod P)
  refine (memLp_two_iff_integrable_sq haesm).mpr ⟨haesm.pow 2, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  change (∫⁻ p, ‖(Function.uncurry ZH_t ^ 2) p‖ₑ ∂(nnvolume.restrict (Ioc 0 T)).prod P) < ∞
  rw [lintegral_prod_symm _ (haesm.pow 2).eNorm]
  refine (lintegral_mono_ae (g := fun ω ↦ ENNReal.ofReal (B * S ω ^ 2)) ?_).trans_lt ?_
  · filter_upwards [hW.ae_continuous_stochasticExp hc hH, hH.ae_integrableOn_sq, hQB]
      with ω hcont hsq hqB
    have hbdd : BddAbove ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t) :=
      (isCompact_Icc.image (hcont.comp (continuous_id.min continuous_const)).abs).bddAbove
    have hle_s (s : ℝ≥0) (hs : s ∈ Ioc 0 t) :
        ‖(ZH_t s ω) ^ 2‖ₑ ≤ ENNReal.ofReal (S ω ^ 2 * (H s ω) ^ 2) := by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [ZH_t]; rw [ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
      have hZle : |hW.stochasticExp H s ω| ≤ S ω :=
        le_csSup hbdd ⟨s, ⟨bot_le, hs.2⟩, by simp [min_eq_left hs.2]⟩
      calc (hW.stochasticExp H s ω * H s ω) ^ 2
          = |hW.stochasticExp H s ω| ^ 2 * (H s ω) ^ 2 := by rw [mul_pow, sq_abs]
        _ ≤ S ω ^ 2 * (H s ω) ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hZle 2) (sq_nonneg _)
    calc (∫⁻ s in Ioc 0 T, ‖(Function.uncurry ZH_t ^ 2) (s, ω)‖ₑ ∂nnvolume)
        ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (S ω ^ 2 * (H s ω) ^ 2) ∂nnvolume := by
          rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun s ↦ ?_
          by_cases hst : s ∈ Ioc 0 t
          · rw [indicator_of_mem hst]
            by_cases hsT : s ∈ Ioc 0 T
            · rw [indicator_of_mem hsT]; exact hle_s s hst
            · rw [indicator_of_notMem hsT]; exact bot_le
          · rw [indicator_of_notMem hst]
            by_cases hsT : s ∈ Ioc 0 T
            · rw [indicator_of_mem hsT]; dsimp only [Pi.pow_apply, Function.uncurry, ZH_t]
              have hnot : ¬ (s : WithTop ℝ≥0) ≤ t := fun h ↦ hst ⟨hsT.1, WithTop.coe_le_coe.mp h⟩
              rw [ite_eq_right hnot]; simp
            · rw [indicator_of_notMem hsT]
      _ = ENNReal.ofReal (∫ s in Ioc 0 t, S ω ^ 2 * (H s ω) ^ 2 ∂nnvolume) :=
          (ofReal_integral_eq_lintegral_ofReal ((hsq t).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
      _ ≤ ENNReal.ofReal (B * S ω ^ 2) := by
          rw [integral_const_mul, ← itoQuadVar_apply, mul_comm (S ω ^ 2)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hqB (sq_nonneg _))
  · rw [← ofReal_integral_eq_lintegral_ofReal (hS_L2.integrable_sq.const_mul B)
      (.of_forall fun _ ↦ mul_nonneg hB (sq_nonneg _))]
    exact ENNReal.ofReal_lt_top

/-- `L⁴` moment bound, `L²` integrability, and stopped-martingale property for `hW.stochasticExp G`
under a uniform horizon quadratic-variation bound `itoQuadVar G t ≤ B` a.s. -/
private lemma stochasticExp_L4_and_martingale_of_itoQuadVar_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W G : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hG : LocallyBrownianIntegrable ℱ P G) {t : ℝ≥0} {B : ℝ}
    (hQG : ∀ᵐ ω ∂P, itoQuadVar G t ω ≤ B) :
    ∫ ω, (hW.stochasticExp G t ω) ^ 4 ∂P ≤ Real.exp (6 * B) ∧
    Integrable (fun ω ↦ (hW.stochasticExp G t ω) ^ 4) P ∧
    MemLp (hW.stochasticExp G t) 2 P ∧
    Martingale (fun u ↦ hW.stochasticExp G (min u t)) ℱ P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h4 := hW.memLp_stochasticExp_of_itoQuadVar_le hc hG hQG (p := 4) (by norm_num)
  have h2 := hW.memLp_stochasticExp_of_itoQuadVar_le hc hG hQG (p := 2) one_le_two
  have hpow4 : (fun ω ↦ (hW.stochasticExp G t ω) ^ 4) =
      fun ω ↦ (hW.stochasticExp G t ω) ^ (4 : ℝ) := by ext ω; exact (Real.rpow_natCast _ 4).symm
  have h4_int : Integrable (fun ω ↦ (hW.stochasticExp G t ω) ^ 4) P := by
    have hm4 : MemLp (hW.stochasticExp G t) 4 P := by simpa only [ENNReal.ofReal_ofNat] using h4.1
    refine ⟨hm4.aestronglyMeasurable.pow 4, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    have hfin := hm4.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 4) ENNReal.ofNat_ne_top
      hm4.aestronglyMeasurable, ENNReal.toReal_ofNat] at hfin
    have hlt : ∫⁻ ω, ‖hW.stochasticExp G t ω‖ₑ ^ (4 : ℝ) ∂P < ∞ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at hfin
      exact lt_irrefl _ hfin
    exact (lintegral_congr fun ω ↦ by rw [eNorm_pow, ENNReal.rpow_ofNat]).trans_lt hlt
  have hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar G t ω)) P :=
    Integrable.of_bound
      (Real.continuous_exp.comp_aestronglyMeasurable
        ((((isStronglyPredictable_itoQuadVar hG.isStronglyPredictable).stronglyAdapted t).mono
          (ℱ.le t)).aestronglyMeasurable.const_mul _))
      (Real.exp ((1 / 2) * B))
      (hQG.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω (by norm_num)))
  refine ⟨by rw [hpow4]; simpa only [show (4 : ℝ) * (4 - 1) / 2 = 6 by norm_num] using h4.2,
    h4_int, by simpa only [ENNReal.ofReal_ofNat] using h2.1,
    hW.martingale_stochasticExp_min_of_novikov hc hG hNov⟩

/-- Extracts a subsequence along which `∫_{Ioc 0 t} (Hm - H)² → 0` a.s. and
`hW.stochasticExp (Hm (ψ k)) t → hW.stochasticExp H t` in `L²(P)`. -/
private lemma exists_subseq_tendsto_integral_sq_stochasticExp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {B : ℝ}
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hHm_qv : ∀ m, ∀ᵐ ω ∂P, itoQuadVar (Hm m) t ω ≤ B)
    (hH_qv : ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ B)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ,
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ s in Ioc 0 t, (Hm (ψ k) s ω - H s ω) ^ 2 ∂nnvolume)
        atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ∫ ω, (hW.stochasticExp (Hm (ψ k)) t ω -
        hW.stochasticExp H t ω) ^ 2 ∂P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Qdiff (m : ℕ) (ω : Ω) : ℝ := ∫ s in Ioc 0 t, (Hm m s ω - H s ω) ^ 2 ∂nnvolume
  have hQdiff_meas : TendstoInMeasure P Qdiff atTop (0 : Ω → ℝ) := by
    have hL1 : Tendsto (fun m ↦ eLpNorm (Qdiff m - 0) 1 P) atTop (𝓝 0) := by
      have hsq : Tendsto (fun m ↦ (eLpNorm (Function.uncurry (Hm m) - Function.uncurry H) 2
          ((timeMeasure t).prod P)) ^ (2 : ℝ)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] using
          (ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0 |>.comp hL2
      refine hsq.congr fun m ↦ ?_
      have hd := ((hHm_bi m).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)
      have hQ_aem : AEStronglyMeasurable (Qdiff m) P :=
        hd.integrable_sq.integral_prod_right.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
          dsimp only [Qdiff]; rw [timeMeasure_def, nnvolume_def]; rfl)
      rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm hQ_aem,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
          hd.aestronglyMeasurable, ENNReal.toReal_ofNat, ← ENNReal.rpow_mul,
        show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
        lintegral_prod_symm _ (hd.aestronglyMeasurable.eNorm.pow_const 2)]
      refine lintegral_congr_ae (hd.integrable_sq.prod_left_ae.mono fun ω hω ↦ ?_)
      dsimp only
      have hnn : 0 ≤ Qdiff m ω := integral_nonneg fun _ ↦ sq_nonneg _
      rw [Real.eNorm_eq_ofReal hnn, timeMeasure_def, ← nnvolume_def]
      change ∫⁻ s in Ioc 0 t, ‖Hm m s ω - H s ω‖ₑ ^ (2 : ℝ) ∂nnvolume =
        ENNReal.ofReal (∫ s in Ioc 0 t, (Hm m s ω - H s ω) ^ 2 ∂nnvolume)
      rw [ofReal_integral_eq_lintegral_ofReal (by
        simpa only [timeMeasure_def, ← nnvolume_def, Pi.sub_apply, Function.uncurry] using hω)
        (.of_forall fun _ ↦ sq_nonneg _)]
      exact setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    exact tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (by simpa only [sub_zero] using hL1)
  have hI_meas : TendstoInMeasure P (fun m ↦ hW.itoIntegral (Hm m) t) atTop (hW.itoIntegral H t) :=
    tendstoInMeasure_of_tendsto_eLpNorm (OfNat.ofNat_ne_zero 2) <| hL2.congr fun m ↦ by
      change eLpNorm (Function.uncurry (Hm m - H)) 2 _ = _
      rw [← hW.eLpNorm_itoIntegral_eq hc ((hHm_bi m).sub hH_bi) t]
      exact eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hHm_bi m) hH_bi).ae_eq_eval t)
  have hQ_meas : TendstoInMeasure P (fun m ω ↦ itoQuadVar (Hm m) t ω) atTop
      (fun ω ↦ itoQuadVar H t ω) :=
    tendstoInMeasure_itoQuadVar_of_tendsto_eLpNorm
      (fun m ↦ (hHm_bi m).memLp_timeMeasure t) (hH_bi.memLp_timeMeasure t) hL2
  obtain ⟨φ₁, hφ₁, hI_ae⟩ := hI_meas.exists_seq_tendsto_ae
  obtain ⟨φ₂, hφ₂, hQ_ae⟩ := (hQ_meas.comp hφ₁.tendsto_atTop).exists_seq_tendsto_ae
  obtain ⟨φ₃, hφ₃, hQd_ae⟩ :=
    ((hQdiff_meas.comp hφ₁.tendsto_atTop).comp hφ₂.tendsto_atTop).exists_seq_tendsto_ae
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂ ∘ φ₃
  have hZ_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ hW.stochasticExp (Hm (ψ k)) t ω) atTop
      (𝓝 (hW.stochasticExp H t ω)) := by
    filter_upwards [hI_ae, hQ_ae, (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t,
      ae_all_iff.mpr fun k ↦
        (hW.localItoIntegral_eq_itoIntegral_indist hc (hHm_bi (ψ k))).ae_eq_eval t]
      with ω hIω hQω hH_eq hHm_eq
    rw [hW.stochasticExp_apply, hH_eq]
    refine ((Real.continuous_exp.tendsto _).comp
      ((hIω.comp (hφ₂.comp hφ₃).tendsto_atTop).sub
        (tendsto_const_nhds.mul (hQω.comp hφ₃.tendsto_atTop)))).congr fun k ↦ ?_
    change Real.exp (hW.itoIntegral (Hm (ψ k)) t ω - 1 / 2 * itoQuadVar (Hm (ψ k)) t ω) = _
    rw [hW.stochasticExp_apply, hHm_eq k]
  have hH_4 := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    hH_bi.locallyBrownianIntegrable hH_qv
  have hHm_4 (k : ℕ) := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    (hHm_bi (ψ k)).locallyBrownianIntegrable (hHm_qv (ψ k))
  refine ⟨ψ, hQd_ae, ?_⟩
  have hbd (k : ℕ) : ∫⁻ ω, ‖(hW.stochasticExp (Hm (ψ k)) t ω - hW.stochasticExp H t ω) ^ 2‖ₑ ^
      (2 : ℝ) ∂P ≤ ENNReal.ofReal (16 * Real.exp (6 * B)) := by
    have hdom : Integrable (fun ω ↦ 8 * (hW.stochasticExp (Hm (ψ k)) t ω) ^ 4 +
        8 * (hW.stochasticExp H t ω) ^ 4) P :=
      ((hHm_4 k).2.1.const_mul 8).add (hH_4.2.1.const_mul 8)
    have hle_pt (ω : Ω) : ‖(hW.stochasticExp (Hm (ψ k)) t ω - hW.stochasticExp H t ω) ^ 2‖ₑ ^
          (2 : ℝ) ≤
        ENNReal.ofReal (8 * (hW.stochasticExp (Hm (ψ k)) t ω) ^ 4 +
          8 * (hW.stochasticExp H t ω) ^ 4) := by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.rpow_two,
        ← ENNReal.ofReal_pow (sq_nonneg _) 2]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 (a b : ℝ) : ((a - b) ^ 2) ^ 2 ≤ 8 * a ^ 4 + 8 * b ^ 4 := by
        have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a + b)]
        have h2 : (a ^ 2 + b ^ 2) ^ 2 ≤ 2 * (a ^ 4 + b ^ 4) := by
          nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
        nlinarith [sq_nonneg (a - b)]
      exact h4 _ _
    calc ∫⁻ ω, ‖(hW.stochasticExp (Hm (ψ k)) t ω - hW.stochasticExp H t ω) ^ 2‖ₑ ^ (2 : ℝ) ∂P
        ≤ ∫⁻ ω, ENNReal.ofReal (8 * (hW.stochasticExp (Hm (ψ k)) t ω) ^ 4 +
            8 * (hW.stochasticExp H t ω) ^ 4) ∂P := lintegral_mono hle_pt
      _ = ENNReal.ofReal (∫ ω, 8 * (hW.stochasticExp (Hm (ψ k)) t ω) ^ 4 +
            8 * (hW.stochasticExp H t ω) ^ 4 ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal hdom
            (.of_forall fun _ ↦ add_nonneg (mul_nonneg (by norm_num) (by positivity))
              (mul_nonneg (by norm_num) (by positivity)))).symm
      _ ≤ ENNReal.ofReal (16 * Real.exp (6 * B)) := by
          rw [integral_add ((hHm_4 k).2.1.const_mul 8) (hH_4.2.1.const_mul 8),
            integral_const_mul, integral_const_mul]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hHm_4 k).1, hH_4.1])
  obtain ⟨_, _, hset⟩ := tendsto_setIntegral_of_ae_tendsto_of_lintegral_rpow_le
    (f := fun k ω ↦ (hW.stochasticExp (Hm (ψ k)) t ω - hW.stochasticExp H t ω) ^ 2)
    (g := fun _ ↦ (0 : ℝ)) one_lt_two ENNReal.ofReal_ne_top
    (fun k ↦ (((hHm_4 k).2.2.1.sub hH_4.2.2.1).aestronglyMeasurable.pow 2)) hbd
    (hZ_ae.mono fun ω hω ↦ by
      simpa only [sub_self, zero_pow two_ne_zero] using
        (hω.sub (tendsto_const_nhds (x := hW.stochasticExp H t ω))).pow 2)
  simpa only [setIntegral_univ, integral_zero] using hset univ

/-- Pointwise-in-`ω` `L²(timeMeasure t)` split bound for the horizon-stopped difference
`Z_G · G - Z_H · H` in terms of pathwise suprema on `[0, t]` and quadratic variation. -/
private lemma lintegral_sq_stochasticExp_mul_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W G H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {t : ℝ≥0} {B : ℝ} (hG_bi : BrownianIntegrable ℱ P G) (hH_bi : BrownianIntegrable ℱ P H)
    (hG_qv : ∀ᵐ ω ∂P, itoQuadVar G t ω ≤ B) :
    ∀ᵐ ω ∂P,
      (∫⁻ s, ‖(Function.uncurry
        ((fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then
            hW.stochasticExp G s ω * G s ω else 0) -
         (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then
            hW.stochasticExp H s ω * H s ω else 0))) (s, ω)‖ₑ ^ (2 : ℝ) ∂(timeMeasure t)) ≤
      ENNReal.ofReal (2 * B *
        (sSup ((fun u ↦ |hW.stochasticExp G (min u t) ω -
          hW.stochasticExp H (min u t) ω|) '' Icc 0 t)) ^ 2 +
        2 * (sSup ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t)) ^ 2 *
          ∫ s in Ioc 0 t, (G s ω - H s ω) ^ 2 ∂nnvolume) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let S_diff (ω : Ω) : ℝ :=
    sSup ((fun u ↦ |hW.stochasticExp G (min u t) ω - hW.stochasticExp H (min u t) ω|) '' Icc 0 t)
  let S_H (ω : Ω) : ℝ := sSup ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t)
  filter_upwards [hW.ae_continuous_stochasticExp hc hG_bi.locallyBrownianIntegrable,
    hW.ae_continuous_stochasticExp hc hH_bi.locallyBrownianIntegrable,
    hG_bi.locallyBrownianIntegrable.ae_integrableOn_sq,
    hH_bi.locallyBrownianIntegrable.ae_integrableOn_sq, hG_qv]
    with ω hc1 hc2 hsq1 hsq2 hq1
  have hbdd1 : BddAbove ((fun u ↦ |hW.stochasticExp G (min u t) ω -
      hW.stochasticExp H (min u t) ω|) '' Icc 0 t) :=
    (isCompact_Icc.image ((hc1.comp (continuous_id.min continuous_const)).sub
      (hc2.comp (continuous_id.min continuous_const))).abs).bddAbove
  have hbdd2 : BddAbove ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t) :=
    (isCompact_Icc.image (hc2.comp (continuous_id.min continuous_const)).abs).bddAbove
  have hdom_s : IntegrableOn (fun s ↦ 2 * (G s ω) ^ 2 + 2 * (H s ω) ^ 2) (Ioc 0 t) nnvolume :=
    ((hsq1 t).const_mul 2).add ((hsq2 t).const_mul 2)
  have hsub_int : IntegrableOn (fun s ↦ (G s ω - H s ω) ^ 2) (Ioc 0 t) nnvolume :=
    hdom_s.mono' (((((hG_bi.isStronglyPredictable.sub hH_bi.isStronglyPredictable).pow 2).mono
      ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [sq_nonneg (G s ω + H s ω)])
  rw [timeMeasure_def, ← nnvolume_def]
  calc (∫⁻ s in Ioc 0 t,
          ‖(if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp G s ω * G s ω else 0) -
           (if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp H s ω * H s ω else 0)‖ₑ ^ (2 : ℝ)
          ∂nnvolume)
      ≤ ∫⁻ s in Ioc 0 t, ENNReal.ofReal (2 * (S_diff ω) ^ 2 * (G s ω) ^ 2 +
          2 * (S_H ω) ^ 2 * (G s ω - H s ω) ^ 2) ∂nnvolume := by
        refine lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_)
        rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
          sq_abs]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [ite_eq_left (WithTop.coe_le_coe.mpr hs.2), ite_eq_left (WithTop.coe_le_coe.mpr hs.2)]
        have h1 : |hW.stochasticExp G s ω - hW.stochasticExp H s ω| ≤ S_diff ω :=
          le_csSup hbdd1 ⟨s, ⟨bot_le, hs.2⟩, by simp [min_eq_left hs.2]⟩
        have h2 : |hW.stochasticExp H s ω| ≤ S_H ω :=
          le_csSup hbdd2 ⟨s, ⟨bot_le, hs.2⟩, by simp [min_eq_left hs.2]⟩
        have hsplit : hW.stochasticExp G s ω * G s ω - hW.stochasticExp H s ω * H s ω =
            (hW.stochasticExp G s ω - hW.stochasticExp H s ω) * G s ω +
              hW.stochasticExp H s ω * (G s ω - H s ω) := by ring
        rw [hsplit]
        have hsq1' : (hW.stochasticExp G s ω - hW.stochasticExp H s ω) ^ 2 ≤ (S_diff ω) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hsq2' : (hW.stochasticExp H s ω) ^ 2 ≤ (S_H ω) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        nlinarith [sq_nonneg ((hW.stochasticExp G s ω - hW.stochasticExp H s ω) * G s ω -
          hW.stochasticExp H s ω * (G s ω - H s ω)),
          sq_nonneg (G s ω), sq_nonneg (G s ω - H s ω)]
    _ = ENNReal.ofReal (∫ s in Ioc 0 t, (2 * (S_diff ω) ^ 2 * (G s ω) ^ 2 +
          2 * (S_H ω) ^ 2 * (G s ω - H s ω) ^ 2) ∂nnvolume) :=
        (ofReal_integral_eq_lintegral_ofReal (((hsq1 t).const_mul _).add (hsub_int.const_mul _))
          (.of_forall fun _ ↦ add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (by positivity) (sq_nonneg _)))).symm
    _ ≤ ENNReal.ofReal (2 * B * (S_diff ω) ^ 2 +
          2 * (S_H ω) ^ 2 * ∫ s in Ioc 0 t, (G s ω - H s ω) ^ 2 ∂nnvolume) := by
        rw [integral_add ((hsq1 t).const_mul _) (hsub_int.const_mul _),
          integral_const_mul, integral_const_mul, ← itoQuadVar_apply]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left hq1 (show 0 ≤ 2 * (S_diff ω) ^ 2 by positivity)
        linarith

/-- `L²(P)` convergence of the horizon-stopped Itô integrals `∫_0^t Z_{Hm} Hm dW → ∫_0^t Z_H H dW`
via Doob's `L²` maximal inequality and dominated convergence. -/
private lemma tendsto_eLpNorm_itoIntegral_stochasticExp_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hHm_bi : ∀ k, BrownianIntegrable ℱ P (Hm k)) (hH_bi : BrownianIntegrable ℱ P H)
    (hHm_qv : ∀ k, ∀ᵐ ω ∂P, itoQuadVar (Hm k) t ω ≤ B)
    (hH_qv : ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ B)
    (hQd_ae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ s in Ioc 0 t, (Hm k s ω - H s ω) ^ 2 ∂nnvolume)
      atTop (𝓝 0))
    (hZ_L2_conv : Tendsto (fun k ↦ ∫ ω, (hW.stochasticExp (Hm k) t ω -
      hW.stochasticExp H t ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Tendsto (fun k ↦ eLpNorm
      (hW.itoIntegral (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then
        hW.stochasticExp (Hm k) s ω * Hm k s ω else 0) t -
       hW.itoIntegral (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ t then
        hW.stochasticExp H s ω * H s ω else 0) t) 2 P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Qdiff (k : ℕ) (ω : Ω) : ℝ := ∫ s in Ioc 0 t, (Hm k s ω - H s ω) ^ 2 ∂nnvolume
  have hH_4 := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    hH_bi.locallyBrownianIntegrable hH_qv
  have hHm_4 (k : ℕ) := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    (hHm_bi k).locallyBrownianIntegrable (hHm_qv k)
  let ZH_t : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp H s ω * H s ω else 0
  let ZHm_t (k : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp (Hm k) s ω * Hm k s ω else 0
  have hZH_bi := brownianIntegrable_ite_stochasticExp_mul_of_itoQuadVar_le hW hc
    hH_bi.locallyBrownianIntegrable hB hH_qv
  have hZHm_bi (k : ℕ) := brownianIntegrable_ite_stochasticExp_mul_of_itoQuadVar_le hW hc
    (hHm_bi k).locallyBrownianIntegrable hB (hHm_qv k)
  let S_Z : Ω → ℝ := fun ω ↦ sSup ((fun u ↦ |hW.stochasticExp H (min u t) ω|) '' Icc 0 t)
  have hSZ_L2 : MemLp S_Z 2 P :=
    hH_4.2.2.2.memLp_sSup_abs_Icc
      ((hW.ae_continuous_stochasticExp hc hH_bi.locallyBrownianIntegrable).mono fun ω hω ↦
        hω.comp (continuous_id.min continuous_const)) t (by simpa only [min_self] using hH_4.2.2.1)
  have hQd_bound (k : ℕ) : AEStronglyMeasurable (Qdiff k) P ∧
      ∀ᵐ ω ∂P, 0 ≤ Qdiff k ω ∧ Qdiff k ω ≤ 4 * B := by
    refine ⟨(((hHm_bi k).memLp_timeMeasure t).sub (hH_bi.memLp_timeMeasure t)).integrable_sq
      |>.integral_prod_right.aestronglyMeasurable.congr (.of_forall fun ω ↦ by
        dsimp only [Qdiff]; rw [timeMeasure_def, nnvolume_def]; rfl), ?_⟩
    filter_upwards [(hHm_bi k).locallyBrownianIntegrable.ae_integrableOn_sq,
      hH_bi.locallyBrownianIntegrable.ae_integrableOn_sq, hHm_qv k, hH_qv]
      with ω hsq1 hsq2 hq1 hq2
    refine ⟨integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
    have hdom_s : IntegrableOn (fun s ↦ 2 * (Hm k s ω) ^ 2 + 2 * (H s ω) ^ 2) (Ioc 0 t) nnvolume :=
      ((hsq1 t).const_mul 2).add ((hsq2 t).const_mul 2)
    have hsub_int : IntegrableOn (fun s ↦ (Hm k s ω - H s ω) ^ 2) (Ioc 0 t) nnvolume :=
      hdom_s.mono' (((((hHm_bi k).isStronglyPredictable.sub hH_bi.isStronglyPredictable).pow 2).mono
        ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (Hm k s ω + H s ω)])
    calc Qdiff k ω
        ≤ ∫ s in Ioc 0 t, (2 * (Hm k s ω) ^ 2 + 2 * (H s ω) ^ 2) ∂nnvolume :=
          setIntegral_mono_on hsub_int hdom_s measurableSet_Ioc
            fun s _ ↦ by nlinarith [sq_nonneg (Hm k s ω + H s ω)]
      _ = 2 * itoQuadVar (Hm k) t ω + 2 * itoQuadVar H t ω := by
          rw [integral_add ((hsq1 t).const_mul 2) ((hsq2 t).const_mul 2), integral_const_mul,
            integral_const_mul, itoQuadVar_apply, itoQuadVar_apply]
      _ ≤ 4 * B := by linarith
  let S_k (k : ℕ) (ω : Ω) : ℝ :=
    sSup ((fun u ↦
      |hW.stochasticExp (Hm k) (min u t) ω - hW.stochasticExp H (min u t) ω|) '' Icc 0 t)
  have hSk_L2 (k : ℕ) : MemLp (S_k k) 2 P ∧
      ∫ ω, (S_k k ω) ^ 2 ∂P ≤ 4 * ∫ ω, (hW.stochasticExp (Hm k) t ω -
        hW.stochasticExp H t ω) ^ 2 ∂P := by
    have hM := (hHm_4 k).2.2.2.sub hH_4.2.2.2
    have hMc : ∀ᵐ ω ∂P, Continuous (fun u ↦ ((fun u ↦ hW.stochasticExp (Hm k) (min u t)) -
        fun u ↦ hW.stochasticExp H (min u t)) u ω) := by
      filter_upwards [hW.ae_continuous_stochasticExp hc (hHm_bi k).locallyBrownianIntegrable,
        hW.ae_continuous_stochasticExp hc hH_bi.locallyBrownianIntegrable] with ω h1 h2
      exact (h1.comp (continuous_id.min continuous_const)).sub
        (h2.comp (continuous_id.min continuous_const))
    have hMt : MemLp (((fun u ↦ hW.stochasticExp (Hm k) (min u t)) -
        fun u ↦ hW.stochasticExp H (min u t)) t) 2 P := by
      simpa only [Pi.sub_apply, min_self] using (hHm_4 k).2.2.1.sub hH_4.2.2.1
    refine ⟨hM.memLp_sSup_abs_Icc hMc t hMt, ?_⟩
    simpa only [Pi.sub_apply, min_self] using hM.integral_sq_sSup_abs_Icc_le hMc t hMt
  have hterm1 : Tendsto (fun k ↦ 2 * B * ∫ ω, (S_k k ω) ^ 2 ∂P) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (hSk_L2 k).2 (by positivity))
      (by simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_const_nhds.mul hZ_L2_conv))
  have hQd_int (k : ℕ) : Integrable (fun ω ↦ 2 * (S_Z ω) ^ 2 * Qdiff k ω) P :=
    (hSZ_L2.integrable_sq.const_mul (8 * B)).mono'
      (((hSZ_L2.aestronglyMeasurable.pow 2).const_mul 2).mul (hQd_bound k).1)
      ((hQd_bound k).2.mono fun ω ⟨h0, h4⟩ ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h0)]
        nlinarith [sq_nonneg (S_Z ω)])
  have hterm2 : Tendsto (fun k ↦ ∫ ω, 2 * (S_Z ω) ^ 2 * Qdiff k ω ∂P) atTop (𝓝 0) := by
    rw [← integral_zero (μ := P) Ω ℝ]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ 8 * B * (S_Z ω) ^ 2)
      (fun k ↦ ((hSZ_L2.aestronglyMeasurable.pow 2).const_mul 2).mul (hQd_bound k).1)
      (hSZ_L2.integrable_sq.const_mul (8 * B))
      (fun k ↦ (hQd_bound k).2.mono fun ω ⟨h0, h4⟩ ↦ by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h0)]
        nlinarith [sq_nonneg (S_Z ω)])
      (hQd_ae.mono fun ω hω ↦ by
        simpa only [Pi.zero_apply, mul_zero] using tendsto_const_nhds.mul hω)
  have hupper : Tendsto (fun k ↦ (ENNReal.ofReal
      (2 * B * ∫ ω, (S_k k ω) ^ 2 ∂P + ∫ ω, 2 * (S_Z ω) ^ 2 * Qdiff k ω ∂P)) ^
        (1 / (2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, add_zero,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      using (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
        ((ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).comp
          (by simpa only [add_zero] using hterm1.add hterm2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper (fun _ ↦ bot_le)
    fun k ↦ ?_
  change eLpNorm ((hW.itoIntegral (ZHm_t k) - hW.itoIntegral ZH_t) t) 2 P ≤ _
  rw [← eLpNorm_congr_ae ((hW.itoIntegral_sub_indist hc (hZHm_bi k) hZH_bi).ae_eq_eval t),
    hW.eLpNorm_itoIntegral_eq hc ((hZHm_bi k).sub hZH_bi) t]
  have hd := ((hZHm_bi k).memLp_timeMeasure t).sub (hZH_bi.memLp_timeMeasure t)
  change eLpNorm (Function.uncurry (ZHm_t k) - Function.uncurry ZH_t) 2 ((timeMeasure t).prod P) ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
    hd.aestronglyMeasurable, ENNReal.toReal_ofNat]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  rw [lintegral_prod_symm _ (hd.aestronglyMeasurable.eNorm.pow_const 2)]
  calc (∫⁻ ω, ∫⁻ s, ‖(Function.uncurry (ZHm_t k - ZH_t)) (s, ω)‖ₑ ^ (2 : ℝ) ∂(timeMeasure t) ∂P)
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * B * (S_k k ω) ^ 2 + 2 * (S_Z ω) ^ 2 * Qdiff k ω) ∂P :=
        lintegral_mono_ae (lintegral_sq_stochasticExp_mul_sub_le hW hc (hHm_bi k) hH_bi (hHm_qv k))
    _ = ENNReal.ofReal (∫ ω, (2 * B * (S_k k ω) ^ 2 + 2 * (S_Z ω) ^ 2 * Qdiff k ω) ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal
          (((hSk_L2 k).1.integrable_sq.const_mul (2 * B)).add (hQd_int k))
          (.of_forall fun ω ↦ add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)))).symm
    _ = ENNReal.ofReal (2 * B * ∫ ω, (S_k k ω) ^ 2 ∂P +
          ∫ ω, 2 * (S_Z ω) ^ 2 * Qdiff k ω ∂P) := by
        rw [integral_add ((hSk_L2 k).1.integrable_sq.const_mul (2 * B)) (hQd_int k),
          integral_const_mul]

/-- **Unified `L²` / Doob-maximal transfer lemma**: passes the linear SDE at horizon `t` from a
sequence `Hm → H` in `L²((timeMeasure t).prod P)` under a uniform `itoQuadVar · t ≤ B` bound. -/
private lemma stochasticExp_sde_transfer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {Hm : ℕ → ℝ≥0 → Ω → ℝ} {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (hHm_bi : ∀ m, BrownianIntegrable ℱ P (Hm m)) (hH_bi : BrownianIntegrable ℱ P H)
    (hHm_qv : ∀ m, ∀ᵐ ω ∂P, itoQuadVar (Hm m) t ω ≤ B)
    (hH_qv : ∀ᵐ ω ∂P, itoQuadVar H t ω ≤ B)
    (hL2 : Tendsto (fun m ↦ eLpNorm
      (Function.uncurry (Hm m) - Function.uncurry H) 2 ((timeMeasure t).prod P)) atTop (𝓝 0))
    (hsde_m : ∀ m, hW.stochasticExp (Hm m) t =ᵐ[P] fun ω ↦ 1 +
      hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp (Hm m) s ω' * Hm m s ω') t ω) :
    hW.stochasticExp H t =ᵐ[P] fun ω ↦ 1 +
      hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp H s ω' * H s ω') t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨ψ, hQd_ae, hZ_L2_conv⟩ :=
    exists_subseq_tendsto_integral_sq_stochasticExp hW hc hHm_bi hH_bi hHm_qv hH_qv hL2
  have hH_4 := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    hH_bi.locallyBrownianIntegrable hH_qv
  have hHm_4 (k : ℕ) := stochasticExp_L4_and_martingale_of_itoQuadVar_le hW hc
    (hHm_bi (ψ k)).locallyBrownianIntegrable (hHm_qv (ψ k))
  let ZH_t : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp H s ω * H s ω else 0
  let ZHm_t (k : ℕ) : ℝ≥0 → Ω → ℝ :=
    fun s ω ↦ if (s : WithTop ℝ≥0) ≤ t then hW.stochasticExp (Hm (ψ k)) s ω * Hm (ψ k) s ω else 0
  have hZH_bi := brownianIntegrable_ite_stochasticExp_mul_of_itoQuadVar_le hW hc
    hH_bi.locallyBrownianIntegrable hB hH_qv
  have hZHm_bi (k : ℕ) := brownianIntegrable_ite_stochasticExp_mul_of_itoQuadVar_le hW hc
    (hHm_bi (ψ k)).locallyBrownianIntegrable hB (hHm_qv (ψ k))
  have hIto_L2 := tendsto_eLpNorm_itoIntegral_stochasticExp_sub hW hc hB
    (fun k ↦ hHm_bi (ψ k)) hH_bi (fun k ↦ hHm_qv (ψ k)) hH_qv hQd_ae hZ_L2_conv
  have hZ_eLp : Tendsto (fun k ↦ eLpNorm
      ((fun ω ↦ hW.stochasticExp (Hm (ψ k)) t ω - 1) - (fun ω ↦ hW.stochasticExp H t ω - 1)) 2 P)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ (ENNReal.ofReal (∫ ω, (hW.stochasticExp (Hm (ψ k)) t ω -
        hW.stochasticExp H t ω) ^ 2 ∂P)) ^ (1 / (2 : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
        (ENNReal.continuous_rpow_const (y := 1 / (2 : ℝ))).tendsto 0 |>.comp
          ((ENNReal.ofReal_zero ▸ ENNReal.continuous_ofReal.tendsto 0).comp hZ_L2_conv)
    refine hupper.congr fun k ↦ ?_
    have hd : MemLp ((fun ω ↦ hW.stochasticExp (Hm (ψ k)) t ω - 1) -
        (fun ω ↦ hW.stochasticExp H t ω - 1)) 2 P :=
      ((hHm_4 k).2.2.1.sub (memLp_const 1)).sub (hH_4.2.2.1.sub (memLp_const 1))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2) ENNReal.ofNat_ne_top
      hd.aestronglyMeasurable, ENNReal.toReal_ofNat]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal
      (hd.integrable_sq.congr (.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring))
      (.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun ω ↦ ?_
    rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
    simp only [Pi.sub_apply]; congr 1; ring
  have hZm_eq_ito (k : ℕ) : (fun ω ↦ hW.stochasticExp (Hm (ψ k)) t ω - 1) =ᵐ[P]
      hW.itoIntegral (ZHm_t k) t := by
    have hstop := (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc
      (hW.locallyBrownianIntegrable_stochasticExp_mul hc (hHm_bi (ψ k)).locallyBrownianIntegrable)
      (isStoppingTime_const ℱ t) (hZHm_bi k)).ae_eq_eval t
    filter_upwards [hsde_m (ψ k), hstop] with ω hs hst
    rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (t : WithTop ℝ≥0)) le_rfl] at hst
    rw [hs, ← hst]; ring
  have hZ_eq_ito := ae_eq_of_tendsto_eLpNorm_two
    (fun k ↦ hW.memLp_itoIntegral hc (hZHm_bi k) t)
    (hH_4.2.2.1.sub (memLp_const 1)) (hW.memLp_itoIntegral hc hZH_bi t)
    (hZ_eLp.congr fun k ↦ eLpNorm_congr_ae ((hZm_eq_ito k).sub (EventuallyEq.refl (l := ae P) _)))
    hIto_L2
  have hstop_H := (hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc
    (hW.locallyBrownianIntegrable_stochasticExp_mul hc hH_bi.locallyBrownianIntegrable)
    (isStoppingTime_const ℱ t) hZH_bi).ae_eq_eval t
  filter_upwards [hZ_eq_ito, hstop_H] with ω h1 h2
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (t : WithTop ℝ≥0)) le_rfl] at h2
  simp only [Pi.sub_apply] at h1; rw [h2, ← h1]; ring

end PrivateHelpers

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}

/-- **Linear SDE for Brownian Doléans–Dade stochastic exponentials**: for every
`H ∈ LocallyBrownianIntegrable ℱ P`, `Z = hW.stochasticExp H` satisfies
`Z_t = 1 + ∫_0^t Z_s H_s dW_s` up to `P`-indistinguishability. -/
theorem stochasticExp_eq_one_add_localItoIntegral_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (hH : LocallyBrownianIntegrable ℱ P H) :
    hW.stochasticExp H ≡ᵐ[P] fun t ω ↦ 1 +
      hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp H s ω' * H s ω') t ω := by
  classical
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hsde_bdd {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G) {K : ℝ} (hK0 : 0 ≤ K)
      (hGb : ∀ s ω, |G s ω| ≤ K) (t : ℝ≥0) :
      hW.stochasticExp G t =ᵐ[P] fun ω ↦ 1 +
        hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp G s ω' * G s ω') t ω := by
    have hG_bi : BrownianIntegrable ℱ P G := ⟨hG_pred, fun _ ↦
      MemLp.of_bound (hG_pred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
        (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hGb p.1 p.2)⟩
    obtain ⟨n, τ, a, hτ0, hτ_mono, ha_sm, ha_bdd, herr⟩ :=
      exists_seq_simpleHolding_bdd_tendsto_eLpNorm (P := P) hG_pred hK0 hGb
    have hHm_bi (m : ℕ) : BrownianIntegrable ℱ P (simpleHolding (τ m) (n m) (a m)) :=
      brownianIntegrable_simpleHolding (P := P) (ha_sm m)
        (fun j hj ↦ MemLp.of_bound ((ha_sm m j hj).mono (ℱ.le _)).aestronglyMeasurable K
          (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using ha_bdd m j hj ω))
    have hHm_bdd (m : ℕ) (s : ℝ≥0) (ω : Ω) : |simpleHolding (τ m) (n m) (a m) s ω| ≤ K := by
      by_cases hex : ∃ j ∈ range (n m), s ∈ Ioc (τ m j) (τ m (j + 1))
      · obtain ⟨j, hj, hsj⟩ := hex
        rw [simpleHolding_of_mem_Ioc (hτ_mono m) (mem_range.mp hj) hsj ω]
        exact ha_bdd m j (mem_range.mp hj) ω
      · rw [show simpleHolding (τ m) (n m) (a m) s ω = 0 by
          rw [simpleHolding_def]; exact Finset.sum_eq_zero fun j hj ↦
            indicator_of_notMem (fun hsj ↦ hex ⟨j, hj, hsj⟩) _, abs_zero]; exact hK0
    exact stochasticExp_sde_transfer hW hc (mul_nonneg (sq_nonneg K) t.coe_nonneg) hHm_bi hG_bi
      (fun m ↦ itoQuadVar_le_sq_mul_of_bdd (hHm_bi m).locallyBrownianIntegrable hK0 (hHm_bdd m) t)
      (itoQuadVar_le_sq_mul_of_bdd hG_bi.locallyBrownianIntegrable hK0 hGb t) (herr t)
      (fun m ↦ stochasticExp_sde_simpleHolding hW hc hK0 (hτ0 m) (hτ_mono m) (ha_sm m) (ha_bdd m) t)
  have hsde_qv {G : ℝ≥0 → Ω → ℝ} (hG : LocallyBrownianIntegrable ℱ P G) {M : ℝ} (hM0 : 0 ≤ M)
      (hQM : ∀ u : ℝ≥0, ∀ᵐ ω ∂P, itoQuadVar G u ω ≤ M) (t : ℝ≥0) :
      hW.stochasticExp G t =ᵐ[P] fun ω ↦ 1 +
        hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp G s ω' * G s ω') t ω := by
    let Gc : ℕ → ℝ≥0 → Ω → ℝ := fun k s ω ↦ max (-(k : ℝ)) (min (k : ℝ) (G s ω))
    obtain ⟨hG_bi, hGc_pred, hGc_bi, hGc_abs, hGc_conv⟩ :=
      brownianIntegrable_and_clamp_tendsto_of_itoQuadVar_le hG hQM
    refine stochasticExp_sde_transfer hW hc hM0 hGc_bi hG_bi (fun k ↦ ?_) (hQM t) (hGc_conv t)
      (fun k ↦ hsde_bdd (hGc_pred k) (Nat.cast_nonneg k) (fun s ω ↦ (hGc_abs k s ω).1) t)
    filter_upwards [hG.ae_integrableOn_sq, hQM t] with ω hsq hqM
    refine le_trans ?_ hqM; rw [itoQuadVar_apply, itoQuadVar_apply]
    refine setIntegral_mono_on ((hsq t).mono'
      ((((hGc_pred k).pow 2).mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact sq_le_sq.mpr (hGc_abs k s ω).2))
      (hsq t) measurableSet_Ioc fun s _ ↦ sq_le_sq.mpr (hGc_abs k s ω).2
  have hZH_loc := hW.locallyBrownianIntegrable_stochasticExp_mul hc hH
  have hRHS_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ 1 +
      hW.localItoIntegral (fun s ω' ↦ hW.stochasticExp H s ω' * H s ω') t ω) :=
    (hW.ae_continuous_localItoIntegral hc hZH_loc).mono fun _ hω ↦ continuous_const.add hω
  rw [indist_iff_forall_ae_eq (hW.ae_continuous_stochasticExp hc hH) hRHS_cont]
  intro t
  obtain ⟨τ, hτ_loc, _, _, hτ_qv⟩ := exists_isLocalizingSequence_itoQuadVar_le hH
  let Hn (n : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ := if (s : WithTop ℝ≥0) ≤ τ n ω then H s ω else 0
  have hHn_loc (n : ℕ) : LocallyBrownianIntegrable ℱ P (Hn n) :=
    hH.ite_le (hτ_loc.isStoppingTime n)
  have hprod_eq (n : ℕ) :
      hW.localItoIntegral (fun s ω ↦ hW.stochasticExp (Hn n) s ω * Hn n s ω) ≡ᵐ[P]
        stoppedProcess (hW.localItoIntegral (fun s ω ↦ hW.stochasticExp H s ω * H s ω)) (τ n) := by
    refine (hW.localItoIntegral_congr_indist hc
      (hW.locallyBrownianIntegrable_stochasticExp_mul hc (hHn_loc n))
      (hZH_loc.ite_le (hτ_loc.isStoppingTime n)).isStronglyPredictable fun T ↦ ?_).trans
      (hW.localItoIntegral_ite_le_indist hc hZH_loc (hτ_loc.isStoppingTime n))
    filter_upwards [hW.stoppedProcess_stochasticExp_indist hc hH (hτ_loc.isStoppingTime n)]
      with ω hω
    refine .of_forall fun s ↦ ?_
    dsimp only [Hn]; by_cases hs : (s : WithTop ℝ≥0) ≤ τ n ω
    · rw [ite_eq_left hs, ite_eq_left hs, ← hω s, stoppedProcess_eq_of_le hs]
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  filter_upwards [hτ_loc.tendsto_top,
    ae_all_iff.mpr fun n ↦ (hW.stoppedProcess_stochasticExp_indist hc hH
      (hτ_loc.isStoppingTime n)).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ (hprod_eq n).ae_eq_eval t,
    ae_all_iff.mpr fun n ↦ hsde_qv (hHn_loc n) (by positivity)
      (fun u ↦ (hτ_qv n).mono fun ω hω ↦ hω u) t] with ω htop hZstop hIstop hsde_n
  obtain ⟨n, hn⟩ := (htop.eventually (Ioi_mem_nhds (WithTop.coe_lt_top t))).exists
  have h1 := hZstop n; rw [stoppedProcess_eq_of_le hn.le] at h1
  have h2 := hIstop n; rw [stoppedProcess_eq_of_le hn.le] at h2
  rw [h1, hsde_n n, h2]

end TauCeti.Probability.IsFilteredPreBrownianReal

end
