module

public import PaperLib.Probability.PointProcess.CountingIntensity.Uniqueness
public import PaperLib.Probability.PointProcess.HawkesCluster.ClusterLaplace
public import Mathlib.Probability.Process.Predictable
public import TauCeti.Probability.Process.Filtration.Comp

import PaperLib.Probability.PointProcess.HawkesCluster.DyadicBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Orderly Linear Hawkes Laplace-Transform Bridge and Gaussian Approximation Transfer

Derives random-variable Laplace-transform determinacy on `[0, ∞)` from
`TauCeti.Measure.ext_of_mgf_eqOn_Iio`, establishes the dyadic martingale-transform backward
Volterra bridge equating the Laplace transform and law of `∫_{(0, T]} λ_s ds` for any orderly
linear Hawkes process with `hawkesOakesIntegratedIntensity μ φ T` under `hawkesOakesLaw μ φ`,
transfers both `1`-Wasserstein Gaussian approximation bounds verbatim, and provides an active
witness.

## Main declarations

- `ProbabilityTheory.map_eq_of_forall_integral_exp_neg_mul_eq`,
  `ProbabilityTheory.exists_integral_exp_neg_mul_ne_of_ne`,
  `ProbabilityTheory.ae_ae_hawkesIntensity_of_forall_gt`,
  `ProbabilityTheory.ae_ae_hawkesIntensity_of_isStronglyPredictable`
- `ProbabilityTheory.integral_exp_neg_mul_integratedIntensity_eq_of_ae`,
  `ProbabilityTheory.integral_exp_neg_mul_integratedIntensity_eq`,
  `ProbabilityTheory.map_integratedIntensity_eq_hawkesOakes_of_ae`,
  `ProbabilityTheory.map_integratedIntensity_eq_hawkesOakes`,
  `ProbabilityTheory.integral_integratedIntensity_eq_hawkesOakes_of_ae`,
  `ProbabilityTheory.integral_integratedIntensity_eq_hawkesOakes`,
  `ProbabilityTheory.map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes_of_ae`,
  `ProbabilityTheory.map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes`
- `ProbabilityTheory.wassersteinEDist_linearHawkes_le_of_ae`,
  `ProbabilityTheory.wassersteinEDist_linearHawkes_le`,
  `ProbabilityTheory.exists_wassersteinEDist_linearHawkes_const_le_of_resolvent`,
  `ProbabilityTheory.exists_wassersteinEDist_linearHawkes_const_le`,
  `ProbabilityTheory.exists_orderly_linearHawkes_laplace_witness`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Laplace-Transform Determinacy for Nonnegative Random Variables -/

namespace ProbabilityTheory

/-- **Laplace-transform determinacy for nonnegative random variables:** if `X, Y` are a.s.
nonnegative on finite measure spaces and `∫ exp (-θ * X) = ∫ exp (-θ * Y)` for all `θ ≥ 0`, then
`P₁.map X = P₂.map Y`. -/
theorem map_eq_of_forall_integral_exp_neg_mul_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsFiniteMeasure P₁]
    [IsFiniteMeasure P₂] {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ} (hX_m : AEMeasurable X P₁)
    (hY_m : AEMeasurable Y P₂) (hX_nn : ∀ᵐ ω ∂P₁, 0 ≤ X ω) (hY_nn : ∀ᵐ ω ∂P₂, 0 ≤ Y ω)
    (hlap : ∀ θ : ℝ, 0 ≤ θ → ∫ ω, Real.exp (-θ * X ω) ∂P₁ = ∫ ω, Real.exp (-θ * Y ω) ∂P₂) :
    P₁.map X = P₂.map Y := by
  have : IsFiniteMeasure (P₁.map X) := Measure.isFiniteMeasure_map P₁ X
  have : IsFiniteMeasure (P₂.map Y) := Measure.isFiniteMeasure_map P₂ Y
  refine TauCeti.Measure.ext_of_mgf_eqOn_Iio
    ((ae_map_iff hX_m measurableSet_Ici).mpr hX_nn)
    ((ae_map_iff hY_m measurableSet_Ici).mpr hY_nn) fun t ht ↦ ?_
  rw [mgf_id_map hX_m, mgf_id_map hY_m, mgf, mgf]
  simpa only [neg_neg] using hlap (-t) (neg_nonneg.mpr (le_of_lt ht))

/-- Separating witness for Laplace-transform determinacy on `[0, ∞)`: distinct Dirac measures on
`[0, ∞)` have distinct Laplace transforms. -/
theorem exists_integral_exp_neg_mul_ne_of_ne :
    ∃ (μ ν : Measure ℝ), IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ μ (Iio 0) = 0 ∧
      ν (Iio 0) = 0 ∧ μ ≠ ν ∧ ∃ θ ≥ 0, ∫ x, Real.exp (-θ * x) ∂μ ≠ ∫ x, Real.exp (-θ * x) ∂ν := by
  refine ⟨Measure.dirac 0, Measure.dirac 1, inferInstance, inferInstance, by simp, by simp,
    fun h ↦ by have h0 := congrArg (· {0}) h; simp at h0, 1, zero_le_one, ?_⟩
  simp [ne_comm.mp (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne]

/-! ### 2. Measurability and Fubini Bridge for Hawkes Self-Excitation Equations -/

private lemma measurable_countingJumpTime_of_adapted {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    (hadap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s))) (k : ℕ) :
    Measurable[m] (fun ω ↦ countingJumpTime (M ω) k) := by
  refine measurable_of_Iio fun b ↦ ?_
  cases b with
  | top =>
    have heq : {ω | countingJumpTime (M ω) k < ∞} = ⋃ N : ℕ,
        {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal (N + 1 : ℝ)) <
          ENNReal.ofReal (N + 1 : ℝ)} := by
      ext ω; simp only [mem_iUnion, mem_ofPred_eq, min_lt_iff, lt_irrefl, or_false]
      exact ⟨fun hlt ↦ let ⟨N, _⟩ := exists_nat_gt (countingJumpTime (M ω) k).toReal
        ⟨N, (ENNReal.ofReal_toReal hlt.ne) ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
          (by linarith)⟩, fun ⟨_, hN⟩ ↦ hN.trans_le le_top⟩
    change MeasurableSet {ω | countingJumpTime (M ω) k < ∞}; rw [heq]
    exact MeasurableSet.iUnion fun N ↦ ℱ.le (N + 1 : ℝ) _
      ((measurable_min_countingJumpTime_of_adapted hadap k (by positivity)) measurableSet_Iio)
  | coe r =>
    have heq : {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)} =
        {ω | min (countingJumpTime (M ω) k) (ENNReal.ofReal ((r : ℝ) + 1)) < (r : ℝ≥0∞)} := by
      ext ω; simp only [mem_ofPred_eq, min_lt_iff]
      simp [not_lt.mpr (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal
        (show (r : ℝ) ≤ (r : ℝ) + 1 by linarith))]
    change MeasurableSet {ω | countingJumpTime (M ω) k < (r : ℝ≥0∞)}; rw [heq]
    exact ℱ.le ((r : ℝ) + 1) _ ((measurable_min_countingJumpTime_of_adapted hadap k
      (by positivity)) measurableSet_Iio)

/-- **Pointwise-in-time to product-`a.e.` bridge** for linear Hawkes intensity equations: if `lam`
is jointly `AEStronglyMeasurable` on `(Ioc 0 T) × Ω` and `lam t = μ t + ∫_{(0, t)} φ(t - s) ∂M`
`P`-a.s. for each `t > 0`, then for `P`-a.e. `ω` the equation holds for a.e. `s ∈ (0, T]`. -/
theorem ae_ae_hawkesIntensity_of_forall_gt {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ} {lam : ℝ → Ω → ℝ}
    {μ φ : ℝ → ℝ} {T : ℝ} (hord : IsOrderlyCountingMeasure M P)
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (hμ_m : Measurable μ) (hφ_m : Measurable φ)
    (hlam_aem : AEStronglyMeasurable (Function.uncurry lam) ((volume.restrict (Ioc 0 T)).prod P))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω) := by
  rcases le_or_gt T 0 with hT | hT
  · rw [Set.Ioc_eq_empty (not_lt.mpr hT), Measure.restrict_empty]
    exact Eventually.of_forall fun _ ↦ by simp
  let N_T : Ω → ℕ := fun ω ↦ ⌊(M ω).real (Ioc 0 T)⌋₊
  have hNT_m : Measurable N_T :=
    Measurable.nat_floor ((hM_adap T hT.le).mono (ℱ.le T) le_rfl).ennreal_toReal
  let J : ℕ → Ω → ℝ := fun k ω ↦ (countingJumpTime (M ω) k).toReal
  have hJ_m (k : ℕ) : Measurable (J k) :=
    (measurable_countingJumpTime_of_adapted hM_adap k).ennreal_toReal
  let G : ℕ → ℝ × Ω → ℝ := fun n p ↦ ∑ k ∈ Finset.range n,
    if J k p.2 < p.1 then φ (p.1 - J k p.2) else 0
  have hG_m (n : ℕ) : Measurable (G n) := Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (measurableSet_lt ((hJ_m k).comp measurable_snd) measurable_fst)
      (hφ_m.comp (measurable_fst.sub ((hJ_m k).comp measurable_snd))) measurable_const
  let rhsProxy : ℝ × Ω → ℝ := fun p ↦ μ p.1 + G (N_T p.2) p
  have hrhs_m : Measurable rhsProxy := (hμ_m.comp measurable_fst).add
    ((measurable_from_prod_countable_right (f := Function.uncurry G) hG_m).comp
      ((hNT_m.comp measurable_snd).prodMk measurable_id))
  have hae_L : hlam_aem.mk (Function.uncurry lam) =ᵐ[(volume.restrict (Ioc 0 T)).prod P]
      Function.uncurry lam := hlam_aem.ae_eq_mk.symm
  have hae_slice : ∀ᵐ t ∂(volume.restrict (Ioc 0 T)), ∀ᵐ ω ∂P,
      hlam_aem.mk (Function.uncurry lam) (t, ω) = rhsProxy (t, ω) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, Measure.ae_ae_of_ae_prod hae_L] with t ht h1
    filter_upwards [h1, hord.ae_isIntegerValued, hord.ae_Ioc_lt_top, hlam t ht.1]
      with ω hLω hint hfin hlamω
    rw [hLω, Function.uncurry_apply_pair, hlamω, integral_Ioo_eq_sum_range_bridge hint hfin φ ht]
  have hae_prod : ∀ᵐ p ∂((volume.restrict (Ioc 0 T)).prod P), Function.uncurry lam p = rhsProxy p :=
    (hae_L.and ((Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun hlam_aem.stronglyMeasurable_mk.measurable hrhs_m)).mpr
        hae_slice)).mono fun _ h ↦ h.1.symm.trans h.2
  have hae_swap : ∀ᵐ p ∂(P.prod (volume.restrict (Ioc 0 T))), lam p.2 p.1 = rhsProxy (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := P)
      (ν := volume.restrict (Ioc 0 T))).quasiMeasurePreserving.ae hae_prod
  filter_upwards [Measure.ae_ae_of_ae_prod hae_swap, hord.ae_isIntegerValued, hord.ae_Ioc_lt_top]
    with ω hω hint hfin
  filter_upwards [hω, ae_restrict_mem measurableSet_Ioc] with s hs_eq hs
  dsimp only [rhsProxy, G, N_T, J] at hs_eq
  rw [hs_eq, integral_Ioo_eq_sum_range_bridge hint hfin φ hs]

/-- Predictable specialization of `ae_ae_hawkesIntensity_of_forall_gt` for `IsStronglyPredictable`
intensities satisfying `∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫_{(0, t)} φ(t - s) ∂M(ω)`. -/
theorem ae_ae_hawkesIntensity_of_isStronglyPredictable {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    {lam : ℝ → Ω → ℝ} {μ φ : ℝ → ℝ} {T : ℝ} (hord : IsOrderlyCountingMeasure M P)
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (hμ_m : Measurable μ) (hφ_m : Measurable φ)
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω) := by
  have hlam_nn_m : Measurable (fun p : ℝ≥0 × Ω ↦ lam (p.1 : ℝ) p.2) :=
    (hlam_pred.mono (Filtration.predictable_le_prod _)).measurable
  let clamp : ℝ × Ω → ℝ≥0 × Ω := fun q ↦ (Real.toNNReal q.1, q.2)
  have hclamp_m : Measurable clamp :=
    (measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd
  have hae_eq : Function.uncurry lam =ᵐ[(volume.restrict (Ioc 0 T)).prod P]
      fun q ↦ lam (clamp q).1 q.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)).mono
      fun q hq ↦ by simp only [clamp, Function.uncurry, Real.coe_toNNReal _ hq.1.le]
  exact ae_ae_hawkesIntensity_of_forall_gt hord hM_adap hμ_m hφ_m
    ((hlam_nn_m.comp hclamp_m).aestronglyMeasurable.congr hae_eq.symm) hlam

/-! ### 3. Expected-Value Martingale Argument and Laplace-Transform Equality -/

private lemma integral_exp_neg_mul_integratedIntensity_eq_pos {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ}
    {H lam : ℝ → Ω → ℝ} {μ φ : ℝ → ℝ} {T θ : ℝ} (hord : IsOrderlyCountingMeasure M P)
    (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
    (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t)) (hint : IsStochasticIntensity ℱ P H lam)
    (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
    (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1) (hT : 0 < T) (hθ : 0 ≤ θ)
    (hμi : IntegrableOn μ (Ioc 0 T)) (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
      Real.exp (-∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) := by
  let fθ : ℝ → ℝ := fun t ↦ -Real.log (clusterExcitationLaplace φ θ (T - t))
  let w : ℝ → ℝ := fun s ↦ θ + 1 - Real.exp (-fθ s)
  let Y (t : ℝ) (ω : Ω) : ℝ := θ * (∫ s in Ioc 0 t, lam s ω) +
    ∫ s in Ioc t T, projHawkesIntensity (M ω) μ φ t s * w s
  let term (n k : ℕ) (ω : Ω) : ℝ :=
    Real.exp (-Y (dyadicGrid T n k) ω) * (1 - Real.exp (-fθ (dyadicGrid T n k))) *
      (((M ω).real (Ioc 0 (dyadicGrid T n (k + 1))) - (M ω).real (Ioc 0 (dyadicGrid T n k))) -
        ∫ s in Ioc (dyadicGrid T n k) (dyadicGrid T n (k + 1)), lam s ω)
  let R (n : ℕ) (ω : Ω) : ℝ := - ∑ k ∈ Finset.range (2 ^ n), term n k ω
  have hfθ_cont := continuous_neg_log_clusterExcitationLaplace_sub hφ hφ₀ hφi hm hθ T
  have hfθ_nn (t : ℝ) : 0 ≤ fθ t := neg_nonneg.mpr (Real.log_nonpos
    (clusterExcitationLaplace_pos hφ hφ₀ hθ _).le (clusterExcitationLaplace_le_one hφ hφ₀ hθ _))
  have hw_m : Measurable w := measurable_const.sub hfθ_cont.measurable.neg.exp
  have hw_nn (s : ℝ) : 0 ≤ w s := by
    dsimp only [w]; linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn s))]
  have hY_nn (t : ℝ) (ht0 : 0 ≤ t) (ω : Ω) : 0 ≤ Y t ω :=
    add_nonneg
      (mul_nonneg hθ (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hint.nonneg hs.1.le ω))
      (setIntegral_nonneg measurableSet_Ioc fun s hs ↦
        mul_nonneg (projHawkesIntensity_nonneg (M ω) hμ₀ hφ₀ ht0 hs.1.le) (hw_nn s))
  have hY_meas (t : ℝ) (ht0 : 0 ≤ t) : Measurable[ℱ t] (Y t) :=
    (measurable_const.mul (hint.adapted_integratedIntensity t)).add
      (projHawkesIntensity_measurable_setIntegral hM_adap hμ hφ hw_m ht0)
  have hterm_props (n k : ℕ) (hk : k ∈ Finset.range (2 ^ n)) :
      Integrable (term n k) P ∧ ∫ ω, term n k ω ∂P = 0 := by
    have hk1 : k + 1 ≤ 2 ^ n := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    set a := dyadicGrid T n k; set b := dyadicGrid T n (k + 1)
    have ha_mem := dyadicGrid_mem_Icc hT.le n ((Nat.le_succ k).trans hk1)
    have hab := dyadicGrid_mono hT.le n k
    let W : Ω → ℝ := fun ω ↦ Real.exp (-Y a ω) * (1 - Real.exp (-fθ a))
    let D : Ω → ℝ := fun ω ↦ (H b ω - H a ω) - ∫ s in Ioc a b, lam s ω
    have hW_sm : StronglyMeasurable[ℱ a] W :=
      (((hY_meas a ha_mem.1).neg.exp).mul_const _).stronglyMeasurable
    have hW_bd (ω : Ω) : |W ω| ≤ 1 := by
      have h1 : |Real.exp (-Y a ω)| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hY_nn a ha_mem.1 ω)))
      have h2 : |1 - Real.exp (-fθ a)| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hfθ_nn a))))]
        linarith [(Real.exp_pos (-fθ a)).le]
      rw [abs_mul]; exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hD_int : Integrable D P :=
      (hint.integrable_sub a b).sub (hint.integrable_setIntegral_Ioc ha_mem.1 hab)
    have hD_cond : P[D | ℱ a] =ᵐ[P] 0 := by
      filter_upwards [hint.condExp_sub_ae_eq ha_mem.1 hab, condExp_sub (hint.integrable_sub a b)
        (hint.integrable_setIntegral_Ioc ha_mem.1 hab) (ℱ a)] with ω h1ω h2ω
      change P[(H b - H a) - (fun ω' ↦ ∫ s in Ioc a b, lam s ω') | ℱ a] ω = 0
      rw [h2ω]; exact sub_eq_zero.mpr h1ω
    have hae_term : term n k =ᵐ[P] fun ω ↦ W ω * D ω :=
      (hH b (ha_mem.1.trans hab)).and (hH a ha_mem.1) |>.mono fun ω ⟨hb, ha⟩ ↦ by
        change Real.exp (-Y a ω) * (1 - Real.exp (-fθ a)) *
            (((M ω).real (Ioc 0 b) - (M ω).real (Ioc 0 a)) - ∫ s in Ioc a b, lam s ω) =
          Real.exp (-Y a ω) * (1 - Real.exp (-fθ a)) * ((H b ω - H a ω) - ∫ s in Ioc a b, lam s ω)
        rw [hb, ha]
    exact ⟨(hD_int.bdd_mul (c := 1) (hW_sm.mono (ℱ.le a)).aestronglyMeasurable
      (ae_of_all P fun ω ↦ by simpa [Real.norm_eq_abs] using hW_bd ω)).congr hae_term.symm,
      (integral_congr_ae hae_term).trans
        (integral_mul_eq_zero_of_condExp_eq_zero (ℱ.le a) hW_sm hW_bd hD_int hD_cond)⟩
  have hbridge_ae : ∀ᵐ ω ∂P, (∀ n : ℕ, |R n ω| ≤ (M ω).real (Ioc 0 T) + ∫ s in Ioc 0 T, lam s ω) ∧
      Tendsto (fun n ↦ R n ω) atTop (𝓝 (Real.exp (-θ * integratedIntensity lam T ω) -
        Real.exp (-∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))))) := by
    filter_upwards [hord.ae_isIntegerValued, hord.ae_singleton_le_one, hord.ae_Ioc_lt_top, hlam_ae]
      with ω hint_ω hsimp_ω hfin_ω hlam_ω
    have hbd (n : ℕ) := pathwise_dyadic_bridge_bd hfin_ω hT (fun t ht ↦ hY_nn t ht ω) hfθ_nn
      (fun t ht ↦ hint.nonneg ht ω) (hint.integrableOn_Ioc hT.le ω) n
    have htend := pathwise_dyadic_bridge_tendsto (Y := fun t ↦ Y t ω) hint_ω hsimp_ω hfin_ω
      hμ hμ₀ hφ hφ₀ hφi hT hθ hμi (fun t ht ↦ hint.nonneg ht ω) (hint.integrableOn_Ioc hT.le ω)
      hlam_ω hfθ_cont hfθ_nn
      (fun _ htT ↦ neg_log_clusterExcitationLaplace_sub_eq_backward_volterra hφ hφ₀ hφi hm hθ htT)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun t ht ↦ hY_nn t ht ω)
    have hYT : Y T ω = θ * integratedIntensity lam T ω := by simp [Y, integratedIntensity_apply]
    have hY0 : Y 0 ω = ∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s)) := by
      dsimp only [Y]; rw [Ioc_self, setIntegral_empty, mul_zero, zero_add]
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      simp only [projHawkesIntensity_zero, w, fθ, neg_neg,
        Real.exp_log (clusterExcitationLaplace_pos hφ hφ₀ hθ _)]
    refine ⟨hbd, ?_⟩
    rw [show -θ * integratedIntensity lam T ω = -(θ * integratedIntensity lam T ω) by ring,
      ← hYT, ← hY0]; exact htend
  have hRn_meas (n : ℕ) : AEStronglyMeasurable (R n) P := by
    rw [show R n = -∑ k ∈ Finset.range (2 ^ n), term n k by ext ω; simp [R]]
    exact (Finset.aestronglyMeasurable_sum _ fun k hk ↦
      (hterm_props n k hk).1.aestronglyMeasurable).neg
  have heq_zero : ∫ ω, (Real.exp (-θ * integratedIntensity lam T ω) -
      Real.exp (-∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s)))) ∂P = 0 :=
    tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
      (fun ω ↦ (M ω).real (Ioc 0 T) + integratedIntensity lam T ω) hRn_meas
      (((hint.integrable_process T).congr (hH T hT.le)).add (hint.integrable_integratedIntensity T))
      (fun n ↦ hbridge_ae.mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω.1 n)
      (hbridge_ae.mono fun ω hω ↦ hω.2)) (tendsto_const_nhds.congr fun n ↦ by
        rw [show (fun ω ↦ R n ω) = fun ω ↦ -∑ k ∈ Finset.range (2 ^ n), term n k ω from rfl,
          integral_neg, integral_finsetSum _ fun k hk ↦ (hterm_props n k hk).1,
          Finset.sum_eq_zero fun k hk ↦ (hterm_props n k hk).2, neg_zero])
  have hexp_int : Integrable (fun ω ↦ Real.exp (-θ * integratedIntensity lam T ω)) P :=
    (integrable_const (1 : ℝ)).mono' (((measurable_const.mul ((hint.adapted_integratedIntensity
      T).mono (ℱ.le T) le_rfl)).exp).aestronglyMeasurable) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_mul, neg_nonpos]
        exact mul_nonneg hθ (setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ hint.nonneg hs.1.le ω))
  rwa [integral_sub hexp_int (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_eq_zero] at heq_zero

/-! ### 4. Equality in Law, Mean Equality, Wasserstein Transfer, and Witness -/

private lemma measurable_integratedIntensity_of_isStochasticIntensity {Ω : Type*}
    {m : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ m} {H lam : ℝ → Ω → ℝ}
    (hint : IsStochasticIntensity ℱ P H lam) (T : ℝ) : Measurable (integratedIntensity lam T) := by
  rcases le_or_gt T 0 with hT | hT
  · simp [integratedIntensity_def, Ioc_eq_empty (not_lt.mpr hT), measurable_const]
  · exact (hint.adapted_integratedIntensity T).mono (ℱ.le T) le_rfl

section LinearHawkesAE

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ} {μ φ : ℝ → ℝ}
  (hord : IsOrderlyCountingMeasure M P) (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
  (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t)) (hint : IsStochasticIntensity ℱ P H lam)
  (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t)
  (hφi : IntegrableOn φ (Ici 0)) (hm : ∫ t in Ici 0, φ t < 1)

include hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm

/-- **Laplace-transform equality for orderly linear Hawkes processes (`a.e.` form).** -/
theorem integral_exp_neg_mul_integratedIntensity_eq_of_ae {T θ : ℝ} (hθ : 0 ≤ θ)
    (hμi : IntegrableOn μ (Ioc 0 T)) (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
        ∫ ξ, Real.exp (-θ * hawkesOakesIntegratedIntensity μ φ T ξ) ∂hawkesOakesLaw μ φ ∧
      ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
        Real.exp (-∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) := by
  have ho := integral_exp_neg_mul_hawkesOakesIntegratedIntensity hφ hφ₀ hμ hμ₀ hθ T hμi
  rcases le_or_gt T 0 with hT | hT
  · have he1 : ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P = 1 := by
      simp_rw [integratedIntensity_eq_zero_of_nonpos lam hT]; simp
    have he2 : Real.exp (-∫ s in Ioc 0 T,
        μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) = 1 := by
      simp [Ioc_eq_empty (not_lt.mpr hT)]
    exact ⟨he1.trans (ho.trans he2).symm, he1.trans he2.symm⟩
  · have h1 := integral_exp_neg_mul_integratedIntensity_eq_pos hord hM_adap hH hint hμ hμ₀ hφ hφ₀
      hφi hm hT hθ hμi hlam_ae
    exact ⟨h1.trans ho.symm, h1⟩

/-- **Laplace-transform equality for predictable orderly linear Hawkes processes.** -/
theorem integral_exp_neg_mul_integratedIntensity_eq {T θ : ℝ} (hθ : 0 ≤ θ)
    (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
        ∫ ξ, Real.exp (-θ * hawkesOakesIntegratedIntensity μ φ T ξ) ∂hawkesOakesLaw μ φ ∧
      ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
        Real.exp (-∫ s in Ioc 0 T, μ s * (θ + 1 - clusterExcitationLaplace φ θ (T - s))) :=
  integral_exp_neg_mul_integratedIntensity_eq_of_ae hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hθ
    hμi (ae_ae_hawkesIntensity_of_isStronglyPredictable hord hM_adap hμ hφ hlam_pred hlam)

/-- **Equality in law of integrated intensities (`a.e.` form).** -/
theorem map_integratedIntensity_eq_hawkesOakes_of_ae {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    P.map (integratedIntensity lam T) =
      (hawkesOakesLaw μ φ).map (hawkesOakesIntegratedIntensity μ φ T) :=
  map_eq_of_forall_integral_exp_neg_mul_eq
    (measurable_integratedIntensity_of_isStochasticIntensity hint T).aemeasurable
    (measurable_hawkesOakesIntegratedIntensity μ hφ hφ₀ T).aemeasurable
    (ae_of_all P fun ω ↦ setIntegral_nonneg measurableSet_Ioc fun _ hs ↦ hint.nonneg hs.1.le ω)
    (ae_of_all _ fun ξ ↦ hawkesOakesIntegratedIntensity_nonneg hμ₀ hφ₀ T ξ)
    fun _ hθ ↦ (integral_exp_neg_mul_integratedIntensity_eq_of_ae hord hM_adap hH hint hμ hμ₀
      hφ hφ₀ hφi hm hθ hμi hlam_ae).1

/-- **Equality in law of integrated intensities (predictable form).** -/
theorem map_integratedIntensity_eq_hawkesOakes {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    P.map (integratedIntensity lam T) =
      (hawkesOakesLaw μ φ).map (hawkesOakesIntegratedIntensity μ φ T) :=
  map_integratedIntensity_eq_hawkesOakes_of_ae hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi
    (ae_ae_hawkesIntensity_of_isStronglyPredictable hord hM_adap hμ hφ hlam_pred hlam)

/-- **Equality of mean integrated intensities (`a.e.` form).** -/
theorem integral_integratedIntensity_eq_hawkesOakes_of_ae {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    ∫ ω, integratedIntensity lam T ω ∂P =
      ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ := by
  have hlaw := map_integratedIntensity_eq_hawkesOakes_of_ae
    hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi hlam_ae
  calc ∫ ω, integratedIntensity lam T ω ∂P = ∫ x, x ∂(P.map (integratedIntensity lam T)) :=
        (integral_map (measurable_integratedIntensity_of_isStochasticIntensity hint T).aemeasurable
          measurable_id.aestronglyMeasurable).symm
    _ = ∫ x, x ∂((hawkesOakesLaw μ φ).map (hawkesOakesIntegratedIntensity μ φ T)) := by rw [hlaw]
    _ = ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ :=
        integral_map (measurable_hawkesOakesIntegratedIntensity μ hφ hφ₀ T).aemeasurable
          measurable_id.aestronglyMeasurable

/-- **Equality of mean integrated intensities (predictable form).** -/
theorem integral_integratedIntensity_eq_hawkesOakes {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    ∫ ω, integratedIntensity lam T ω ∂P =
      ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ :=
  integral_integratedIntensity_eq_hawkesOakes_of_ae hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi
    (ae_ae_hawkesIntensity_of_isStronglyPredictable hord hM_adap hμ hφ hlam_pred hlam)

/-- **Equality in law of normalized centered integrated intensities (`a.e.` form).** -/
theorem map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes_of_ae {T : ℝ}
    (hμi : IntegrableOn μ (Ioc 0 T)) (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    let meanP := ∫ ω, integratedIntensity lam T ω ∂P
    let meanHO := ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ
    P.map (fun ω ↦ (integratedIntensity lam T ω - meanP) / Real.sqrt T) = (hawkesOakesLaw μ φ).map
        (fun ξ ↦ (hawkesOakesIntegratedIntensity μ φ T ξ - meanHO) / Real.sqrt T) := by
  intro meanP meanHO
  have hmean : meanP = meanHO := integral_integratedIntensity_eq_hawkesOakes_of_ae
    hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi hlam_ae
  have hlaw := map_integratedIntensity_eq_hawkesOakes_of_ae
    hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi hlam_ae
  let g : ℝ → ℝ := fun x ↦ (x - meanHO) / Real.sqrt T
  have hg_m : Measurable g := (measurable_id.sub measurable_const).div_const _
  rw [hmean, show (fun ω ↦ (integratedIntensity lam T ω - meanHO) / Real.sqrt T) =
      g ∘ integratedIntensity lam T from rfl,
    show (fun ξ ↦ (hawkesOakesIntegratedIntensity μ φ T ξ - meanHO) / Real.sqrt T) =
      g ∘ hawkesOakesIntegratedIntensity μ φ T from rfl,
    ← Measure.map_map hg_m (measurable_integratedIntensity_of_isStochasticIntensity hint T),
    ← Measure.map_map hg_m (measurable_hawkesOakesIntegratedIntensity μ hφ hφ₀ T), hlaw]

/-- **Equality in law of normalized centered integrated intensities (predictable form).** -/
theorem map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes {T : ℝ}
    (hμi : IntegrableOn μ (Ioc 0 T))
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    let meanP := ∫ ω, integratedIntensity lam T ω ∂P
    let meanHO := ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ
    P.map (fun ω ↦ (integratedIntensity lam T ω - meanP) / Real.sqrt T) = (hawkesOakesLaw μ φ).map
        (fun ξ ↦ (hawkesOakesIntegratedIntensity μ φ T ξ - meanHO) / Real.sqrt T) :=
  map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes_of_ae hord hM_adap hH hint hμ hμ₀ hφ hφ₀
    hφi hm hμi (ae_ae_hawkesIntensity_of_isStronglyPredictable hord hM_adap hμ hφ hlam_pred hlam)

/-- **Inhomogeneous `1`-Wasserstein Gaussian approximation (`a.e.` form):** verbatim transfer of
`wassersteinEDist_hawkesOakes_le` to arbitrary orderly linear Hawkes processes. -/
theorem wassersteinEDist_linearHawkes_le_of_ae {T σ : ℝ} (hT : 0 < T)
    (hμi : IntegrableOn μ (Ioc 0 T)) (hσ : 0 < σ)
    (hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = μ s + ∫ r in Ioo 0 s, φ (s - r) ∂(M ω)) :
    let mean := ∫ ω, integratedIntensity lam T ω ∂P; let ψ := halfLineResolvent φ
    let m := ∫ t in Ici 0, φ t
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (integratedIntensity lam T ω - mean) / Real.sqrt T)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi) / σ) * |σ ^ 2 - (1 / T) * ∫ u in Ioc 0 T,
          (μ u + halfLineConv μ ψ u) * (∫ s in Ioc u T, ψ (s - u)) ^ 2| +
        (1 / σ ^ 2) * ((m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5) *
          (((1 / T) * ∫ t in Ioc 0 T, μ t) / Real.sqrt T))) := by
  have hmap := map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes_of_ae
    hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hμi hlam_ae
  dsimp only at hmap ⊢; rw [hmap]
  exact wassersteinEDist_hawkesOakes_le hφ hφ₀ hφi hm hμ hμ₀ hT hμi hσ

/-- **Inhomogeneous `1`-Wasserstein Gaussian approximation (predictable form).** -/
theorem wassersteinEDist_linearHawkes_le {T σ : ℝ} (hT : 0 < T) (hμi : IntegrableOn μ (Ioc 0 T))
    (hσ : 0 < σ)
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ t + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    let mean := ∫ ω, integratedIntensity lam T ω ∂P; let ψ := halfLineResolvent φ
    let m := ∫ t in Ici 0, φ t
    TauCeti.wassersteinEDist 1 (P.map fun ω ↦ (integratedIntensity lam T ω - mean) / Real.sqrt T)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal ((Real.sqrt (2 / Real.pi) / σ) * |σ ^ 2 - (1 / T) * ∫ u in Ioc 0 T,
          (μ u + halfLineConv μ ψ u) * (∫ s in Ioc u T, ψ (s - u)) ^ 2| +
        (1 / σ ^ 2) * ((m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5) *
          (((1 / T) * ∫ t in Ioc 0 T, μ t) / Real.sqrt T))) :=
  wassersteinEDist_linearHawkes_le_of_ae hord hM_adap hH hint hμ hμ₀ hφ hφ₀ hφi hm hT hμi hσ
    (ae_ae_hawkesIntensity_of_isStronglyPredictable hord hM_adap hμ hφ hlam_pred hlam)

end LinearHawkesAE

section LinearHawkesHomogeneous

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℝ m} {M : Ω → Measure ℝ} {H lam : ℝ → Ω → ℝ} {φ : ℝ → ℝ}
  (hord : IsOrderlyCountingMeasure M P) (hM_adap : ∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s)))
  (hH : ∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t)) (hint : IsStochasticIntensity ℱ P H lam)
  (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
  (hm_pos : 0 < ∫ t in Ici 0, φ t) (hm : ∫ t in Ici 0, φ t < 1)
  (hφm : IntegrableOn (fun t ↦ t * φ t) (Ici 0))

include hord hM_adap hH hint hφ hφ₀ hφi hm_pos hm hφm

/-- **Homogeneous `1`-Wasserstein Gaussian approximation for any subcritical Volterra resolvent:**
verbatim transfer of `exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent`. -/
theorem exists_wassersteinEDist_linearHawkes_const_le_of_resolvent {ψ : ℝ → ℝ}
    (hψ : Measurable ψ) (hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x) (hψi : IntegrableOn ψ (Ici 0))
    (hres : ∀ᵐ x ∂(volume.restrict (Ici 0)), ψ x = φ x + halfLineConv ψ φ x) {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ₀ + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    let σ := Real.sqrt ((μ₀ / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)
    0 < σ ∧ σ ^ 2 = μ₀ * (∫ t in Ici 0, φ t) ^ 2 / (1 - ∫ t in Ici 0, φ t) ^ 3 ∧
      ∃ C > 0, ∀ {T : ℝ}, 0 < T → let mean := ∫ ω, integratedIntensity lam T ω ∂P
        TauCeti.wassersteinEDist 1
            (P.map fun ω ↦ (integratedIntensity lam T ω - mean) / Real.sqrt T)
            (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
          ENNReal.ofReal (C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ s)) := by
  obtain ⟨hσ, hσ2, C, hC, hbd⟩ := exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent
    hφ hφ₀ hφi hm_pos hm hφm hψ hψ₀ hψi hres hμ₀
  refine ⟨hσ, hσ2, C, hC, fun {T} hT ↦ ?_⟩
  have hmap := map_centered_integratedIntensity_div_sqrt_eq_hawkesOakes hord hM_adap hH hint
    measurable_const (fun _ _ ↦ hμ₀.le) hφ hφ₀ hφi hm
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hlam_pred hlam (T := T)
  dsimp only at hmap ⊢; rw [hmap]; exact hbd hT

/-- **Homogeneous `1`-Wasserstein Gaussian approximation** using `halfLineResolvent φ`. -/
theorem exists_wassersteinEDist_linearHawkes_const_le {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hlam_pred : IsStronglyPredictable (ℱ.comp NNReal.coe_mono) (fun t : ℝ≥0 ↦ lam (t : ℝ)))
    (hlam : ∀ t > 0, ∀ᵐ ω ∂P, lam t ω = μ₀ + ∫ s in Ioo 0 t, φ (t - s) ∂(M ω)) :
    let ψ := halfLineResolvent φ
    let σ := Real.sqrt ((μ₀ / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)
    0 < σ ∧ σ ^ 2 = μ₀ * (∫ t in Ici 0, φ t) ^ 2 / (1 - ∫ t in Ici 0, φ t) ^ 3 ∧
      ∃ C > 0, ∀ {T : ℝ}, 0 < T → let mean := ∫ ω, integratedIntensity lam T ω ∂P
        TauCeti.wassersteinEDist 1
            (P.map fun ω ↦ (integratedIntensity lam T ω - mean) / Real.sqrt T)
            (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
          ENNReal.ofReal (C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ s)) :=
  exists_wassersteinEDist_linearHawkes_const_le_of_resolvent hord hM_adap hH hint hφ hφ₀ hφi hm_pos
    hm hφm (measurable_halfLineResolvent hφ) (fun x _ ↦ halfLineResolvent_nonneg φ x)
    (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hm) (ae_halfLineResolvent_eq hφ hφ₀ hφi hm)
    hμ₀ hlam_pred hlam

end LinearHawkesHomogeneous

/-- **Active non-vacuity witness:** the canonical unit-rate Poisson process (`μ ≡ 1`, `φ = 0`)
satisfies all hypotheses of `integral_exp_neg_mul_integratedIntensity_eq_of_ae` with explicit
Laplace transform `exp (-θ * T)`. -/
theorem exists_orderly_linearHawkes_laplace_witness :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (_ : Nontrivial Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ m) (M : Ω → Measure ℝ) (H lam : ℝ → Ω → ℝ),
      IsOrderlyCountingMeasure M P ∧ (∀ s ≥ 0, Measurable[ℱ s] (fun ω ↦ M ω (Ioc 0 s))) ∧
      (∀ t ≥ 0, ∀ᵐ ω ∂P, H t ω = (M ω).real (Ioc 0 t)) ∧ IsStochasticIntensity ℱ P H lam ∧
      (∀ T ≥ 0, ∀ θ ≥ 0, ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P =
          ∫ ξ, Real.exp (-θ * hawkesOakesIntegratedIntensity (fun _ ↦ 1) (fun _ ↦ 0) T ξ)
            ∂hawkesOakesLaw (fun _ ↦ 1) (fun _ ↦ 0) ∧
        ∫ ω, Real.exp (-θ * integratedIntensity lam T ω) ∂P = Real.exp (-θ * T)) := by
  obtain ⟨Ω, m, hnt, P, hP, ℱ, M, H, lam, hord, hadap, hH, hint, hlam⟩ :=
    exists_isOrderlyCountingMeasure
  refine ⟨Ω, m, hnt, P, hP, ℱ, M, H, lam, hord, hadap, hH, hint, fun T hT θ hθ ↦ ?_⟩
  have hlam_ae : ∀ᵐ ω ∂P, ∀ᵐ s ∂(volume.restrict (Ioc 0 T)),
      lam s ω = (1 : ℝ) + ∫ r in Ioo 0 s, (fun _ ↦ (0 : ℝ)) (s - r) ∂(M ω) :=
    hlam.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hω s hs.1.le
  obtain ⟨h1, h2⟩ := integral_exp_neg_mul_integratedIntensity_eq_of_ae hord hadap hH hint
    measurable_const (fun _ _ ↦ zero_le_one) measurable_const (fun _ _ ↦ le_rfl)
    integrableOn_zero (by norm_num : ∫ _ in Ici (0 : ℝ), (0 : ℝ) < 1) hθ
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hlam_ae
  have hL0 (x : ℝ) : clusterExcitationLaplace (fun _ ↦ 0) θ x = 1 := by
    rcases le_or_gt x 0 with hx | hx
    · exact clusterExcitationLaplace_of_nonpos _ _ hx
    · rw [clusterExcitationLaplace_eq_exp_neg_setIntegral measurable_const (fun _ _ ↦ le_rfl)
        integrableOn_zero (by norm_num : ∫ _ in Ici (0 : ℝ), (0 : ℝ) < 1) hθ hx.le]; simp
  refine ⟨h1, ?_⟩; rw [h2]; congr 1; simp_rw [hL0]
  rw [setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ show (1 : ℝ) * (θ + 1 - 1) = θ by ring,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc, sub_zero, max_eq_left hT]; ring

end ProbabilityTheory
