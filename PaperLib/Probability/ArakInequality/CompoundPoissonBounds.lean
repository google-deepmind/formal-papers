module

public import PaperLib.Probability.ArakInequality.Concentration
public import PaperLib.Probability.ArakInequality.Progressions

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import PaperLib.Probability.ArakInequality.Esseen
import PaperLib.Probability.ArakInequality.UnitCubeBound
import PaperLib.Probability.Concentration.BetaContinuity
import PaperLib.Probability.Concentration.BohrCovering

/-!
# Arak Compound Poisson Concentration Bounds and Structural Pillars

Establishes point-mass lower bounds, strict positivity, degenerate base cases, Arak's
one-dimensional convex generalized arithmetic progression concentration inequality
(`arak_compoundPoisson_cgap_bound`), and Arak's one-dimensional unit-cube generalized arithmetic
progression structural bound (`arak_compoundPoisson_unitCube_bound`) together with their
companion-law specializations (`concFunc_companionInfDivLaw_le_arakBeta`,
`exists_unitCube_companionInfDivLaw_bound`) and totalization-free hypothesis-sharpness
counterexamples unconditionally under standard Lean axioms for concentration functions of compound
Poisson laws `TauCeti.Probability.compoundPoissonMeasure` and companion infinitely divisible laws
`ProbabilityTheory.companionInfDivLaw`.

## Main definitions

None (all definitions are imported from `Concentration` and `Progressions`).

## Main results

* Base cases and positivity bounds (under standard Lean axioms):
  `ProbabilityTheory.exp_neg_le_concFunc_compoundPoisson`,
  `ProbabilityTheory.concFunc_compoundPoisson_pos`,
  `ProbabilityTheory.abs_log_concFunc_compoundPoisson_le`,
  `ProbabilityTheory.exp_neg_le_concFunc_companionInfDivLaw`,
  `ProbabilityTheory.concFunc_companionInfDivLaw_pos`,
  `ProbabilityTheory.concFunc_compoundPoisson_dirac_zero`,
  `ProbabilityTheory.exists_unitCube_symmSpectralMeasure_single`.
* Arak--Zaitsev CGAP and unit-cube compound Poisson inequalities (under standard Lean axioms):
  `ProbabilityTheory.arak_compoundPoisson_cgap_bound`,
  `ProbabilityTheory.arak_compoundPoisson_unitCube_bound`.
* Companion compound Poisson corollaries (under standard Lean axioms):
  `ProbabilityTheory.concFunc_companionInfDivLaw_le_arakBeta`,
  `ProbabilityTheory.exists_unitCube_companionInfDivLaw_bound`.
* Hypothesis-sharpness witnesses (under standard Lean axioms):
  `ProbabilityTheory.arakBeta_dirac_zero`,
  `ProbabilityTheory.arakBeta_dirac_zero_and_concFunc_eq_one`,
  `ProbabilityTheory.exists_rate_not_concFunc_compoundPoisson_le_of_arakBeta_zero`.

## References

* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. I*,
  Theory Probab. Appl. 25 (1981), 221–243.
* T. V. Arak, *On the convergence rate in Kolmogorov's uniform limit theorem. II*,
  Theory Probab. Appl. 26 (1982), 219–239.
* T. V. Arak and A. Yu. Zaitsev, *Uniform limit theorems for sums of independent random
  variables*, Trudy Mat. Inst. Steklov 174 (1986), 3–214 (*Proc. Steklov Inst. Math.* 174
  (1988), 1–222).
* F. Götze, Yu. S. Eliseeva, and A. Yu. Zaitsev, *On the convergence rate in Kolmogorov's
  uniform limit theorem*, Theory Probab. Appl. 62 (2018), 196–215.
* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. Point-Mass Lower Bounds and Degenerate Base Cases (Standard Lean Axioms) -/

section BaseCases

/-- The zero-jump Poisson event gives the universal lower bound
$\exp(-\alpha) \le Q(e(\alpha W), \tau)$ for any probability measure $W$ on a seminormed additive
commutative group and any nonnegative scale $\tau \ge 0$. -/
theorem exp_neg_le_concFunc_compoundPoisson {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (α : ℝ≥0) (W : Measure E) [IsProbabilityMeasure W]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-(α : ℝ)) ≤ concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ := by
  have h0 : Real.exp (-(α : ℝ)) ≤
      (TauCeti.Probability.compoundPoissonMeasure α W).real {0} :=
    TauCeti.Probability.exp_neg_le_compoundPoissonMeasure_real_singleton_zero α W
  have hsub : ({0} : Set E) ⊆ Metric.closedBall 0 (τ / 2) :=
    Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self (by linarith))
  exact h0.trans ((measureReal_mono hsub).trans
    (measureReal_closedBall_le_concFunc
      (TauCeti.Probability.compoundPoissonMeasure α W) 0 τ))

/-- Every compound Poisson distribution built from a probability jump measure has strictly
positive concentration function at all nonnegative scales $\tau \ge 0$ (including $\tau = 0$). -/
theorem concFunc_compoundPoisson_pos {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (α : ℝ≥0) (W : Measure E) [IsProbabilityMeasure W]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ :=
  (Real.exp_pos _).trans_le (exp_neg_le_concFunc_compoundPoisson α W hτ)

/-- For any probability measure $W$, rate $\alpha \ge 0$, and scale $\tau \ge 0$, the logarithmic
concentration $|\log Q(e(\alpha W), \tau)|$ is bounded above by $\alpha$. -/
theorem abs_log_concFunc_compoundPoisson_le {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] (α : ℝ≥0) (W : Measure E) [IsProbabilityMeasure W]
    {τ : ℝ} (hτ : 0 ≤ τ) :
    |Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ)| ≤ (α : ℝ) := by
  have hpos := concFunc_compoundPoisson_pos α W hτ
  have hle1 : concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ ≤ 1 :=
    concFunc_le_one _ τ
  have hexp := exp_neg_le_concFunc_compoundPoisson α W hτ
  have hlog_nonpos :
      Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ) ≤ 0 :=
    Real.log_nonpos hpos.le hle1
  have hlog_ge :
      -(α : ℝ) ≤ Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
  rw [abs_of_nonpos hlog_nonpos]
  linarith

/-- Point-mass lower bound $\exp(-n b / 2) \le Q(H^b, \tau)$ for the companion compound Poisson
law $H^b$ at every nonnegative scale $\tau \ge 0$. -/
theorem exp_neg_le_concFunc_companionInfDivLaw {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {n : ℕ} (a : Fin n → E) (b : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    Real.exp (-(((n : ℝ) * (b : ℝ)) / 2)) ≤ concFunc (companionInfDivLaw a b) τ := by
  rw [companionInfDivLaw_def]
  split_ifs with hn
  · subst hn
    simp [concFunc_dirac (0 : E) hτ]
  · have : IsProbabilityMeasure (symmSpectralMeasure a) :=
      isProbabilityMeasure_symmSpectralMeasure (Nat.pos_of_ne_zero hn) a
    have h := exp_neg_le_concFunc_compoundPoisson (((n : ℝ≥0) * b) / 2)
      (symmSpectralMeasure a) hτ
    push_cast at h
    exact h

/-- Strict positivity $0 < Q(H^b, \tau)$ of the concentration function of the companion compound
Poisson law $H^b$ at every nonnegative scale $\tau \ge 0$. -/
theorem concFunc_companionInfDivLaw_pos {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {n : ℕ} (a : Fin n → E) (b : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < concFunc (companionInfDivLaw a b) τ :=
  (Real.exp_pos _).trans_le (exp_neg_le_concFunc_companionInfDivLaw a b hτ)

/-- Base case at $W = \delta_0$: the compound Poisson law $e(\alpha \delta_0)$ equals $\delta_0$
and has exact concentration $Q(e(\alpha \delta_0), \tau) = 1$ for every $\alpha \ge 0$ and
$\tau \ge 0$. -/
theorem concFunc_compoundPoisson_dirac_zero {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd₂ E] (α : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    concFunc (TauCeti.Probability.compoundPoissonMeasure α (Measure.dirac (0 : E))) τ = 1 := by
  rw [TauCeti.Probability.compoundPoissonMeasure_dirac_zero, concFunc_dirac 0 hτ]

/-- Rank-one base case of the unit-cube GAP structural bound: for any single weight
$a \colon \mathrm{Fin}\,1 \to \mathbb{R}$, rate $\alpha \ge 0$, and scale $\delta \ge 0$, the
rank-one unit-cube progression generated by $a$ covers the entire support of
`symmSpectralMeasure a` with constant $C = 1$. -/
theorem exists_unitCube_symmSpectralMeasure_single (α : ℝ≥0) (a : Fin 1 → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ (r : ℕ) (g : Fin r → ℝ),
      1 ≤ r ∧
      (r : ℝ) ≤ |Real.log (concFunc
        (TauCeti.Probability.compoundPoissonMeasure α (symmSpectralMeasure a)) δ)| + 1 ∧
      (α : ℝ) * (symmSpectralMeasure a).real
          (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ = 0 := by
  refine ⟨1, a, le_rfl, ?_, ?_⟩
  · have hnn := abs_nonneg (Real.log (concFunc
      (TauCeti.Probability.compoundPoissonMeasure α (symmSpectralMeasure a)) δ))
    push_cast
    linarith
  · have ha_mem : a 0 ∈ closedNhbd (SymmGAP.unitCube a).image δ := by
      refine subset_closedNhbd hδ ?_
      rw [SymmGAP.mem_image_unitCube_iff]
      refine ⟨fun _ ↦ 1, fun _ ↦ by simp, ?_⟩
      simp
    have hmeas : MeasurableSet (closedNhbd (SymmGAP.unitCube a).image δ) :=
      measurableSet_closedNhbd_of_finite (SymmGAP.unitCube a).finite_image δ
    have hsymm : ∀ x : ℝ, -x ∈ closedNhbd (SymmGAP.unitCube a).image δ ↔
        x ∈ closedNhbd (SymmGAP.unitCube a).image δ :=
      neg_mem_closedNhbd_iff (fun _ hy ↦ (SymmGAP.unitCube a).neg_mem_image hy) δ
    have hcompl := symmSpectralMeasure_real_compl_of_symm Nat.one_pos a hmeas hsymm
    have hempty : {k : Fin 1 | a k ∉ closedNhbd (SymmGAP.unitCube a).image δ} = ∅ := by
      ext k
      rw [Fin.eq_zero k]
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      exact ha_mem
    rw [hempty, Set.ncard_empty, Nat.cast_zero, Nat.cast_one, one_mul] at hcompl
    rw [hcompl, mul_zero]

end BaseCases

/-! ### 2. Canonical Arak--Zaitsev Compound Poisson Theorems -/

section ArakCGAPProof

private abbrev Euc1 := EuclideanSpace ℝ (Fin 1)

private def realToEucOne : ℝ ≃ₗᵢ[ℝ] Euc1 where
  toFun x := WithLp.toLp 2 (fun _ ↦ x)
  invFun v := v 0
  left_inv _ := rfl
  right_inv v := by ext i; rw [Fin.eq_zero i]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
    rfl

private lemma realToEucOne_measurePreserving :
    MeasurePreserving realToEucOne volume volume := by
  have heq : (realToEucOne : ℝ → Euc1) =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ).symm := by
    ext u i; rfl
  rw [heq]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.comp
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm

private lemma concFunc_map_realToEucOne (F : Measure ℝ) (r : ℝ) :
    concFunc (F.map realToEucOne) r = concFunc F r := by
  have hpre : ∀ x : Euc1,
      realToEucOne ⁻¹' Metric.closedBall x (r / 2) =
        Metric.closedBall (realToEucOne.symm x) (r / 2) := fun x ↦ by
    ext y
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rw [show y - realToEucOne.symm x = realToEucOne.symm (realToEucOne y - x) by simp [map_sub],
      realToEucOne.symm.norm_map]
  simp_rw [concFunc_def,
    Measure.real_def,
    Measure.map_apply realToEucOne.continuous.measurable Metric.isClosed_closedBall.measurableSet,
    hpre]
  exact realToEucOne.toEquiv.symm.iSup_comp (g := fun y : ℝ ↦ F.real (Metric.closedBall y (r / 2)))

private lemma integral_closedBall_realToEucOne_two_pi (g : Euc1 → ℝ) :
    ∫ t in Metric.closedBall (0 : Euc1) (2 * Real.pi), g t =
      (2 * Real.pi) * ∫ u in Set.Icc (-1 : ℝ) 1, g (realToEucOne (2 * Real.pi * u)) := by
  have hcb_eq : Metric.closedBall (0 : Euc1) (2 * Real.pi) =
      (2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1) := by
    ext t
    simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set, Set.mem_image,
      Set.mem_Icc]
    constructor
    · intro ht
      refine ⟨realToEucOne (realToEucOne.symm t / (2 * Real.pi)),
        ⟨realToEucOne.symm t / (2 * Real.pi), ?_, rfl⟩, ?_⟩
      · have hnorm : |realToEucOne.symm t| ≤ 2 * Real.pi := by
          rw [← Real.norm_eq_abs, realToEucOne.symm.norm_map]
          simpa [Metric.mem_closedBall, dist_zero_right] using ht
        rw [abs_le] at hnorm
        exact ⟨(le_div_iff₀ Real.two_pi_pos).mpr (by linarith),
          (div_le_iff₀ Real.two_pi_pos).mpr (by linarith)⟩
      · ext i; rw [Fin.eq_zero i]
        change (2 * Real.pi) * (t 0 / (2 * Real.pi)) = t 0
        field_simp [Real.two_pi_pos.ne']
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      rw [← map_smul, realToEucOne.norm_map, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos Real.two_pi_pos]
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      nlinarith [Real.two_pi_pos]
  have hS_meas : MeasurableSet (realToEucOne '' Set.Icc (-1 : ℝ) 1) :=
    realToEucOne.toHomeomorph.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      measurableSet_Icc
  have hsmul_meas : MeasurableSet ((2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1)) :=
    hcb_eq ▸ Metric.isClosed_closedBall.measurableSet
  rw [hcb_eq, ← integral_indicator hsmul_meas]
  have hsmul := MeasureTheory.Measure.integral_comp_smul
    (volume : Measure Euc1)
    (((2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1)).indicator g) (2 * Real.pi)
  simp only [finrank_euclideanSpace_fin, abs_inv, pow_one,
    abs_of_pos Real.two_pi_pos, smul_eq_mul] at hsmul
  have hind1 : (fun x : Euc1 ↦
      ((2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1)).indicator g
        ((2 * Real.pi) • x)) =
      (realToEucOne '' Set.Icc (-1 : ℝ) 1).indicator (fun x ↦ g ((2 * Real.pi) • x)) := by
    ext x
    by_cases hx : x ∈ realToEucOne '' Set.Icc (-1 : ℝ) 1
    · rw [Set.indicator_of_mem (Set.smul_mem_smul_set hx), Set.indicator_of_mem hx]
    · have hnot : (2 * Real.pi : ℝ) • x ∉
          (2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1) := fun h ↦ by
        rw [Set.smul_mem_smul_set_iff₀ Real.two_pi_pos.ne'] at h
        exact hx h
      rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hx]
  rw [hind1, integral_indicator hS_meas] at hsmul
  have hmul := congrArg ((2 * Real.pi) * ·) hsmul
  change (2 * Real.pi) * ∫ x in realToEucOne '' Set.Icc (-1 : ℝ) 1, g ((2 * Real.pi) • x) =
      (2 * Real.pi) * ((2 * Real.pi)⁻¹ *
        ∫ x, ((2 * Real.pi : ℝ) • (realToEucOne '' Set.Icc (-1 : ℝ) 1)).indicator g x) at hmul
  rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul] at hmul
  rw [← hmul, realToEucOne_measurePreserving.setIntegral_image_emb
    realToEucOne.toHomeomorph.measurableEmbedding (fun x ↦ g ((2 * Real.pi) • x))
    (Set.Icc (-1 : ℝ) 1)]
  exact congrArg ((2 * Real.pi) * ·)
    (setIntegral_congr_fun measurableSet_Icc fun u _ ↦ by rw [← map_smul]; rfl)

private lemma exp_neg_mul_integral_Ioi {c : ℝ} (hc : 0 < c) (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(c * y))) (Set.Ioi a) volume ∧
      ∫ y in Set.Ioi a, Real.exp (-(c * y)) = c⁻¹ * Real.exp (-(c * a)) := by
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun y : ℝ ↦ -c⁻¹ * Real.exp (-(c * y))) (Real.exp (-(c * x))) x :=
    fun x _ ↦ by
      have hd : HasDerivAt (fun y : ℝ ↦ -(c * y)) (-c) x :=
        ((hasDerivAt_neg (c * x)).comp x ((hasDerivAt_id x).const_mul c)).congr_deriv (by ring)
      convert (hd.exp).const_mul (-c⁻¹) using 1
      field_simp [hc.ne']
  have hlimTop : Filter.Tendsto (fun y : ℝ ↦ -c⁻¹ * Real.exp (-(c * y)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hmul : Filter.Tendsto (fun y : ℝ ↦ c * y) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
    have hexp : Filter.Tendsto (fun y : ℝ ↦ Real.exp (-(c * y))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
    simpa using hexp.const_mul (-c⁻¹)
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun x _ ↦ (Real.exp_pos _).le) hlimTop
  refine ⟨hint, ?_⟩
  have heq := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlimTop
  linarith

private lemma exp_neg_integral_Ioi (a : ℝ) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y)) (Set.Ioi a) volume ∧
      ∫ y in Set.Ioi a, Real.exp (-y) = Real.exp (-a) := by
  simpa using exp_neg_mul_integral_Ioi zero_lt_one a

private lemma exp_neg_mul_rpow_integral_Ioi_le {p : ℝ} (hp : 0 < p) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ p) (Set.Ioi (0 : ℝ)) volume ∧
      ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * y ^ p ≤ 2 * (2 * p) ^ p := by
  have hhalf := exp_neg_mul_integral_Ioi (by norm_num : (0 : ℝ) < 1 / 2) 0
  have hhalf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-y / 2)) (Set.Ioi (0 : ℝ)) volume := by
    simpa [neg_div, div_eq_inv_mul] using hhalf.1
  have hhalf_val : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y / 2) = 2 := by
    simpa [neg_div, div_eq_inv_mul] using hhalf.2
  have hpt : ∀ y : ℝ, 0 < y → Real.exp (-y) * y ^ p ≤ (2 * p) ^ p * Real.exp (-y / 2) := by
    intro y hy
    have hexp_ge : y / (2 * p) ≤ Real.exp (y / (2 * p)) := by
      linarith [Real.add_one_le_exp (y / (2 * p))]
    have hrpow : (y / (2 * p)) ^ p ≤ (Real.exp (y / (2 * p))) ^ p :=
      Real.rpow_le_rpow (by positivity) hexp_ge hp.le
    rw [Real.div_rpow hy.le (by positivity), ← Real.exp_mul,
      show y / (2 * p) * p = y / 2 by field_simp [hp.ne']] at hrpow
    have hy_le : y ^ p ≤ (2 * p) ^ p * Real.exp (y / 2) := by
      rw [mul_comm]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) p)).mp hrpow
    calc Real.exp (-y) * y ^ p
        ≤ Real.exp (-y) * ((2 * p) ^ p * Real.exp (y / 2)) :=
          mul_le_mul_of_nonneg_left hy_le (Real.exp_pos _).le
      _ = (2 * p) ^ p * (Real.exp (-y) * Real.exp (y / 2)) := by ring
      _ = (2 * p) ^ p * Real.exp (-y / 2) := by rw [← Real.exp_add]; congr 1; ring
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-y) * y ^ p)
      (volume.restrict (Set.Ioi 0)) :=
    ((continuous_exp.comp continuous_neg).measurable.mul
      (measurable_id.pow_const p)).aestronglyMeasurable
  have hint_dom : IntegrableOn (fun y : ℝ ↦ (2 * p) ^ p * Real.exp (-y / 2))
      (Set.Ioi (0 : ℝ)) volume := hhalf_int.const_mul _
  have hint : IntegrableOn (fun y : ℝ ↦ Real.exp (-y) * y ^ p) (Set.Ioi (0 : ℝ)) volume := by
    refine hint_dom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le p))]
    exact hpt y hy
  refine ⟨hint, ?_⟩
  have hle := setIntegral_mono_on hint hint_dom measurableSet_Ioi fun y hy ↦ hpt y hy
  rw [integral_const_mul, hhalf_val] at hle
  linarith

private lemma volume_real_Icc_sep_le (P : ℝ → Prop) :
    volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | P u} ≤ 2 := by
  calc volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | P u}
      ≤ volume.real (Set.Icc (-1 : ℝ) 1) :=
        measureReal_mono (Set.sep_subset _ _) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    _ = 2 := by simp [Measure.real, Real.volume_Icc]; norm_num

private lemma measurable_volume_real_Icc_sublevel {f : ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (fun y : ℝ ↦ volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) := by
  have hm2 : Measurable (Function.uncurry fun y u : ℝ ↦
      if u ∈ Set.Icc (-1 : ℝ) 1 ∧ f u ≤ y then (1 : ℝ≥0∞) else 0) :=
    Measurable.ite
      ((measurableSet_Icc.preimage measurable_snd).inter
        (measurableSet_le (hf_meas.comp measurable_snd) measurable_fst))
      measurable_const measurable_const
  have hm : Measurable (fun y : ℝ ↦ volume {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) := by
    have hfin : ∀ y : ℝ, ∫⁻ u : ℝ, (if u ∈ Set.Icc (-1 : ℝ) 1 ∧ f u ≤ y then (1 : ℝ≥0∞) else 0)
        ∂volume = volume {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} := fun y ↦ by
      have hs : MeasurableSet {u : ℝ | u ∈ Set.Icc (-1 : ℝ) 1 ∧ f u ≤ y} :=
        measurableSet_Icc.inter (measurableSet_le hf_meas measurable_const)
      have heq : (fun u : ℝ ↦ if u ∈ Set.Icc (-1 : ℝ) 1 ∧ f u ≤ y then (1 : ℝ≥0∞) else 0) =
          {u : ℝ | u ∈ Set.Icc (-1 : ℝ) 1 ∧ f u ≤ y}.indicator (fun _ ↦ 1) := by
        ext u; simp [Set.indicator]
      rw [heq, lintegral_indicator hs, setLIntegral_one]
    simp_rw [← hfin]
    exact hm2.lintegral_prod_right'
  exact ENNReal.measurable_toReal.comp hm

private lemma integral_Icc_exp_neg_eq_layercake {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ u, 0 ≤ f u) :
    ∫ u in Set.Icc (-1 : ℝ) 1, Real.exp (-f u) =
      ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} := by
  have hint_lhs : IntegrableOn (fun u : ℝ ↦ Real.exp (-f u)) (Set.Icc (-1 : ℝ) 1) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Icc (-1 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    refine (integrable_const (1 : ℝ)).mono'
      ((continuous_exp.comp continuous_neg).measurable.comp hf_meas).aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf_nn u))
  have hint_rhs : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y})
      (Set.Ioi (0 : ℝ)) volume := by
    refine (exp_neg_integral_Ioi 0).1.const_mul 2 |>.mono'
      ((continuous_exp.comp continuous_neg).measurable.mul
        (measurable_volume_real_Icc_sublevel hf_meas)).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
    nlinarith [Real.exp_pos (-y), volume_real_Icc_sep_le (fun u ↦ f u ≤ y)]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    hint_lhs.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg)
      hint_rhs.aestronglyMeasurable]
  congr 1
  have hlhs_eq : ∀ u : ℝ, ENNReal.ofReal (Real.exp (-f u)) =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        if f u ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0 := fun u ↦ by
    have heq_set : (fun y : ℝ ↦ if f u ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) =
        (Set.Ici (f u)).indicator (fun y ↦ ENNReal.ofReal (Real.exp (-y))) := by
      ext y; simp [Set.indicator, Set.mem_Ici]
    rw [heq_set, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
    have hIoi : ∫⁻ y in Set.Ici (f u) ∩ Set.Ioi 0, ENNReal.ofReal (Real.exp (-y)) =
        ∫⁻ y in Set.Ioi (f u), ENNReal.ofReal (Real.exp (-y)) := by
      rw [← lintegral_indicator (measurableSet_Ici.inter measurableSet_Ioi),
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (f u))] with y (hy' : y ≠ f u)
      by_cases hy_gt : f u < y
      · simp [Set.indicator, hy_gt, hy_gt.le, (hf_nn u).trans_lt hy_gt]
      · have hnot1 : y ∉ Set.Ici (f u) ∩ Set.Ioi 0 := fun h ↦ hy_gt (lt_of_le_of_ne h.1 hy'.symm)
        simp [Set.indicator, hy_gt, hnot1]
    rw [hIoi, ← ofReal_integral_eq_lintegral_ofReal (exp_neg_integral_Ioi (f u)).1
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le), (exp_neg_integral_Ioi (f u)).2]
  have hrhs_eq : ∀ y : ℝ,
      ENNReal.ofReal (Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) =
      ∫⁻ u in Set.Icc (-1 : ℝ) 1,
        if f u ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0 := fun y ↦ by
    have hmeas_sub : MeasurableSet {u : ℝ | f u ≤ y} := measurableSet_le hf_meas measurable_const
    have hsplit : (fun u : ℝ ↦ if f u ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) =
        {u : ℝ | f u ≤ y}.indicator (fun _ ↦ ENNReal.ofReal (Real.exp (-y))) := by
      ext u; simp [Set.indicator]
    rw [hsplit, lintegral_indicator hmeas_sub, setLIntegral_const,
      Measure.restrict_apply' measurableSet_Icc,
      ENNReal.ofReal_mul (Real.exp_pos _).le, Measure.real_def,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
        (measure_mono (Set.sep_subset _ _)))]
    congr 2; ext u; simp [Set.mem_inter_iff, Set.mem_Icc, and_comm]
  simp_rw [hlhs_eq, hrhs_eq]
  have hmeas_prod : Measurable (Function.uncurry fun u y : ℝ ↦
      if f u ≤ y then ENNReal.ofReal (Real.exp (-y)) else 0) :=
    Measurable.ite (measurableSet_le (hf_meas.comp measurable_fst) measurable_snd)
      (ENNReal.measurable_ofReal.comp
        ((continuous_exp.comp continuous_neg).measurable.comp measurable_snd))
      measurable_const
  exact lintegral_lintegral_swap hmeas_prod.aemeasurable

private lemma isCGAP_smul_iff {r m : ℕ} {c : ℝ} (hc : c ≠ 0) (K : Set ℝ) :
    IsCGAP r m ((fun x ↦ c * x) '' K) ↔ IsCGAP r m K := by
  have himg : ∀ (c' : ℝ) {K' : Set ℝ}, IsCGAP r m K' → IsCGAP r m ((fun x ↦ c' * x) '' K') := by
    intro c' K' ⟨g, V, hV_cl, hV_co, hV_sy, h0, hfin, hcard, hK'_eq⟩
    subst hK'_eq
    refine ⟨c' • g, V, hV_cl, hV_co, hV_sy, h0, hfin, hcard, ?_⟩
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
    constructor
    · rintro ⟨x, ⟨ν, hν, rfl⟩, rfl⟩
      exact ⟨ν, hν, by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring⟩
    · rintro ⟨ν, hν, rfl⟩
      refine ⟨∑ j : Fin r, (ν j : ℝ) * g j, ⟨ν, hν, rfl⟩, ?_⟩
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun h ↦ ?_, himg c⟩
  have hback := himg c⁻¹ h
  simpa [Set.image_image, hc] using hback

private lemma arakBeta_map_mul_inv (r : ℕ) {m : ℕ} (W : Measure ℝ) {τ : ℝ} (hτ : 0 < τ) :
    arakBeta r m (W.map (fun x ↦ τ⁻¹ * x)) 1 = arakBeta r m W τ := by
  have hm_meas : Measurable (fun x : ℝ ↦ τ⁻¹ * x) := (continuous_const_mul τ⁻¹).measurable
  have hsets : {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧
      x = (W.map (fun x ↦ τ⁻¹ * x)).real (closedNhbd K 1)ᶜ} =
      {x : ℝ | ∃ K : Set ℝ, IsCGAP r m K ∧ x = W.real (closedNhbd K τ)ᶜ} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨K, hK, rfl⟩
      refine ⟨(fun u ↦ τ * u) '' K, (isCGAP_smul_iff hτ.ne' K).mpr hK, ?_⟩
      rw [Measure.real_def, Measure.map_apply hm_meas
        (measurableSet_closedNhbd_of_finite hK.finite 1).compl, Measure.real_def]
      congr 2; ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedNhbd_iff, Set.mem_image]
      rw [not_iff_not]
      exact ⟨fun ⟨k, hk, hd⟩ ↦ ⟨τ * k, ⟨k, hk, rfl⟩, by
          rwa [show τ⁻¹ * u - k = τ⁻¹ * (u - τ * k) by field_simp [hτ.ne'], abs_mul,
            abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one] at hd⟩,
        fun ⟨_, ⟨k, hk, rfl⟩, hd⟩ ↦ ⟨k, hk, by
          rw [show τ⁻¹ * u - k = τ⁻¹ * (u - τ * k) by field_simp [hτ.ne'], abs_mul,
            abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one]; exact hd⟩⟩
    · rintro ⟨K, hK, rfl⟩
      have hK' := (isCGAP_smul_iff (inv_ne_zero hτ.ne') K).mpr hK
      refine ⟨(fun u ↦ τ⁻¹ * u) '' K, hK', ?_⟩
      symm
      rw [Measure.real_def, Measure.map_apply hm_meas
        (measurableSet_closedNhbd_of_finite hK'.finite 1).compl, Measure.real_def]
      congr 2; ext u
      simp only [Set.mem_preimage, Set.mem_compl_iff, mem_closedNhbd_iff, Set.mem_image]
      rw [not_iff_not]
      exact ⟨fun ⟨_, ⟨k, hk, rfl⟩, hd⟩ ↦ ⟨k, hk, by
          rwa [show τ⁻¹ * u - τ⁻¹ * k = τ⁻¹ * (u - k) by ring, abs_mul,
            abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one] at hd⟩,
        fun ⟨k, hk, hd⟩ ↦ ⟨τ⁻¹ * k, ⟨k, hk, rfl⟩, by
          rw [show τ⁻¹ * u - τ⁻¹ * k = τ⁻¹ * (u - k) by ring, abs_mul,
            abs_of_pos (inv_pos.mpr hτ), inv_mul_le_iff₀ hτ, mul_one]; exact hd⟩⟩
  rw [arakBeta_def, arakBeta_def, hsets]

private lemma rpow_half_sub_two_ge_pow_inv_four (r : ℕ) :
    ((1 / 4 : ℝ) ^ (r + 1)) ≤ ((r : ℝ) + 1) ^ ((r : ℝ) / 2 - 2) := by
  rcases le_or_gt 4 r with hr4 | hr4
  · have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
    have hexp : (0 : ℝ) ≤ (r : ℝ) / 2 - 2 := by
      have : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr4
      linarith
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (Real.one_le_rpow hr1 hexp)
  · interval_cases r
    · norm_num
    · have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 16 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul zero_le_two]; norm_num
        nlinarith [Real.rpow_nonneg zero_le_two (3 / 2 : ℝ)]
      rw [show ((1 : ℕ) : ℝ) / 2 - 2 = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num)]
      push_cast
      rw [show (1 / 4 : ℝ) ^ (1 + 1) = (16 : ℝ)⁻¹ by norm_num,
        inv_le_inv₀ (by norm_num) (by positivity)]
      norm_num; exact h1
    · rw [show ((2 : ℕ) : ℝ) / 2 - 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]; norm_num
    · have hsq : ((4 : ℝ) ^ (1 / 2 : ℝ)) = 2 := by
        rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [show ((3 : ℕ) : ℝ) / 2 - 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (by norm_num),
        show ((3 : ℕ) : ℝ) + 1 = 4 by norm_num, hsq]
      norm_num

private lemma nat5_le_eight_pow : ∀ r : ℕ, (r + 1) ^ 5 ≤ 8 ^ (r + 1)
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := nat5_le_eight_pow (k + 1)
    have hlin : 2 * (k + 3) ≤ 3 * (k + 2) := by omega
    have hpow : (2 * (k + 3)) ^ 5 ≤ (3 * (k + 2)) ^ 5 := Nat.pow_le_pow_left hlin 5
    have h32 : 32 * (k + 3) ^ 5 ≤ 32 * (8 * (k + 2) ^ 5) := by
      calc 32 * (k + 3) ^ 5 = (2 * (k + 3)) ^ 5 := by ring
        _ ≤ (3 * (k + 2)) ^ 5 := hpow
        _ = 243 * (k + 2) ^ 5 := by ring
        _ ≤ 256 * (k + 2) ^ 5 := by gcongr; norm_num
        _ = 32 * (8 * (k + 2) ^ 5) := by ring
    have hstep : (k + 3) ^ 5 ≤ 8 * (k + 2) ^ 5 := Nat.le_of_mul_le_mul_left h32 (by norm_num)
    calc (k + 3) ^ 5 ≤ 8 * (k + 2) ^ 5 := hstep
      _ ≤ 8 * 8 ^ (k + 2) := Nat.mul_le_mul_left 8 ih
      _ = 8 ^ (k + 3) := by rw [← pow_succ']

private lemma nat_succ_le_two_pow : ∀ r : ℕ, r + 1 ≤ 2 ^ (r + 1)
  | 0 => by norm_num
  | k + 1 => by
    have ih := nat_succ_le_two_pow k
    rw [pow_succ' 2 (k + 1)]
    omega

private lemma arak_compoundPoisson_cgap_bound_one :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ (α : ℝ≥0), 0 < α → ∀ (W : Measure ℝ) [IsProbabilityMeasure W]
        (r : ℕ) {m : ℕ}, 0 < m → 0 < arakBeta r m W 1 →
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W) 1 ≤
          c₂ ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W 1)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((α : ℝ) * arakBeta r m W 1) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨C₀, C₁, hC₀_ge, hC₁_ge, hbohr⟩ := PaperLib.ProbabilityTheory.leb_le_of_not_subset_CGAP
  let C_E : ℝ :=
    ((max 1 (Nat.ceil (Real.sqrt 1)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ 1 *
      (4 * max 1 (Real.sqrt 1)) ^ 1 * (1 / (2 * Real.pi)) ^ 1
  let M : ℝ := max (4 * C₀) (8 * C₁)
  let c₂ : ℝ := max (8 * C₁) (8 * Real.pi * C_E * M)
  have hpi_CE_ge1 : 1 ≤ 2 * Real.pi * C_E := by
    dsimp only [C_E]
    have h1 : (1 : ℝ) ≤ (max 1 (Nat.ceil (Real.sqrt 1)) : ℝ) := by
      exact_mod_cast le_max_left 1 (Nat.ceil (Real.sqrt 1))
    have h2 : (1 : ℝ) ≤ 1 + (⌊2 * Real.pi⌋₊ : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) ⌊2 * Real.pi⌋₊]
    have h3 : (1 : ℝ) ≤ 4 * max 1 (Real.sqrt 1) := by
      linarith [le_max_left (1 : ℝ) (Real.sqrt 1)]
    have hprod : 1 ≤ ((max 1 (Nat.ceil (Real.sqrt 1)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ 1 *
        (4 * max 1 (Real.sqrt 1)) ^ 1 := by
      rw [pow_one, pow_one]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    calc (1 : ℝ)
        ≤ ((max 1 (Nat.ceil (Real.sqrt 1)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ 1 *
            (4 * max 1 (Real.sqrt 1)) ^ 1 := hprod
      _ = 2 * Real.pi *
            (((max 1 (Nat.ceil (Real.sqrt 1)) : ℝ) * (1 + (⌊2 * Real.pi⌋₊ : ℝ))) ^ 1 *
              (4 * max 1 (Real.sqrt 1)) ^ 1 * (1 / (2 * Real.pi)) ^ 1) := by
          rw [pow_one]; field_simp [Real.two_pi_pos.ne']
  have _hCE_pos : 0 < C_E := by dsimp only [C_E]; positivity
  have h4C₀_le_M : 4 * C₀ ≤ M := le_max_left _ _
  have h8C₁_le_M : 8 * C₁ ≤ M := le_max_right _ _
  have _hM_ge1 : 1 ≤ M := by linarith
  have hc₂_ge_8C₁ : 8 * C₁ ≤ c₂ := le_max_left _ _
  have hc₂_ge_prod : 8 * Real.pi * C_E * M ≤ c₂ := le_max_right _ _
  have hc₂_ge1 : 1 ≤ c₂ := by linarith
  refine ⟨c₂, hc₂_ge1, ?_⟩
  intro α hα W _ r m hm hβ_pos
  set β : ℝ := arakBeta r m W 1
  have hα_pos : (0 : ℝ) < (α : ℝ) := hα
  have hαβ_pos : 0 < (α : ℝ) * β := mul_pos hα_pos hβ_pos
  have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  by_cases hsmall : (α : ℝ) * β ≤ C₁ * ((r : ℝ) + 1) ^ 4
  · have hconc1 : concFunc (TauCeti.Probability.compoundPoissonMeasure α W) 1 ≤ 1 :=
      concFunc_le_one _ 1
    have hrpow_le : ((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2) ≤
        C₁ ^ (((r : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (2 * r + 2) := by
      have h1 : ((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2) ≤
          (C₁ * ((r : ℝ) + 1) ^ 4) ^ (((r : ℝ) + 1) / 2) :=
        Real.rpow_le_rpow hαβ_pos.le hsmall (by positivity)
      conv_rhs at h1 =>
        rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast ((r : ℝ) + 1) 4, ← Real.rpow_mul (by positivity),
          show (4 : ℕ) * (((r : ℝ) + 1) / 2) = ((2 * r + 2 : ℕ) : ℝ) by push_cast; ring,
          Real.rpow_natCast]
      exact h1
    have hC₁_rpow : C₁ ^ (((r : ℝ) + 1) / 2) ≤ C₁ ^ (r + 1) := by
      rw [← Real.rpow_natCast C₁ (r + 1)]
      exact Real.rpow_le_rpow_of_exponent_le hC₁_ge (by push_cast; linarith)
    have hmain_term : 1 ≤ c₂ ^ (r + 1) *
        (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))) := by
      have hsub := rpow_half_sub_two_ge_pow_inv_four r
      have hdiv_eq : ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((r : ℝ) + 1) ^ (2 * r + 2) =
          ((r : ℝ) + 1) ^ ((r : ℝ) / 2 - 2) := by
        rw [← Real.rpow_natCast ((r : ℝ) + 1) (2 * r + 2), ← Real.rpow_sub (by positivity)]
        congr 1; push_cast; ring
      have hc4 : (4 * C₁) ^ (r + 1) ≤ c₂ ^ (r + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (r + 1)
      have hC₁_ne : C₁ ≠ 0 := by linarith
      calc (1 : ℝ)
          = (4 * C₁) ^ (r + 1) * ((1 / 4 : ℝ) ^ (r + 1) / C₁ ^ (r + 1)) := by
              rw [mul_pow, div_pow, one_pow]; field_simp [hC₁_ne]
        _ ≤ c₂ ^ (r + 1) * (((r : ℝ) + 1) ^ ((r : ℝ) / 2 - 2) / C₁ ^ (((r : ℝ) + 1) / 2)) := by
              gcongr
        _ = c₂ ^ (r + 1) *
              (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (C₁ ^ (((r : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (2 * r + 2))) := by
              rw [← hdiv_eq, div_div, mul_comm (C₁ ^ (((r : ℝ) + 1) / 2))]
        _ ≤ c₂ ^ (r + 1) *
              (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))) := by
              gcongr
    exact hconc1.trans (hmain_term.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)))
  · push Not at hsmall
    let F : Measure ℝ := TauCeti.Probability.compoundPoissonMeasure α W
    let F_euc : Measure Euc1 := F.map realToEucOne
    let W_euc : Measure Euc1 := W.map realToEucOne
    have hF_euc_prob : IsProbabilityMeasure F_euc :=
      (Measure.isProbabilityMeasure_map_iff realToEucOne.continuous.measurable.aemeasurable).mpr
        inferInstance
    have hW_euc_prob : IsProbabilityMeasure W_euc :=
      (Measure.isProbabilityMeasure_map_iff realToEucOne.continuous.measurable.aemeasurable).mpr
        inferInstance
    have hF_euc_cp : F_euc = TauCeti.Probability.compoundPoissonMeasure α W_euc :=
      TauCeti.Probability.map_compoundPoissonMeasure α W
        realToEucOne.toLinearEquiv.toAddMonoidHom realToEucOne.continuous.measurable
    have hesseen := concFunc_le_integral_charFun_euclidean_scale F_euc
      (a := 2 * Real.pi) (τ := 1) Real.two_pi_pos zero_lt_one
    have hesseen' : concFunc F 1 ≤ C_E *
        ∫ t in Metric.closedBall (0 : Euc1) (2 * Real.pi), ‖charFun F_euc t‖ := by
      simpa [C_E, div_one] using (concFunc_map_realToEucOne F 1).symm.trans_le hesseen
    let f : ℝ → ℝ := fun u ↦ (α : ℝ) * ∫ x : ℝ, (1 - Real.cos (2 * Real.pi * u * x)) ∂W
    have hf_nn : ∀ u, 0 ≤ f u := fun u ↦ mul_nonneg hα_pos.le
      (integral_nonneg fun x ↦ sub_nonneg.mpr (Real.cos_le_one _))
    have hf_meas : Measurable f := by
      refine measurable_const.mul ?_
      have hmeas2 : Measurable (Function.uncurry fun u x : ℝ ↦
          1 - Real.cos (2 * Real.pi * u * x)) :=
        measurable_const.sub (Real.continuous_cos.measurable.comp (by fun_prop))
      exact hmeas2.stronglyMeasurable.integral_prod_right.measurable
    have hchar_norm : ∀ u : ℝ,
        ‖charFun F_euc (realToEucOne (2 * Real.pi * u))‖ = Real.exp (-f u) := fun u ↦ by
      rw [hF_euc_cp, TauCeti.Probability.charFun_compoundPoissonMeasure α W_euc
        (realToEucOne (2 * Real.pi * u)), Complex.norm_exp]
      congr 1
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.sub_re, Complex.one_re]
      have hcf : (charFun W_euc (realToEucOne (2 * Real.pi * u))).re =
          ∫ x : ℝ, Real.cos (2 * Real.pi * u * x) ∂W := by
        rw [charFun_apply]
        have hint_W : Integrable (fun x : Euc1 ↦
            Complex.exp (↑(inner ℝ x (realToEucOne (2 * Real.pi * u))) * Complex.I)) W_euc := by
          refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
          · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable
          · rw [Complex.norm_exp_ofReal_mul_I]
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_W]
        simp_rw [Complex.reCLM_apply]
        have himg_int := integral_map (μ := W) realToEucOne.continuous.measurable.aemeasurable
          (f := fun x : Euc1 ↦ (Complex.exp (↑(inner ℝ x (realToEucOne (2 * Real.pi * u))) *
            Complex.I)).re)
          (Continuous.aestronglyMeasurable (by fun_prop))
        change (∫ x : Euc1, (Complex.exp (↑(inner ℝ x (realToEucOne (2 * Real.pi * u))) *
            Complex.I)).re ∂(W.map realToEucOne)) = _
        rw [himg_int]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hinner : inner ℝ (realToEucOne x) (realToEucOne (2 * Real.pi * u)) =
            2 * Real.pi * u * x := by
          rw [realToEucOne.inner_map_map]; simp [mul_comm]
        rw [hinner, Complex.exp_ofReal_mul_I_re]
      have h1 : (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂W := by simp
      have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) W := integrable_const 1
      have hintcos : Integrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * u * x)) W :=
        (integrable_const (1 : ℝ)).mono'
          (Real.continuous_cos.comp (by fun_prop)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
      dsimp only [f]
      rw [hcf, integral_sub hint1 hintcos, ← h1]
      ring
    have hchg : ∫ t in Metric.closedBall (0 : Euc1) (2 * Real.pi), ‖charFun F_euc t‖ =
        (2 * Real.pi) * ∫ y in Set.Ioi (0 : ℝ),
          Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} := by
      rw [integral_closedBall_realToEucOne_two_pi]
      congr 1
      rw [setIntegral_congr_fun measurableSet_Icc fun u _ ↦ hchar_norm u]
      exact integral_Icc_exp_neg_eq_layercake hf_meas hf_nn
    set y₀ : ℝ := (α : ℝ) * β / (2 * C₁ * ((r : ℝ) + 1) ^ 4)
    have hy₀_pos : 0 < y₀ := by positivity
    have hint_layer : IntegrableOn (fun y : ℝ ↦
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) (Set.Ioi 0) volume := by
      refine ((exp_neg_integral_Ioi 0).1.const_mul 2).mono'
        ((continuous_exp.comp continuous_neg).measurable.mul
          (measurable_volume_real_Icc_sublevel hf_meas)).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le measureReal_nonneg)]
      nlinarith [Real.exp_pos (-y), volume_real_Icc_sep_le (fun u ↦ f u ≤ y)]
    have hsplit_y : ∫ y in Set.Ioi (0 : ℝ),
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} =
        (∫ y in Set.Ioc (0 : ℝ) y₀,
          Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) +
        (∫ y in Set.Ioi y₀,
          Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hy₀_pos.le]
      exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_layer.mono_set Set.Ioc_subset_Ioi_self)
        (hint_layer.mono_set (Set.Ioi_subset_Ioi hy₀_pos.le))
    have htail_bound : ∫ y in Set.Ioi y₀,
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} ≤
        2 * (M ^ (r + 1) *
          (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
      have hpt_tail : ∫ y in Set.Ioi y₀,
          Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} ≤
          2 * Real.exp (-y₀) := by
        have hle := setIntegral_mono_on (hint_layer.mono_set (Set.Ioi_subset_Ioi hy₀_pos.le))
          ((exp_neg_integral_Ioi y₀).1.const_mul 2) measurableSet_Ioi fun y _ ↦ by
            calc Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}
                ≤ Real.exp (-y) * 2 :=
                  mul_le_mul_of_nonneg_left (volume_real_Icc_sep_le _) (Real.exp_pos _).le
              _ = 2 * Real.exp (-y) := by ring
        rw [integral_const_mul, (exp_neg_integral_Ioi y₀).2] at hle
        exact hle
      let p : ℝ := ((r : ℝ) + 1) / 2
      have hp_pos : 0 < p := by positivity
      have hexp_y0 : Real.exp (-y₀) ≤ (p / y₀) ^ p := by
        have h1 : y₀ / p ≤ Real.exp (y₀ / p) := by linarith [Real.add_one_le_exp (y₀ / p)]
        have h2 : (y₀ / p) ^ p ≤ Real.exp y₀ := by
          have := Real.rpow_le_rpow (by positivity) h1 hp_pos.le
          rwa [← Real.exp_mul, show y₀ / p * p = y₀ by field_simp [hp_pos.ne']] at this
        calc Real.exp (-y₀) = (Real.exp y₀)⁻¹ := Real.exp_neg y₀
          _ ≤ ((y₀ / p) ^ p)⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos (by positivity) p) h2
          _ = (y₀ / p)⁻¹ ^ p := (Real.inv_rpow (by positivity) p).symm
          _ = (p / y₀) ^ p := by rw [inv_div]
      have hp_div : p / y₀ = C₁ * ((r : ℝ) + 1) ^ 5 / ((α : ℝ) * β) := by
        dsimp only [p, y₀]; field_simp [hαβ_pos.ne']
      have hr5 : ((r : ℝ) + 1) ^ (5 * (((r : ℝ) + 1) / 2)) =
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ((r : ℝ) + 1) ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      have h8_ge : ((r : ℝ) + 1) ^ (5 / 2 : ℝ) ≤ (8 : ℝ) ^ (((r : ℝ) + 1) / 2) := by
        have hr5' : ((r : ℝ) + 1) ^ (5 / 2 : ℝ) = (((r + 1 : ℕ) ^ 5 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast ((r : ℝ) + 1) 5, ← Real.rpow_mul (by positivity)]
          congr 1; norm_num
        have h8' : (8 : ℝ) ^ (((r : ℝ) + 1) / 2) = (((8 : ℕ) ^ (r + 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          push_cast
          rw [← Real.rpow_natCast (8 : ℝ) (r + 1), ← Real.rpow_mul (by norm_num)]
          congr 1; push_cast; ring
        rw [hr5', h8']
        exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast nat5_le_eight_pow r)
          (by norm_num)
      have h8C₁_rpow : (8 * C₁) ^ (((r : ℝ) + 1) / 2) ≤ M ^ (r + 1) := by
        have h1 : (8 * C₁) ^ (((r : ℝ) + 1) / 2) ≤ (8 * C₁) ^ (r + 1) := by
          rw [← Real.rpow_natCast (8 * C₁) (r + 1)]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
        exact h1.trans (pow_le_pow_left₀ (by positivity) h8C₁_le_M (r + 1))
      have hexp_clean : Real.exp (-y₀) ≤ M ^ (r + 1) *
          (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))) := by
        calc Real.exp (-y₀)
            ≤ (p / y₀) ^ p := hexp_y0
          _ = C₁ ^ p * ((r : ℝ) + 1) ^ (5 * p) / ((α : ℝ) * β) ^ p := by
              rw [hp_div, Real.div_rpow (by positivity) hαβ_pos.le,
                Real.mul_rpow (by positivity) (by positivity),
                ← Real.rpow_natCast ((r : ℝ) + 1) 5, ← Real.rpow_mul (by positivity)]
              push_cast; rfl
          _ = C₁ ^ p * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ((r : ℝ) + 1) ^ (5 / 2 : ℝ)) /
                ((α : ℝ) * β) ^ p := by dsimp only [p]; rw [hr5]
          _ ≤ C₁ ^ p * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * (8 : ℝ) ^ (((r : ℝ) + 1) / 2)) /
                ((α : ℝ) * β) ^ p := by gcongr
          _ = (8 * C₁) ^ (((r : ℝ) + 1) / 2) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))) := by
              dsimp only [p]
              rw [show (8 * C₁) ^ (((r : ℝ) + 1) / 2) =
                    (8 : ℝ) ^ (((r : ℝ) + 1) / 2) * C₁ ^ (((r : ℝ) + 1) / 2) from
                  Real.mul_rpow (by norm_num) (by linarith),
                Real.mul_rpow hα_pos.le hβ_pos.le]
              ring
          _ ≤ M ^ (r + 1) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))) := by
              gcongr
      exact hpt_tail.trans (mul_le_mul_of_nonneg_left hexp_clean zero_le_two)
    have hpt_body : ∀ y ∈ Set.Ioc (0 : ℝ) y₀,
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} ≤
          C₀ ^ (r + 1) *
            (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
                (Real.exp (-y) * y ^ (1 / 2 : ℝ)) +
              ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
                (Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) := by
      intro y hy
      have hy_pos : 0 < y := hy.1
      set A : Set ℝ := {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}
      have hA_meas : MeasurableSet A :=
        measurableSet_Icc.inter (measurableSet_le hf_meas measurable_const)
      have hA_sub : A ⊆ Set.Icc (-1 : ℝ) 1 := Set.sep_subset _ _
      set η : ℝ := 2 * y / ((α : ℝ) * β)
      have hη_pos : 0 < η := by positivity
      have hη_le : η ≤ 1 / (C₁ * ((r : ℝ) + 1) ^ 4) := by
        dsimp only [η]
        rw [div_le_div_iff₀ hαβ_pos (by positivity), one_mul]
        have hy_mul : y * (2 * C₁ * ((r : ℝ) + 1) ^ 4) ≤ (α : ℝ) * β :=
          (le_div_iff₀ (by positivity : 0 < 2 * C₁ * ((r : ℝ) + 1) ^ 4)).mp hy.2
        linarith
      have hvol_le : volume.real A ≤
          C₀ ^ (r + 1) * (Real.sqrt η / (m : ℝ) + ((r : ℝ) + 1) ^ (2 * r) *
            η ^ (((r : ℝ) + 1) / 2)) := by
        by_cases hA_pos : 0 < volume.real A
        · refine hbohr r hm hη_pos hη_le hA_meas hA_sub hA_pos ?_
          intro K hK hsub
          let g : ℝ → ℝ := fun x ↦
            (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x))
          have hnot_sub : (closedNhbd K 1)ᶜ ⊆ {x : ℝ | η ≤ g x} := by
            intro x hx; by_contra hx_lt
            change ¬ (η ≤ g x) at hx_lt
            exact hx (hsub (not_le.mp hx_lt).le)
          have hβ_le_g : β ≤ W.real {x : ℝ | η ≤ g x} :=
            (arakBeta_le_of_isCGAP hK W 1).trans (measureReal_mono hnot_sub (measure_ne_top W _))
          have hg_nn : ∀ x : ℝ, 0 ≤ g x := fun x ↦ mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
            (setIntegral_nonneg hA_meas fun u _ ↦ sub_nonneg.mpr (Real.cos_le_one _))
          have hg_meas : Measurable g := by
            refine measurable_const.mul ?_
            have hmeas2 : Measurable (Function.uncurry fun x u : ℝ ↦
                1 - Real.cos (2 * Real.pi * u * x)) :=
              measurable_const.sub (Real.continuous_cos.measurable.comp (by fun_prop))
            exact (hmeas2.stronglyMeasurable.integral_prod_right
              (ν := volume.restrict A)).measurable
          have hfinA : IsFiniteMeasure (volume.restrict A) :=
            ⟨by rw [Measure.restrict_apply_univ]
                exact lt_of_le_of_lt (measure_mono hA_sub)
                  (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)⟩
          have hg_int : Integrable g W := by
            refine (integrable_const (2 : ℝ)).mono' hg_meas.aestronglyMeasurable
              (Eventually.of_forall fun x ↦ ?_)
            rw [Real.norm_of_nonneg (hg_nn x)]
            have hint_bnd : ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) ≤
                ∫ _ in A, (2 : ℝ) := by
              refine setIntegral_mono_on ?_ (integrable_const (2 : ℝ) (μ := volume.restrict A))
                hA_meas fun u _ ↦ by linarith [Real.neg_one_le_cos (2 * Real.pi * u * x)]
              refine (integrable_const (2 : ℝ) (μ := volume.restrict A)).mono' ?_
                (Eventually.of_forall fun u ↦ ?_)
              · exact (Continuous.aestronglyMeasurable (by fun_prop) :
                  AEStronglyMeasurable (fun u : ℝ ↦ 1 - Real.cos (2 * Real.pi * u * x)) _)
              · rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
                linarith [Real.neg_one_le_cos (2 * Real.pi * u * x)]
            rw [setIntegral_const, smul_eq_mul] at hint_bnd
            calc g x = (volume.real A)⁻¹ * ∫ u in A, (1 - Real.cos (2 * Real.pi * u * x)) := rfl
              _ ≤ (volume.real A)⁻¹ * (volume.real A * 2) :=
                  mul_le_mul_of_nonneg_left hint_bnd (inv_nonneg.mpr measureReal_nonneg)
              _ = 2 := by rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul]
          have hmarkov : η * W.real {x : ℝ | η ≤ g x} ≤ ∫ x, g x ∂W := by
            simpa [Measure.real_def] using
              mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall hg_nn) hg_int η
          have hprod_int : Integrable (Function.uncurry fun x u : ℝ ↦
              1 - Real.cos (2 * Real.pi * u * x)) (W.prod (volume.restrict A)) := by
            refine (integrable_const (2 : ℝ)).mono'
              (measurable_const.sub (Real.continuous_cos.measurable.comp
                (by fun_prop))).aestronglyMeasurable
              (Eventually.of_forall fun p ↦ by
                dsimp only [Function.uncurry]
                rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
                linarith [Real.neg_one_le_cos (2 * Real.pi * p.2 * p.1)])
          have hfubini : ∫ x, g x ∂W = (volume.real A)⁻¹ * ∫ u in A, ((α : ℝ)⁻¹ * f u) := by
            calc ∫ x, g x ∂W
                = (volume.real A)⁻¹ *
                    ∫ x, ∫ u, (1 - Real.cos (2 * Real.pi * u * x)) ∂(volume.restrict A) ∂W :=
                  integral_const_mul _ _
              _ = (volume.real A)⁻¹ *
                    ∫ u, ∫ x, (1 - Real.cos (2 * Real.pi * u * x)) ∂W ∂(volume.restrict A) := by
                  congr 1; exact integral_integral_swap hprod_int
              _ = (volume.real A)⁻¹ * ∫ u in A, ((α : ℝ)⁻¹ * f u) := by
                  congr 1; refine setIntegral_congr_fun hA_meas fun u _ ↦ ?_
                  dsimp only [f]; rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
          have hint_f_le : ∫ u in A, ((α : ℝ)⁻¹ * f u) ≤ ∫ _ in A, ((α : ℝ)⁻¹ * y) := by
            refine setIntegral_mono_on ?_
              (integrable_const ((α : ℝ)⁻¹ * y) (μ := volume.restrict A))
              hA_meas fun u hu ↦ mul_le_mul_of_nonneg_left hu.2 (inv_nonneg.mpr hα_pos.le)
            refine (integrable_const (2 : ℝ) (μ := volume.restrict A)).mono'
              (hf_meas.const_mul (α : ℝ)⁻¹).aestronglyMeasurable
              (Eventually.of_forall fun u ↦ ?_)
            rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hα_pos.le) (hf_nn u))]
            dsimp only [f]; rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
            calc ∫ x : ℝ, (1 - Real.cos (2 * Real.pi * u * x)) ∂W
                ≤ ∫ _ : ℝ, (2 : ℝ) ∂W := integral_mono
                  ((integrable_const (2 : ℝ)).mono'
                    (measurable_const.sub (Real.continuous_cos.measurable.comp
                      (by fun_prop))).aestronglyMeasurable
                    (Eventually.of_forall fun x ↦ by
                      rw [Real.norm_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
                      linarith [Real.neg_one_le_cos (2 * Real.pi * u * x)]))
                  (integrable_const 2) fun x ↦ by
                    linarith [Real.neg_one_le_cos (2 * Real.pi * u * x)]
              _ = 2 := by simp
          rw [setIntegral_const, smul_eq_mul] at hint_f_le
          have hint_g_le : ∫ x, g x ∂W ≤ y / (α : ℝ) := by
            calc ∫ x, g x ∂W = (volume.real A)⁻¹ * ∫ u in A, ((α : ℝ)⁻¹ * f u) := hfubini
              _ ≤ (volume.real A)⁻¹ * (volume.real A * ((α : ℝ)⁻¹ * y)) :=
                  mul_le_mul_of_nonneg_left hint_f_le (inv_nonneg.mpr measureReal_nonneg)
              _ = y / (α : ℝ) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hA_pos.ne', one_mul, div_eq_inv_mul]
          have hηβ : η * β = 2 * y / (α : ℝ) := by
            dsimp only [η]; field_simp [hα_pos.ne', hβ_pos.ne']
          have h2y_le : 2 * (y / (α : ℝ)) ≤ y / (α : ℝ) := by
            rw [← mul_div_assoc]
            calc 2 * y / (α : ℝ) = η * β := hηβ.symm
              _ ≤ η * W.real {x : ℝ | η ≤ g x} := mul_le_mul_of_nonneg_left hβ_le_g hη_pos.le
              _ ≤ ∫ x, g x ∂W := hmarkov
              _ ≤ y / (α : ℝ) := hint_g_le
          linarith [div_pos hy_pos hα_pos]
        · rw [le_antisymm (not_lt.mp hA_pos) measureReal_nonneg]; positivity
      have hsqrt_eta : Real.sqrt η / (m : ℝ) =
          Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) * y ^ (1 / 2 : ℝ) := by
        dsimp only [η]
        rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num) y, Real.sqrt_eq_rpow y]
        ring
      have hrpow_eta : η ^ (((r : ℝ) + 1) / 2) =
          (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) * y ^ (((r : ℝ) + 1) / 2) := by
        dsimp only [η]
        rw [show 2 * y / ((α : ℝ) * β) = (2 / ((α : ℝ) * β)) * y by ring,
          Real.mul_rpow (by positivity) hy_pos.le]
      calc Real.exp (-y) * volume.real A
          ≤ Real.exp (-y) * (C₀ ^ (r + 1) * (Real.sqrt η / (m : ℝ) +
              ((r : ℝ) + 1) ^ (2 * r) * η ^ (((r : ℝ) + 1) / 2))) :=
            mul_le_mul_of_nonneg_left hvol_le (Real.exp_pos _).le
        _ = C₀ ^ (r + 1) *
              (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
                  (Real.exp (-y) * y ^ (1 / 2 : ℝ)) +
                ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
                  (Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) := by
            rw [hsqrt_eta, hrpow_eta]; ring
    have hbody_bound : ∫ y in Set.Ioc (0 : ℝ) y₀,
        Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y} ≤
        2 * (M ^ (r + 1) *
          (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
      have hint1 := exp_neg_mul_rpow_integral_Ioi_le (p := 1 / 2) (by norm_num)
      have hint2 := exp_neg_mul_rpow_integral_Ioi_le (p := ((r : ℝ) + 1) / 2) (by positivity)
      have hterm1_int : IntegrableOn (fun y : ℝ ↦
          Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
            (Real.exp (-y) * y ^ (1 / 2 : ℝ))) (Set.Ioc 0 y₀) volume :=
        (hint1.1.mono_set Set.Ioc_subset_Ioi_self).const_mul _
      have hterm2_int : IntegrableOn (fun y : ℝ ↦
          ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
            (Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) (Set.Ioc 0 y₀) volume :=
        (hint2.1.mono_set Set.Ioc_subset_Ioi_self).const_mul _
      have hmono := setIntegral_mono_on (hint_layer.mono_set Set.Ioc_subset_Ioi_self)
        ((hterm1_int.add hterm2_int).const_mul _) measurableSet_Ioc hpt_body
      have hadd : ∫ y in Set.Ioc 0 y₀,
          ((fun y : ℝ ↦ Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
              (Real.exp (-y) * y ^ (1 / 2 : ℝ))) +
            (fun y : ℝ ↦ ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
              (Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2)))) y =
          (∫ y in Set.Ioc 0 y₀, Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
              (Real.exp (-y) * y ^ (1 / 2 : ℝ))) +
          (∫ y in Set.Ioc 0 y₀, ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) +
            1) / 2) *
              (Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) :=
        integral_add hterm1_int hterm2_int
      rw [integral_const_mul] at hmono
      change _ ≤ C₀ ^ (r + 1) * ∫ y in Set.Ioc 0 y₀, _ at hmono
      rw [hadd, integral_const_mul, integral_const_mul] at hmono
      have hi1 : ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ) ≤ 2 := by
        have hsub : ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ) ≤
            ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * y ^ (1 / 2 : ℝ) :=
          setIntegral_mono_set hint1.1
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
            (Eventually.of_forall fun _ hx ↦ hx.1)
        have hval : 2 * (2 * (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = 2 := by norm_num
        linarith [hint1.2, hval]
      have hi2 : ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2) ≤
          2 * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) := by
        have hsub : ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2) ≤
            ∫ y in Set.Ioi (0 : ℝ), Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2) :=
          setIntegral_mono_set hint2.1
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
                exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hy.le _))
            (Eventually.of_forall fun _ hx ↦ hx.1)
        have hval : 2 * (2 * (((r : ℝ) + 1) / 2)) ^ (((r : ℝ) + 1) / 2) =
            2 * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) := by congr 2; ring
        linarith [hint2.2, hval]
      have hC₀_sqrt2 : C₀ ^ (r + 1) * Real.sqrt 2 ≤ M ^ (r + 1) := by
        have hsqrt2_le : Real.sqrt 2 ≤ 4 ^ (r + 1) := by
          have hs2 : Real.sqrt 2 ≤ 2 := by
            rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
          exact hs2.trans (le_trans (by norm_num)
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.succ_pos r)))
        calc C₀ ^ (r + 1) * Real.sqrt 2 ≤ C₀ ^ (r + 1) * 4 ^ (r + 1) :=
              mul_le_mul_of_nonneg_left hsqrt2_le (by positivity)
          _ = (4 * C₀) ^ (r + 1) := by rw [← mul_pow, mul_comm C₀ 4]
          _ ≤ M ^ (r + 1) := pow_le_pow_left₀ (by positivity) h4C₀_le_M (r + 1)
      have h2_pow_half : (2 : ℝ) ^ (((r : ℝ) + 1) / 2) ≤ 2 ^ (r + 1) := by
        rw [← Real.rpow_natCast (2 : ℝ) (r + 1)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      have hr1_half : ((r : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 ^ (r + 1) := by
        have h12 : ((r : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (r : ℝ) + 1 := by
          conv_rhs => rw [← Real.rpow_one ((r : ℝ) + 1)]
          exact Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        have h2r : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (r + 1) := by
          exact_mod_cast nat_succ_le_two_pow r
        exact h12.trans h2r
      have hr_exp : ((r : ℝ) + 1) ^ (2 * r) * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2) =
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) * ((r : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast ((r : ℝ) + 1) (2 * r), ← Real.rpow_add (by positivity),
          ← Real.rpow_add (by positivity)]
        congr 1; push_cast; ring
      have hpart1 : C₀ ^ (r + 1) * (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
          ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ)) ≤
          2 * (M ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)))) :=
        calc C₀ ^ (r + 1) * (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
              ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ))
            ≤ C₀ ^ (r + 1) * (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) * 2) := by
              gcongr
          _ = 2 * ((C₀ ^ (r + 1) * Real.sqrt 2) * (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)))) := by
              ring
          _ ≤ 2 * (M ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)))) := by gcongr
      have hpart2 : C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) *
          (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
          ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2)) ≤
          2 * (M ^ (r + 1) *
            (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) :=
        calc C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) *
              (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
              ∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))
            ≤ C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) *
                (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
                (2 * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2))) := by gcongr
          _ = 2 * ((C₀ ^ (r + 1) * (2 : ℝ) ^ (((r : ℝ) + 1) / 2) * ((r : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
              rw [Real.div_rpow (by norm_num) hαβ_pos.le]
              calc C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) *
                    ((2 : ℝ) ^ (((r : ℝ) + 1) / 2) / ((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)) *
                    (2 * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2)))
                  = 2 * (C₀ ^ (r + 1) * (2 : ℝ) ^ (((r : ℝ) + 1) / 2) *
                      (((r : ℝ) + 1) ^ (2 * r) * ((r : ℝ) + 1) ^ (((r : ℝ) + 1) / 2)) /
                      ((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)) := by ring
                _ = 2 * ((C₀ ^ (r + 1) * (2 : ℝ) ^ (((r : ℝ) + 1) / 2) *
                      ((r : ℝ) + 1) ^ (1 / 2 : ℝ)) *
                      (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((α : ℝ) * β) ^ (((r : ℝ) +
                        1) / 2))) := by
                    rw [hr_exp]; ring
          _ ≤ 2 * ((C₀ ^ (r + 1) * 2 ^ (r + 1) * 2 ^ (r + 1)) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
              gcongr
          _ = 2 * ((4 * C₀) ^ (r + 1) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_pow]; ring
          _ ≤ 2 * (M ^ (r + 1) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
              gcongr
      calc ∫ y in Set.Ioc (0 : ℝ) y₀,
            Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}
          ≤ C₀ ^ (r + 1) *
              (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
                  (∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ)) +
                ((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
                  (∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) := hmono
        _ = C₀ ^ (r + 1) * (Real.sqrt 2 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) *
                (∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (1 / 2 : ℝ))) +
              C₀ ^ (r + 1) * (((r : ℝ) + 1) ^ (2 * r) * (2 / ((α : ℝ) * β)) ^ (((r : ℝ) + 1) / 2) *
                (∫ y in Set.Ioc (0 : ℝ) y₀, Real.exp (-y) * y ^ (((r : ℝ) + 1) / 2))) := by
            rw [mul_add]
        _ ≤ 2 * (M ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)))) +
              2 * (M ^ (r + 1) *
                (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) :=
            add_le_add hpart1 hpart2
        _ = 2 * (M ^ (r + 1) *
              (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β)) +
                ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2)))) := by
            ring
    set T₁ : ℝ := 1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β))
    set T₂ : ℝ := ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * β) ^ (((r : ℝ) + 1) / 2))
    have hT₁_nn : 0 ≤ T₁ := by positivity
    have _hT₂_nn : 0 ≤ T₂ := by positivity
    have hCE_pi_pow : 8 * Real.pi * C_E ≤ (8 * Real.pi * C_E) ^ (r + 1) := by
      have h8ge1 : 1 ≤ 8 * Real.pi * C_E := by linarith
      simpa using pow_le_pow_right₀ h8ge1 (Nat.succ_pos r)
    calc concFunc F 1
        ≤ C_E * ∫ t in Metric.closedBall (0 : Euc1) (2 * Real.pi), ‖charFun F_euc t‖ := hesseen'
      _ = C_E * ((2 * Real.pi) *
            ((∫ y in Set.Ioc (0 : ℝ) y₀,
                Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}) +
              (∫ y in Set.Ioi y₀,
                Real.exp (-y) * volume.real {u ∈ Set.Icc (-1 : ℝ) 1 | f u ≤ y}))) := by
            rw [hchg, hsplit_y]
      _ ≤ C_E * ((2 * Real.pi) *
            (2 * (M ^ (r + 1) * (T₁ + T₂)) + 2 * (M ^ (r + 1) * T₂))) := by gcongr
      _ ≤ C_E * ((2 * Real.pi) * (4 * (M ^ (r + 1) * (T₁ + T₂)))) := by
            gcongr; nlinarith [show 0 ≤ M ^ (r + 1) from by positivity]
      _ = (8 * Real.pi * C_E) * M ^ (r + 1) * (T₁ + T₂) := by ring
      _ ≤ (8 * Real.pi * C_E) ^ (r + 1) * M ^ (r + 1) * (T₁ + T₂) := by gcongr
      _ = (8 * Real.pi * C_E * M) ^ (r + 1) * (T₁ + T₂) := by rw [← mul_pow]
      _ ≤ c₂ ^ (r + 1) * (T₁ + T₂) := by gcongr

/-- **Arak's CGAP compound Poisson concentration inequality** (T. V. Arak, *Theory Probab. Appl.*
26 (1982), 219--239; T. V. Arak and A. Yu. Zaitsev, *Trudy Mat. Inst. Steklov* 174 (1986),
3--214 / *Proc. Steklov Inst. Math.* 174 (1988), 1--222; F. Götze, Yu. S. Eliseeva, and
A. Yu. Zaitsev, *Theory Probab. Appl.* 62 (2018), 196--215), proved unconditionally under
standard Lean axioms: there exists an absolute constant $c_2 \ge 1$ such that for every rate
$\alpha > 0$, every Borel probability measure $W$ on $\mathbb{R}$, every scale $\tau \ge 0$, every
rank $r \in \mathbb{N}$, and every size bound $m \ge 1$ with $\beta_{r,m}(W, \tau) > 0$,
$$Q(e(\alpha W), \tau) \le c_2^{r+1} \left( \frac{1}{m \sqrt{\alpha \beta_{r,m}(W, \tau)}}
+ \frac{(r + 1)^{5r/2}}{(\alpha \beta_{r,m}(W, \tau))^{(r+1)/2}} \right).$$ -/
theorem arak_compoundPoisson_cgap_bound :
    ∃ c₂ : ℝ, 1 ≤ c₂ ∧
      ∀ (α : ℝ≥0), 0 < α → ∀ (W : Measure ℝ) [IsProbabilityMeasure W]
        {τ : ℝ}, 0 ≤ τ → ∀ (r : ℕ) {m : ℕ}, 0 < m →
        0 < arakBeta r m W τ →
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ ≤
          c₂ ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c₂, hc₂, h_one⟩ := arak_compoundPoisson_cgap_bound_one
  refine ⟨c₂, hc₂, ?_⟩
  have hpos : ∀ (α : ℝ≥0), 0 < α → ∀ (W : Measure ℝ) [IsProbabilityMeasure W]
      {τ : ℝ}, 0 < τ → ∀ (r : ℕ) {m : ℕ}, 0 < m → 0 < arakBeta r m W τ →
      concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ ≤
        c₂ ^ (r + 1) *
          (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * arakBeta r m W τ)) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
              (((α : ℝ) * arakBeta r m W τ) ^ (((r : ℝ) + 1) / 2))) := by
    intro α hα W _ τ hτ r m hm hβ
    let φ : ℝ →ₗ[ℝ] ℝ := LinearMap.mulLeft ℝ τ⁻¹
    have hφ_meas : Measurable (fun x : ℝ ↦ τ⁻¹ * x) := (continuous_const_mul τ⁻¹).measurable
    let W' : Measure ℝ := W.map (fun x ↦ τ⁻¹ * x)
    have hW'_prob : IsProbabilityMeasure W' :=
      (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
    have hβ' : arakBeta r m W' 1 = arakBeta r m W τ := arakBeta_map_mul_inv r W hτ
    have hβ'_pos : 0 < arakBeta r m W' 1 := hβ'.symm ▸ hβ
    have hφ_eq : (⇑φ : ℝ → ℝ) = fun x ↦ τ⁻¹ * x := rfl
    have hcp : (TauCeti.Probability.compoundPoissonMeasure α W).map (fun x ↦ τ⁻¹ * x) =
        TauCeti.Probability.compoundPoissonMeasure α W' := by
      rw [← hφ_eq]
      exact TauCeti.Probability.map_compoundPoissonMeasure α W φ.toAddMonoidHom
        (by change Measurable (fun x : ℝ ↦ τ⁻¹ * x); exact hφ_meas)
    have hconc : concFunc (TauCeti.Probability.compoundPoissonMeasure α W) τ =
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W') 1 := by
      have hsmul := concFunc_map_smul (TauCeti.Probability.compoundPoissonMeasure α W)
        (c := τ⁻¹) (inv_ne_zero hτ.ne') 1
      have hmap : (TauCeti.Probability.compoundPoissonMeasure α W).map (τ⁻¹ • ·) =
          TauCeti.Probability.compoundPoissonMeasure α W' := by
        simpa [smul_eq_mul] using hcp
      rw [hmap, abs_of_pos (inv_pos.mpr hτ), div_inv_eq_mul, one_mul] at hsmul
      exact hsmul.symm
    rw [hconc, ← hβ']
    exact h_one α hα W' r hm hβ'_pos
  intro α hα W _ τ hτ r m hm hβ
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · let τ_seq : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hτ_seq_pos : ∀ k : ℕ, 0 < τ_seq k := fun k ↦ by dsimp [τ_seq]; positivity
    have hτ_seq_lim : Filter.Tendsto τ_seq Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hβ_lim : Filter.Tendsto (fun k ↦ arakBeta r m W (τ_seq k)) Filter.atTop
        (nhds (arakBeta r m W 0)) :=
      (PaperLib.ProbabilityTheory.arakBeta_zero_le_liminf r hm W hτ_seq_pos hτ_seq_lim).2
    let R : ℝ → ℝ := fun b ↦
      c₂ ^ (r + 1) *
        (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * b)) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (((α : ℝ) * b) ^ (((r : ℝ) + 1) / 2)))
    have hR_cont : ContinuousAt R (arakBeta r m W 0) := by
      have hαβ0_ne : (α : ℝ) * arakBeta r m W 0 ≠ 0 :=
        mul_ne_zero (NNReal.coe_pos.mpr hα).ne' hβ.ne'
      have hαβ0_pos : 0 < (α : ℝ) * arakBeta r m W 0 := mul_pos (NNReal.coe_pos.mpr hα) hβ
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      refine ContinuousAt.mul continuousAt_const (ContinuousAt.add ?_ ?_)
      · refine ContinuousAt.div continuousAt_const ?_ ?_
        · exact ContinuousAt.mul continuousAt_const ((continuousAt_const.mul continuousAt_id).sqrt)
        · exact mul_ne_zero hm_ne (Real.sqrt_pos.mpr hαβ0_pos).ne'
      · refine ContinuousAt.div continuousAt_const ?_ ?_
        · exact (continuousAt_const.mul continuousAt_id).rpow continuousAt_const (Or.inl hαβ0_ne)
        · exact (Real.rpow_pos_of_pos hαβ0_pos _).ne'
    have hR_lim : Filter.Tendsto (fun k ↦ R (arakBeta r m W (τ_seq k))) Filter.atTop
        (nhds (R (arakBeta r m W 0))) :=
      hR_cont.tendsto.comp hβ_lim
    have hev_pos : ∀ᶠ k in Filter.atTop, 0 < arakBeta r m W (τ_seq k) :=
      hβ_lim.eventually (Ioi_mem_nhds hβ)
    have hev_le : ∀ᶠ k in Filter.atTop,
        concFunc (TauCeti.Probability.compoundPoissonMeasure α W) 0 ≤
          R (arakBeta r m W (τ_seq k)) := by
      filter_upwards [hev_pos] with k hk
      exact (concFunc_mono _ (hτ_seq_pos k).le).trans (hpos α hα W (hτ_seq_pos k) r hm hk)
    exact (ge_of_tendsto hR_lim hev_le).trans_eq (by dsimp [R])
  · exact hpos α hα W hτ_pos r hm hβ

/-- **Arak's unit-cube generalized arithmetic progression structural bound for one-dimensional
compound Poisson distributions** (T. V. Arak, *Theory Probab. Appl.* 25 (1981), 221--243;
T. V. Arak and A. Yu. Zaitsev, *Trudy Mat. Inst. Steklov* 174 (1986), 3--214 / *Proc. Steklov
Inst. Math.* 174 (1988), 1--222; F. Götze, Yu. S. Eliseeva, and A. Yu. Zaitsev, *Theory Probab.
Appl.* 62 (2018), 196--215), proved unconditionally under standard Lean axioms. -/
theorem arak_compoundPoisson_unitCube_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (α : ℝ≥0) (W : Measure ℝ) [IsProbabilityMeasure W] {δ : ℝ}, 0 ≤ δ →
        ∃ (r : ℕ) (g : Fin r → ℝ),
          1 ≤ r ∧
          (r : ℝ) ≤
            C * (|Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) δ)| + 1) ∧
          (α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ ≤
            C * (|Real.log (concFunc (TauCeti.Probability.compoundPoissonMeasure α W) δ)| + 1) ^ 3
    :=
  exists_unitCube_compoundPoisson_bound

end ArakCGAPProof

/-! ### 3. Companion Compound Poisson Corollaries (Standard Lean Axioms) -/

/-- Specialization of `arak_compoundPoisson_cgap_bound` to the companion compound Poisson
distribution $H^b = e(\frac{n b}{2} M^*)$ of a weight tuple $a \colon \mathrm{Fin}\,n \to
\mathbb{R}$ ($n \ge 1$, $b > 0$), absorbing the $1/2$ rate factor into
$c = \sqrt{2}\,c_2 \ge 1$ (proved unconditionally under standard Lean axioms). -/
theorem concFunc_companionInfDivLaw_le_arakBeta :
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℝ) (b : ℝ≥0), 0 < b →
        ∀ {δ : ℝ}, 0 ≤ δ → ∀ (r : ℕ) {m : ℕ}, 0 < m →
        0 < arakBeta r m (symmSpectralMeasure a) δ →
        concFunc (companionInfDivLaw a b) δ ≤
          c ^ (r + 1) *
            (1 / ((m : ℝ) *
                Real.sqrt ((n : ℝ) * (b : ℝ) * arakBeta r m (symmSpectralMeasure a) δ)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((n : ℝ) * (b : ℝ) * arakBeta r m (symmSpectralMeasure a) δ) ^
                  (((r : ℝ) + 1) / 2))) := by
  obtain ⟨c₂, hc₂, harak⟩ := arak_compoundPoisson_cgap_bound
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨Real.sqrt 2 * c₂, one_le_mul_of_one_le_of_one_le hsqrt2_ge hc₂, ?_⟩
  intro n hn a b hb δ hδ r m hm hβ
  let W : Measure ℝ := symmSpectralMeasure a
  have : IsProbabilityMeasure W := isProbabilityMeasure_symmSpectralMeasure hn a
  let α : ℝ≥0 := ((n : ℝ≥0) * b) / 2
  have _hn_nnreal : (0 : ℝ≥0) < (n : ℝ≥0) := Nat.cast_pos.mpr hn
  have hα : 0 < α := by positivity
  have hcomp : companionInfDivLaw a b = TauCeti.Probability.compoundPoissonMeasure α W := by
    rw [companionInfDivLaw_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne')]
  rw [hcomp]
  set B : ℝ := (n : ℝ) * (b : ℝ) * arakBeta r m W δ
  have _hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have _hb_pos : (0 : ℝ) < (b : ℝ) := hb
  have hB_pos : 0 < B := by positivity
  have hαB : (α : ℝ) * arakBeta r m W δ = B / 2 := by
    change (((((n : ℝ≥0) * b) / 2 : ℝ≥0) : ℝ)) * arakBeta r m W δ = B / 2
    push_cast
    ring
  have hbound := harak α hα W hδ r hm hβ
  rw [hαB] at hbound
  have hsqrt_pow : Real.sqrt 2 ≤ (Real.sqrt 2) ^ (r + 1) := by
    simpa using pow_le_pow_right₀ hsqrt2_ge (Nat.succ_pos r)
  have hterm1 : 1 / ((m : ℝ) * Real.sqrt (B / 2)) ≤
      (Real.sqrt 2) ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt B)) := by
    rw [Real.sqrt_div hB_pos.le 2]
    have _hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have _hsqrtB_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB_pos
    have _hsqrt2_pos : 0 < Real.sqrt 2 := by positivity
    have heq : 1 / ((m : ℝ) * (Real.sqrt B / Real.sqrt 2)) =
        Real.sqrt 2 * (1 / ((m : ℝ) * Real.sqrt B)) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hsqrt_pow (by positivity)
  have hrpow2 : (2 : ℝ) ^ (((r : ℝ) + 1) / 2) = (Real.sqrt 2) ^ (r + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    congr 1
    push_cast
    ring
  have hterm2 : ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((B / 2) ^ (((r : ℝ) + 1) / 2)) =
      (Real.sqrt 2) ^ (r + 1) *
        (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2))) := by
    rw [Real.div_rpow hB_pos.le zero_le_two, hrpow2]
    have _hpow_pos : 0 < (Real.sqrt 2) ^ (r + 1) := by positivity
    have _hBrpow_pos : 0 < B ^ (((r : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hB_pos _
    field_simp
  refine hbound.trans ?_
  have hsum :
      1 / ((m : ℝ) * Real.sqrt (B / 2)) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((B / 2) ^ (((r : ℝ) + 1) / 2)) ≤
        (Real.sqrt 2) ^ (r + 1) *
          (1 / ((m : ℝ) * Real.sqrt B) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2))) := by
    rw [mul_add, ← hterm2]
    exact add_le_add_left hterm1 _
  have hc₂_nonneg : 0 ≤ c₂ ^ (r + 1) := by positivity
  calc
    c₂ ^ (r + 1) *
        (1 / ((m : ℝ) * Real.sqrt (B / 2)) +
          ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((B / 2) ^ (((r : ℝ) + 1) / 2)))
      ≤ c₂ ^ (r + 1) * ((Real.sqrt 2) ^ (r + 1) *
          (1 / ((m : ℝ) * Real.sqrt B) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2)))) :=
      mul_le_mul_of_nonneg_left hsum hc₂_nonneg
    _ = (Real.sqrt 2 * c₂) ^ (r + 1) *
          (1 / ((m : ℝ) * Real.sqrt B) +
            ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / (B ^ (((r : ℝ) + 1) / 2))) := by
      rw [mul_pow]
      ring

/-- Specialization of `arak_compoundPoisson_unitCube_bound` to the companion compound Poisson
distribution $H^b = e(\frac{n b}{2} M^*)$ of $a \colon \mathrm{Fin}\,n \to \mathbb{R}$ ($n \ge 1$),
expressing the exterior spectral measure directly as the number of weights $a_k$ outside the
closed $\delta$-neighborhood of the unit-cube progression (proved under standard Lean axioms). -/
theorem exists_unitCube_companionInfDivLaw_bound :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {n : ℕ}, 0 < n → ∀ (a : Fin n → ℝ) (b : ℝ≥0) {δ : ℝ}, 0 ≤ δ →
        ∃ (r : ℕ) (g : Fin r → ℝ),
          1 ≤ r ∧
          (r : ℝ) ≤ C * (|Real.log (concFunc (companionInfDivLaw a b) δ)| + 1) ∧
          (b : ℝ) *
              ({k : Fin n | a k ∉ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) ≤
            2 * C * (|Real.log (concFunc (companionInfDivLaw a b) δ)| + 1) ^ 3 := by
  obtain ⟨C, hC, harak⟩ := arak_compoundPoisson_unitCube_bound
  refine ⟨C, hC, ?_⟩
  intro n hn a b δ hδ
  let W : Measure ℝ := symmSpectralMeasure a
  have : IsProbabilityMeasure W := isProbabilityMeasure_symmSpectralMeasure hn a
  let α : ℝ≥0 := ((n : ℝ≥0) * b) / 2
  have hcomp : companionInfDivLaw a b = TauCeti.Probability.compoundPoissonMeasure α W := by
    rw [companionInfDivLaw_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne')]
  obtain ⟨r, g, hr1, hr_le, htail⟩ := harak α W hδ
  refine ⟨r, g, hr1, ?_, ?_⟩
  · simpa [hcomp] using hr_le
  · rw [← hcomp] at htail
    have hmeas : MeasurableSet (closedNhbd (SymmGAP.unitCube g).image δ) :=
      measurableSet_closedNhbd_of_finite (SymmGAP.unitCube g).finite_image δ
    have hsymm : ∀ x : ℝ, -x ∈ closedNhbd (SymmGAP.unitCube g).image δ ↔
        x ∈ closedNhbd (SymmGAP.unitCube g).image δ :=
      neg_mem_closedNhbd_iff (fun _ hy ↦ (SymmGAP.unitCube g).neg_mem_image hy) δ
    have hcompl := symmSpectralMeasure_real_compl_of_symm hn a hmeas hsymm
    have hlhs : (α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ =
        ((b : ℝ) / 2) *
          ({k : Fin n | a k ∉ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) := by
      calc
        (α : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ
          = ((b : ℝ) / 2) * ((n : ℝ) * W.real (closedNhbd (SymmGAP.unitCube g).image δ)ᶜ) := by
            change (((((n : ℝ≥0) * b) / 2 : ℝ≥0) : ℝ)) * _ = _
            push_cast
            ring
        _ = ((b : ℝ) / 2) *
              ({k : Fin n | a k ∉ closedNhbd (SymmGAP.unitCube g).image δ}.ncard : ℝ) := by
            rw [hcompl]
    rw [hlhs] at htail
    linarith

/-! ### 4. Hypothesis-Sharpness Witnesses (Standard Lean Axioms) -/

section Sharpness

/-- For the degenerate jump measure $\delta_0$, every rank $r \in \mathbb{N}$, every $m \ge 1$,
and every $\tau \ge 0$, the Arak functional $\beta_{r,m}(\delta_0, \tau)$ vanishes because
$\{0\} \in \mathcal{K}_{r,m}$ and $0 \in [\{0\}]_\tau$. -/
theorem arakBeta_dirac_zero (r : ℕ) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ) :
    arakBeta r m (Measure.dirac (0 : ℝ)) τ = 0 := by
  refine le_antisymm ?_ (arakBeta_nonneg r m (Measure.dirac (0 : ℝ)) τ)
  refine (arakBeta_le_of_isCGAP (isCGAP_singleton_zero r hm)
    (Measure.dirac (0 : ℝ)) τ).trans ?_
  rw [closedNhbd_zero_singleton, measureReal_def,
    Measure.dirac_apply' _ measurableSet_Icc.compl]
  have h0 : (0 : ℝ) ∉ (Set.Icc (-τ) τ)ᶜ := by simp [hτ]
  simp [h0]

/-- Sharpness of the positivity hypothesis $0 < \beta_{r,m}(W, \tau)$ in
`arak_compoundPoisson_cgap_bound`: for $W = \delta_0$, $\beta_{r,m}(\delta_0, \tau) = 0$ while
$Q(e(\alpha \delta_0), \tau) = 1$ for every rate $\alpha \ge 0$, so the concentration function
experiences zero decay as $\alpha \to \infty$. -/
theorem arakBeta_dirac_zero_and_concFunc_eq_one (r : ℕ) {m : ℕ} (hm : 0 < m)
    (α : ℝ≥0) {τ : ℝ} (hτ : 0 ≤ τ) :
    arakBeta r m (Measure.dirac (0 : ℝ)) τ = 0 ∧
      concFunc (TauCeti.Probability.compoundPoissonMeasure α (Measure.dirac (0 : ℝ))) τ = 1 :=
  ⟨arakBeta_dirac_zero r hm hτ, concFunc_compoundPoisson_dirac_zero α hτ⟩

/-- Quantitative totalization-free sharpness of $0 < \beta_{r,m}(W, \tau)$: for every constant
$c_2 \ge 1$, rank $r \in \mathbb{N}$, size bound $m \ge 1$, scale $\tau \ge 0$, and strictly
positive proxy $\beta_0 > 0$, there exists a strictly positive Poisson rate $\alpha > 0$ at which
$W = \delta_0$ satisfies $\beta_{r,m}(W, \tau) = 0$ and strictly violates Arak's decay bound
evaluated at $\beta_0$ (with all denominators strictly positive). -/
theorem exists_rate_not_concFunc_compoundPoisson_le_of_arakBeta_zero
    {c₂ : ℝ} (hc₂ : 1 ≤ c₂) (r : ℕ) {m : ℕ} (hm : 0 < m) {τ : ℝ} (hτ : 0 ≤ τ)
    {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    ∃ α : ℝ≥0, 0 < α ∧
      arakBeta r m (Measure.dirac (0 : ℝ)) τ = 0 ∧
      ¬ (concFunc (TauCeti.Probability.compoundPoissonMeasure α (Measure.dirac (0 : ℝ))) τ ≤
          c₂ ^ (r + 1) *
            (1 / ((m : ℝ) * Real.sqrt ((α : ℝ) * β₀)) +
              ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) /
                (((α : ℝ) * β₀) ^ (((r : ℝ) + 1) / 2)))) := by
  let K : ℝ := c₂ ^ (r + 1) * ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2)
  have h1r : 1 ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hrpow_ge_one : 1 ≤ ((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) :=
    Real.one_le_rpow h1r (by positivity)
  have hc₂_pow_ge_one : 1 ≤ c₂ ^ (r + 1) := one_le_pow₀ hc₂
  have hK_ge_one : 1 ≤ K := one_le_mul_of_one_le_of_one_le hc₂_pow_ge_one hrpow_ge_one
  have hc₂_le_K : c₂ ^ (r + 1) ≤ K := le_mul_of_one_le_right (by positivity) hrpow_ge_one
  let A : ℝ := ((3 * K) ^ 2 + 1) / β₀
  have hA_pos : 0 < A := by positivity
  refine ⟨Real.toNNReal A, Real.toNNReal_pos.mpr hA_pos, arakBeta_dirac_zero r hm hτ, ?_⟩
  rw [concFunc_compoundPoisson_dirac_zero _ hτ, Real.coe_toNNReal A hA_pos.le]
  have hAβ : A * β₀ = (3 * K) ^ 2 + 1 := div_mul_cancel₀ _ hβ₀.ne'
  have h3K_pos : 0 < 3 * K := by linarith
  have hsqrt_gt : 3 * K < Real.sqrt (A * β₀) := by
    rw [← Real.sqrt_sq h3K_pos.le, hAβ]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
  have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hdenom1_gt : 3 * K < (m : ℝ) * Real.sqrt (A * β₀) :=
    lt_of_lt_of_le hsqrt_gt (le_mul_of_one_le_left (by positivity) hm_ge_one)
  have hpart1 : c₂ ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt (A * β₀))) ≤ 1 / 3 := by
    calc
      c₂ ^ (r + 1) * (1 / ((m : ℝ) * Real.sqrt (A * β₀)))
        ≤ K * (1 / (3 * K)) := by
          refine mul_le_mul hc₂_le_K ?_ (by positivity) (by positivity)
          exact one_div_le_one_div_of_le h3K_pos hdenom1_gt.le
      _ = 1 / 3 := by field_simp [h3K_pos.ne']
  have hAβ_ge_one : 1 ≤ A * β₀ := by
    rw [hAβ]
    nlinarith
  have hrpow_ge_sqrt : Real.sqrt (A * β₀) ≤ (A * β₀) ^ (((r : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hAβ_ge_one (by linarith)
  have hdenom2_gt : 3 * K < (A * β₀) ^ (((r : ℝ) + 1) / 2) :=
    hsqrt_gt.trans_le hrpow_ge_sqrt
  have hpart2 :
      c₂ ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((A * β₀) ^ (((r : ℝ) + 1) / 2))) ≤
        1 / 3 := by
    calc
      c₂ ^ (r + 1) * (((r : ℝ) + 1) ^ ((5 * (r : ℝ)) / 2) / ((A * β₀) ^ (((r : ℝ) + 1) / 2)))
        = K * (1 / ((A * β₀) ^ (((r : ℝ) + 1) / 2))) := by ring
      _ ≤ K * (1 / (3 * K)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact one_div_le_one_div_of_le h3K_pos hdenom2_gt.le
      _ = 1 / 3 := by field_simp [h3K_pos.ne']
  rw [mul_add]
  linarith

end Sharpness

end ProbabilityTheory

end
