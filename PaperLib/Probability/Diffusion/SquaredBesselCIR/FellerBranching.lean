module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoProcess
public import PaperLib.Probability.Diffusion.Generator
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerIto
import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerItoFormula
import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerLipschitzSDE
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.Process.ContinuousAE

/-!
# Strong SDE Theory for Feller Branching and Squared Bessel / CIR Diffusions

Strong stochastic differential equation theory for the one-dimensional Feller branching /
Cox–Ingersoll–Ross (CIR) / squared Bessel equation
$$\mathrm{d}X_t = (b X_t + c)\,\mathrm{d}t + \sqrt{2 a \max(X_t, 0)}\,\mathrm{d}W_t$$
under standard Lean axioms: `ProbabilityTheory.IsFellerBranchingSDE`,
`ProbabilityTheory.isFellerBranchingSDE_iff`, Yamada–Watanabe pathwise uniqueness
(`ProbabilityTheory.indistinguishable_of_isFellerBranchingSDE`), strong existence
(`ProbabilityTheory.exists_isFellerBranchingSDE`,
`ProbabilityTheory.exists_isFellerBranchingSDE_const`), nonnegativity preservation
(`ProbabilityTheory.IsFellerBranchingSDE.ae_nonneg`) and sharpness for $c < 0$
(`ProbabilityTheory.not_ae_nonneg_of_neg_drift`), the diffusion-generator martingale-problem
identity (`ProbabilityTheory.IsFellerBranchingSDE.setIntegral_diffusionGenerator`), and the
zero-drift shift equivalence (`ProbabilityTheory.isFellerBranchingSDE_add_linear_drift_iff`).
-/

public section
noncomputable section
open Filter Finset MeasureTheory Set TauCeti TauCeti.Probability Topology
open scoped NNReal ENNReal Topology
namespace ProbabilityTheory
/-! ### 1. Analytic, Gronwall, and measure-theoretic helpers -/
section AnalyticHelpers
private lemma integral_gronwall_of_continuousOn {g : ℝ → ℝ} {T A B : ℝ}
    (hB : 0 ≤ B) (hcont : ContinuousOn g (Icc 0 T))
    (hineq : ∀ t ∈ Icc 0 T, g t ≤ A + B * ∫ u in (0 : ℝ)..t, g u) :
    ∀ t ∈ Icc 0 T, g t ≤ A * Real.exp (B * t) := by
  intro t ht; have hT : 0 ≤ T := ht.1.trans ht.2
  set H : ℝ → ℝ := fun s ↦ Real.exp (-B * s) * (A + B * ∫ u in (0 : ℝ)..s, g u)
  have hH_cont : ContinuousOn H (Icc 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (continuousOn_const.add (continuousOn_const.mul
        ((intervalIntegral.continuousOn_primitive_interval
          (hcont.integrableOn_Icc.mono_set (by rw [Set.uIcc_of_le hT]))).mono
          (by rw [Set.uIcc_of_le hT]))))
  have hderiv : ∀ s ∈ Ioo 0 T, HasDerivAt H
      (B * Real.exp (-B * s) * (g s - (A + B * ∫ u in (0 : ℝ)..s, g u))) s := fun s hs ↦ by
    have hgi := intervalIntegral.integral_hasDerivAt_right (hcont.mono (by
        rw [Set.uIcc_of_le hs.1.le]; exact Icc_subset_Icc_right hs.2.le)).intervalIntegrable
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
        (hcont.aestronglyMeasurable measurableSet_Icc) (Icc_mem_nhds hs.1 hs.2))
      (hcont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    convert (by simpa using ((hasDerivAt_id s).const_mul (-B)).exp :
      HasDerivAt (fun r ↦ Real.exp (-B * r)) (Real.exp (-B * s) * (-B)) s).mul
      ((hgi.const_mul B).const_add A) using 1; ring
  have hanti : AntitoneOn H (Icc 0 T) := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hH_cont
    (fun s hs ↦ by
      rw [interior_Icc] at hs; exact (hderiv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hderiv s hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (hineq s ⟨hs.1.le, hs.2.le⟩)))
  have hHt : H t ≤ A := by have := hanti ⟨le_rfl, hT⟩ ht ht.1; simpa [H] using this
  have h := mul_le_mul_of_nonneg_left hHt (Real.exp_pos (B * t)).le
  have h1 : Real.exp (B * t) * H t = A + B * ∫ u in (0 : ℝ)..t, g u := by
    dsimp only [H]; rw [← mul_assoc, ← Real.exp_add]; simp
  linarith [hineq t ht]
private lemma contDiff_two_of_double_integral {g : ℝ → ℝ} (hg : Continuous g) :
    deriv (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ u in (0 : ℝ)..y, g u) = (fun x ↦ ∫ u in (0 : ℝ)..x, g u) ∧
    deriv (fun x ↦ ∫ u in (0 : ℝ)..x, g u) = g ∧
    ContDiff ℝ 2 (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ u in (0 : ℝ)..y, g u) := by
  have h1 : ∀ x, HasDerivAt (fun t ↦ ∫ u in (0 : ℝ)..t, g u) (g x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x)
      (hg.stronglyMeasurableAtFilter volume (𝓝 x)) hg.continuousAt
  have hd1 : deriv (fun t ↦ ∫ u in (0 : ℝ)..t, g u) = g := funext fun x ↦ (h1 x).deriv
  have hc1 : Continuous fun t ↦ ∫ u in (0 : ℝ)..t, g u :=
    continuous_iff_continuousAt.mpr fun x ↦ (h1 x).continuousAt
  have h0 : ∀ x, HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..t, ∫ u in (0 : ℝ)..y, g u)
      (∫ u in (0 : ℝ)..x, g u) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable 0 x)
      (hc1.stronglyMeasurableAtFilter volume (𝓝 x)) hc1.continuousAt
  have hd0 : deriv (fun t ↦ ∫ y in (0 : ℝ)..t, ∫ u in (0 : ℝ)..y, g u) =
      fun x ↦ ∫ u in (0 : ℝ)..x, g u := funext fun x ↦ (h0 x).deriv
  refine ⟨hd0, hd1, ?_⟩
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (h0 x).differentiableAt, by simp, ?_⟩
  rw [hd0, show ((1 : ℕ) : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
    contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (h1 x).differentiableAt, by simp, ?_⟩
  rw [hd1, Nat.cast_zero, contDiff_zero]; exact hg
private lemma sq_sqrt_sub_sqrt_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (Real.sqrt u - Real.sqrt v) ^ 2 ≤ |u - v| := by
  wlog hvu : v ≤ u generalizing u v
  · rw [show (Real.sqrt u - Real.sqrt v) ^ 2 = (Real.sqrt v - Real.sqrt u) ^ 2 by ring,
      abs_sub_comm]; exact this hv hu (le_of_not_ge hvu)
  have hprod : (Real.sqrt u - Real.sqrt v) * (Real.sqrt u + Real.sqrt v) = u - v := by
    nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv]
  rw [sq, abs_of_nonneg (sub_nonneg.mpr hvu), ← hprod]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg v])
    (sub_nonneg.mpr (Real.sqrt_le_sqrt hvu))
private lemma abs_max_zero_sub_le (x y : ℝ) : |max x 0 - max y 0| ≤ |x - y| := by
  rw [abs_le]; constructor <;> rcases le_total x 0 with hx | hx <;>
    rcases le_total y 0 with hy | hy <;>
    simp only [max_eq_right, max_eq_left, hx, hy, sub_self, sub_zero, zero_sub] <;>
    linarith [le_abs_self (x - y), neg_le_abs (x - y)]
private lemma sq_sqrt_max_add_sub_le {a ε₁ ε₂ : ℝ} (ha : 0 ≤ a) (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂)
    (x y : ℝ) :
    (Real.sqrt (2 * a * max x 0 + ε₁) - Real.sqrt (2 * a * max y 0 + ε₂)) ^ 2 ≤
      2 * a * |x - y| + (ε₁ + ε₂) := by
  have h1 := sq_sqrt_sub_sqrt_le (u := 2 * a * max x 0 + ε₁) (v := 2 * a * max y 0 + ε₂)
    (by positivity) (by positivity)
  rw [show (2 * a * max x 0 + ε₁) - (2 * a * max y 0 + ε₂) =
      2 * a * (max x 0 - max y 0) + (ε₁ - ε₂) by ring] at h1
  have h2 : |2 * a * (max x 0 - max y 0)| ≤ 2 * a * |x - y| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
    exact mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) (by positivity)
  exact h1.trans ((abs_add_le _ _).trans (add_le_add h2
    ((abs_sub _ _).trans (by rw [abs_of_nonneg hε₁, abs_of_nonneg hε₂]))))
private lemma ennreal_le_half_pow_add_sq (k : ℕ) (x : ℝ≥0∞) :
    x ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) + ENNReal.ofReal ((2 : ℝ) ^ k) * x ^ 2 := by
  induction x using ENNReal.recTopCoe with
  | top =>
    rw [ENNReal.top_pow (by norm_num : 2 ≠ 0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', add_top]
  | coe a =>
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow a.coe_nonneg,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hinv : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    rcases le_total (a : ℝ) ((1 / 2 : ℝ) ^ k) with h | h
    · linarith [mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k) (sq_nonneg (a : ℝ))]
    · nlinarith [mul_le_mul_of_nonneg_left h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k),
        NNReal.coe_nonneg a, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
private lemma add_sq_le_two_ennreal (u v : ℝ≥0∞) : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  induction u using ENNReal.recTopCoe with
  | top => simp
  | coe u =>
    induction v using ENNReal.recTopCoe with
    | top => simp
    | coe v =>
      rw [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
        ← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe]; push_cast; nlinarith [sq_nonneg ((u : ℝ) - v)]
private lemma sum_range_sq_le_weighted_ennreal (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ range n, a i) ^ 2 ≤ ∑ i ∈ range n, (2 : ℝ≥0∞) ^ (i + 1) * a i ^ 2 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    calc (∑ i ∈ range n, a (i + 1) + a 0) ^ 2
        ≤ 2 * (a 0 ^ 2 + (∑ i ∈ range n, a (i + 1)) ^ 2) := by
          rw [add_comm]; exact add_sq_le_two_ennreal _ _
      _ ≤ 2 * (a 0 ^ 2 + ∑ i ∈ range n, (2 : ℝ≥0∞) ^ (i + 1) * a (i + 1) ^ 2) := by
          gcongr; exact ih (fun i ↦ a (i + 1))
      _ = _ := by
          rw [mul_add, Finset.mul_sum, add_comm]; congr 1
          · exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']
          · simp
private lemma tendstoUniformlyOn_of_geometric_diff {f : ℕ → ℝ≥0 → ℝ} {S : Set ℝ≥0} {M : ℕ}
    (hdiff : ∀ m ≥ M, ∀ t ∈ S, |f (m + 1) t - f m t| ≤ (1 / 2 : ℝ) ^ m) :
    TendstoUniformlyOn f
      (fun t ↦ EReal.toReal (Filter.limsup (fun k ↦ (f k t : EReal)) atTop)) atTop S := by
  have hu : ∀ t ∈ S, ∀ n : ℕ, dist (f (M + n) t) (f (M + (n + 1)) t) ≤
      (2 * (1 / 2 : ℝ) ^ M) / 2 / 2 ^ n := fun t ht n ↦ by
    rw [Real.dist_eq, abs_sub_comm, ← Nat.add_assoc]
    exact (hdiff (M + n) (Nat.le_add_right M n) t ht).trans_eq (by
      rw [pow_add, one_div_pow]; field_simp; rw [← mul_pow]; norm_num)
  have htwo_lim : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp (htwo_lim.eventually (eventually_lt_nhds hε))
  refine eventually_atTop.mpr ⟨max M K, fun k hk t ht ↦ ?_⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hu t ht))
  have hL' : Tendsto (fun n ↦ f n t) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat M).mp (by simpa only [Nat.add_comm] using hL)
  have hLe : Tendsto (fun n ↦ (f n t : EReal)) atTop (𝓝 (L : EReal)) :=
    ((EReal.continuous_coe_iff.mpr continuous_id).tendsto L).comp hL'
  rw [hLe.limsup_eq, EReal.toReal_coe, dist_comm]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ((le_max_left M K).trans hk)
  exact ((dist_le_of_le_geometric_two_of_tendsto (hu t ht) hL d).trans_eq (by
    rw [pow_add, one_div_pow]; field_simp; rw [← mul_pow]; norm_num)).trans_lt
      (hK (M + d) ((le_max_right M K).trans hk))
private lemma tendsto_rat_approx (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1)) atTop (𝓝 t) := by
  rw [← NNReal.tendsto_coe, ← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) (.of_forall fun n ↦ ?_)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Real.norm_eq_abs, show (((⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ≥0) / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) =
    (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) by simp, abs_le]
  have hup := (div_le_iff₀ hn).mpr (Nat.floor_le (a := (t : ℝ) * ((n : ℝ) + 1)) (by positivity))
  have hlo : (t : ℝ) - 1 / ((n : ℝ) + 1) ≤ (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1) := by
    rw [le_div_iff₀ hn, sub_mul, div_mul_cancel₀ _ hn.ne']
    linarith [Nat.lt_floor_add_one ((t : ℝ) * ((n : ℝ) + 1))]
  constructor <;> linarith [div_nonneg zero_le_one hn.le]
private lemma indist_of_forall_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (hXc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hYc : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω)) (heq : ∀ t : ℝ≥0, X t =ᵐ[P] Y t) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω := by
  filter_upwards [hXc, hYc, ae_all_iff.mpr fun p : ℕ × ℕ ↦ heq ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1))]
    with ω hcX hcY hq t
  exact tendsto_nhds_unique ((hcX.tendsto t).comp (tendsto_rat_approx t))
    (((hcY.tendsto t).comp (tendsto_rat_approx t)).congr
      fun n ↦ (hq (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊, n)).symm)
private lemma runningSupNorm_sub_le {Ω : Type*} (X Y : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    runningSupNorm (X - Y) T ω ≤ runningSupNorm X T ω + runningSupNorm Y T ω := by
  rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ eNorm_sub_le.trans (add_le_add ?_ ?_)
  · rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
  · rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
private lemma bi_sub {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {H₁ H₂ : ℝ≥0 → Ω → ℝ} (h1 : BrownianIntegrable ℱ P H₁) (h2 : BrownianIntegrable ℱ P H₂) :
    BrownianIntegrable ℱ P (fun t ω ↦ H₁ t ω - H₂ t ω) :=
  ⟨h1.isStronglyPredictable.sub h2.isStronglyPredictable, fun r ↦ by
    change MemLp (Function.uncurry H₁ - Function.uncurry H₂) 2 _
    exact (h1.memLp r).sub (h2.memLp r)⟩
private lemma abs_le_runningSupNorm_toReal {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω}
    (hc : Continuous (fun t ↦ X t ω)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T : ℝ)) :
    |X t.toNNReal ω| ≤ (runningSupNorm X T ω).toReal := by
  rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (runningSupNorm_ne_top_of_continuous (T := T) hc),
    ← Real.eNorm_eq_ofReal_abs]
  exact le_runningSupNorm_of_continuous hc
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1]; exact ht.2)
private lemma integrable_runningSupNorm_toReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X μ σ) (T : ℝ≥0) :
    Integrable (fun ω ↦ (runningSupNorm X T ω).toReal) P := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hne : (1 : ℝ≥0∞) + ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, (hX.lintegral_sq_runningSupNorm_lt_top T).ne⟩
  refine integrable_toReal_of_lintegral_ne_top
    ((measurable_runningSupNorm hX.isStronglyPredictable_X.stronglyAdapted T).mono
      (ℱ.le T) le_rfl).aemeasurable (ne_top_of_le_ne_top hne ?_)
  rw [← mul_one (1 : ℝ≥0∞), ← measure_univ (μ := P), ← lintegral_const,
    ← lintegral_add_left measurable_const]
  exact lintegral_mono fun ω ↦ by simpa using ennreal_le_half_pow_add_sq 0 (runningSupNorm X T ω)
private lemma continuousOn_integral_comp_itoProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {X μ σ : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X μ σ) {g : ℝ → ℝ} (hg_cont : Continuous g)
    {C : ℝ} (hC : 0 ≤ C) (hg_lin : ∀ x, |g x| ≤ C * (1 + |x|)) (T : ℝ≥0) :
    ContinuousOn (fun t : ℝ ↦ ∫ ω, g (X t.toNNReal ω) ∂P) (Icc 0 (T : ℝ)) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure; intro _ _
  refine continuousWithinAt_of_dominated
    (bound := fun ω ↦ C * (1 + (runningSupNorm X T ω).toReal))
    (eventually_of_mem self_mem_nhdsWithin fun t _ ↦ (hg_cont.comp_stronglyMeasurable
      ((hX.isStronglyPredictable_X.stronglyAdapted t.toNNReal).mono (ℱ.le _))).aestronglyMeasurable)
    (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ hX.ae_continuous_X.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs]; exact (hg_lin _).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (abs_le_runningSupNorm_toReal hω ht) 1) hC))
    (((integrable_const (1 : ℝ)).add (integrable_runningSupNorm_toReal hX T)).const_mul C)
    (hX.ae_continuous_X.mono fun ω hω ↦
      (hg_cont.comp (hω.comp continuous_real_toNNReal)).continuousWithinAt)
end AnalyticHelpers
/-! ### 2. Yamada–Watanabe $C^2$ smoothings of $|\cdot|$ -/
section YamadaWatanabeSmoothings
private def ywA (k : ℕ) : ℝ := Real.exp (-((3 * (k : ℝ) + 2)))
private def ywB (k : ℕ) : ℝ := Real.exp (-(k : ℝ))
private def ywBump (k : ℕ) (u : ℝ) : ℝ :=
  min 1 (min (max 0 ((u - ywA k) / ywA k)) (max 0 ((ywB k - u) / (ywB k / 2))))
private def ywUnnorm (k : ℕ) (u : ℝ) : ℝ := ywBump k u / max u (ywA k)
private def ywNorm (k : ℕ) : ℝ := ∫ u in ywA k..ywB k, ywUnnorm k u
private def ywRho (k : ℕ) (x : ℝ) : ℝ := ywUnnorm k |x| / ywNorm k
private def ywPhi (k : ℕ) (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, ywRho k u
private def ywPsi (k : ℕ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, ywPhi k y
private lemma ywA_pos (k : ℕ) : 0 < ywA k := Real.exp_pos _
private lemma ywB_pos (k : ℕ) : 0 < ywB k := Real.exp_pos _
private lemma four_lt_exp_two : (4 : ℝ) < Real.exp 2 := by
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_one_gt_d9]
private lemma two_mul_ywA_lt_ywB_div_two (k : ℕ) : 2 * ywA k < ywB k / 2 := by
  have h1 : 4 * ywA k < ywB k := by
    dsimp only [ywA, ywB]
    calc 4 * Real.exp (-(3 * (k : ℝ) + 2))
        < Real.exp 2 * Real.exp (-(3 * (k : ℝ) + 2)) :=
          mul_lt_mul_of_pos_right four_lt_exp_two (Real.exp_pos _)
      _ = Real.exp (-(3 * (k : ℝ))) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  linarith
private lemma ywBump_bounds (k : ℕ) (u : ℝ) : 0 ≤ ywBump k u ∧ ywBump k u ≤ 1 :=
  ⟨le_min zero_le_one (le_min (le_max_left _ _) (le_max_left _ _)), min_le_left _ _⟩
private lemma ywBump_zero_of_le (k : ℕ) {u : ℝ} (hu : u ≤ ywA k) : ywBump k u = 0 := by
  dsimp only [ywBump]
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (ywA_pos k).le),
    min_eq_left (le_max_left _ _), min_eq_right zero_le_one]
private lemma ywBump_zero_of_ge (k : ℕ) {u : ℝ} (hu : ywB k ≤ u) : ywBump k u = 0 := by
  dsimp only [ywBump]
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (by linarith [ywB_pos k])),
    min_eq_right (le_max_left _ _), min_eq_right zero_le_one]
private lemma continuous_ywUnnorm (k : ℕ) : Continuous (ywUnnorm k) :=
  (by unfold ywBump; fun_prop : Continuous (ywBump k)).div (by fun_prop)
    fun u ↦ ((ywA_pos k).trans_le (le_max_right u (ywA k))).ne'
private lemma ywNorm_ge (k : ℕ) : 2 * (k : ℝ) ≤ ywNorm k := by
  have ha := ywA_pos k; have hb := ywB_pos k
  have hmid := two_mul_ywA_lt_ywB_div_two k; have hc := continuous_ywUnnorm k
  have hnn : ∀ u, 0 ≤ ywUnnorm k u := fun u ↦
    div_nonneg (ywBump_bounds k u).1 (ha.le.trans (le_max_right _ _))
  have hsplit : ywNorm k = (∫ u in ywA k..(2 * ywA k), ywUnnorm k u) +
      (∫ u in (2 * ywA k)..(ywB k / 2), ywUnnorm k u) +
      (∫ u in (ywB k / 2)..ywB k, ywUnnorm k u) := by
    dsimp only [ywNorm]
    rw [intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _), intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have hnn1 : 0 ≤ ∫ u in ywA k..(2 * ywA k), ywUnnorm k u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hnn u
  have hnn3 : 0 ≤ ∫ u in (ywB k / 2)..ywB k, ywUnnorm k u :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ ↦ hnn u
  have hinv_eq : ∫ u in (2 * ywA k)..(ywB k / 2), ywUnnorm k u =
      Real.log ((ywB k / 2) / (2 * ywA k)) := by
    rw [← integral_inv_of_pos (by positivity) (by positivity)]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_; rw [Set.uIcc_of_le hmid.le] at hu
    rw [ywUnnorm, ywBump, min_eq_left (le_min
        (((one_le_div ha).mpr (by linarith [hu.1])).trans (le_max_right _ _))
        (((one_le_div (by linarith)).mpr (by linarith [hu.2])).trans (le_max_right _ _))),
      max_eq_left (by linarith [hu.1]), one_div]
  have hratio : Real.exp (2 * (k : ℝ)) ≤ (ywB k / 2) / (2 * ywA k) := by
    have hsimp : (ywB k / 2) / (2 * ywA k) = Real.exp (2 * (k : ℝ) + 2) / 4 := by
      dsimp only [ywA, ywB]; rw [show Real.exp (-(k : ℝ)) / 2 / (2 * Real.exp (-(3 * (k : ℝ) + 2)))
        = (Real.exp (-(k : ℝ)) / Real.exp (-(3 * (k : ℝ) + 2))) / 4 by ring, ← Real.exp_sub]
      ring_nf
    rw [hsimp, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), Real.exp_add]
    nlinarith [Real.exp_pos (2 * (k : ℝ)), four_lt_exp_two]
  linarith [(Real.log_exp _).symm.trans_le (Real.log_le_log (Real.exp_pos _) hratio)]
private lemma ywNorm_pos {k : ℕ} (hk : 1 ≤ k) : 0 < ywNorm k := by
  have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith [ywNorm_ge k]
private lemma continuous_ywRho (k : ℕ) : Continuous (ywRho k) :=
  ((continuous_ywUnnorm k).div_const _).comp continuous_abs
private lemma ywRho_props {k : ℕ} (hk : 1 ≤ k) :
    (∀ x, 0 ≤ ywRho k x) ∧ (∀ x, ywRho k x ≤ 1 / (ywNorm k * ywA k)) ∧
    (∀ x, |x| * ywRho k x ≤ 1 / (k : ℝ)) ∧ UniformContinuous (ywRho k) := by
  have hZ := ywNorm_pos hk; have ha := ywA_pos k
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun x ↦ div_nonneg (div_nonneg (ywBump_bounds k |x|).1 (ha.le.trans (le_max_right _ _)))
    hZ.le, fun x ↦ ?_, fun x ↦ ?_, ?_⟩
  · dsimp only [ywRho, ywUnnorm]; rw [div_div]
    exact div_le_div₀ zero_le_one (ywBump_bounds k |x|).2 (mul_pos hZ ha)
      (by rw [mul_comm (ywNorm k)]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hZ.le)
  · by_cases hle : |x| ≤ ywA k
    · simp [ywRho, ywUnnorm, ywBump_zero_of_le k hle]
    · push Not at hle; have hxpos : 0 < |x| := ha.trans hle; dsimp only [ywRho, ywUnnorm]
      rw [max_eq_left hle.le, div_div, show |x| * (ywBump k |x| / (|x| * ywNorm k)) =
        ywBump k |x| / ywNorm k by field_simp [hxpos.ne', hZ.ne']]
      exact (div_le_div_of_nonneg_right (ywBump_bounds k |x|).2 hZ.le).trans
        (one_div_le_one_div_of_le hkpos (by linarith [ywNorm_ge k]))
  · refine (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ywB k) (b := ywB k))
      fun x hx ↦ ?_).uniformContinuous_of_continuous (continuous_ywRho k)
    by_contra hnot; rw [Set.mem_Icc] at hnot
    have hge : ywB k ≤ |x| := by
      rcases lt_or_ge x (-ywB k) with h1 | h1
      · rw [abs_of_neg (by linarith [ywB_pos k])]; linarith
      · have h2 : ywB k < x := by by_contra hle; exact hnot ⟨h1, not_lt.mp hle⟩
        rw [abs_of_pos ((ywB_pos k).trans h2)]; exact h2.le
    exact hx (by simp [ywRho, ywUnnorm, ywBump_zero_of_ge k hge])
private lemma ywPsi_derivs (k : ℕ) :
    deriv (ywPsi k) = ywPhi k ∧ deriv (ywPhi k) = ywRho k ∧ ContDiff ℝ 2 (ywPsi k) :=
  contDiff_two_of_double_integral (continuous_ywRho k)
private lemma ywPsi_bounds {k : ℕ} (hk : 1 ≤ k) :
    ywPsi k 0 = 0 ∧ (∀ x, |ywPhi k x| ≤ 1) ∧
    (∀ x, |x| - ywB k ≤ ywPsi k x) ∧ (∀ x, ywPsi k x ≤ |x|) := by
  have hρ_nn := (ywRho_props hk).1; have hcρ := continuous_ywRho k
  have hcφ : Continuous (ywPhi k) :=
    ((ywPsi_derivs k).2.2.continuous_deriv (by norm_num)).congr (congrFun (ywPsi_derivs k).1)
  have hφ_neg : ∀ x, ywPhi k (-x) = -ywPhi k x := fun x ↦ by
    have h1 := intervalIntegral.integral_comp_neg (f := ywRho k) (a := (0 : ℝ)) (b := -x)
    simp only [neg_zero, neg_neg, ywRho, abs_neg] at h1
    dsimp only [ywPhi]; rwa [intervalIntegral.integral_symm 0 x] at h1
  have hψ_neg : ∀ x, ywPsi k (-x) = ywPsi k x := fun x ↦ by
    have h1 := intervalIntegral.integral_comp_neg (f := ywPhi k) (a := (0 : ℝ)) (b := -x)
    simp only [neg_zero, neg_neg, hφ_neg, intervalIntegral.integral_neg] at h1
    dsimp only [ywPsi]; rw [intervalIntegral.integral_symm 0 x] at h1; linarith
  have hφ_one : ∀ x, ywB k ≤ x → ywPhi k x = 1 := fun x hx ↦ by
    have h0a : ∫ u in (0 : ℝ)..ywA k, ywRho k u = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [Set.uIcc_of_le (ywA_pos k).le] at hu
        simp [ywRho, ywUnnorm, abs_of_nonneg hu.1, ywBump_zero_of_le k hu.2]).trans
        intervalIntegral.integral_zero
    have hab : ∫ u in ywA k..ywB k, ywRho k u = 1 := by
      have hlt : ywA k < ywB k := by linarith [two_mul_ywA_lt_ywB_div_two k, ywA_pos k, ywB_pos k]
      rw [show ∫ u in ywA k..ywB k, ywRho k u = (∫ u in ywA k..ywB k, ywUnnorm k u) / ywNorm k by
        rw [← intervalIntegral.integral_div]; exact intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le hlt.le] at hu; rw [ywRho, abs_of_nonneg ((ywA_pos k).le.trans hu.1)]]
      exact div_self (ywNorm_pos hk).ne'
    have hbx : ∫ u in ywB k..x, ywRho k u = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [Set.uIcc_of_le hx] at hu
        simp [ywRho, ywUnnorm, abs_of_nonneg ((ywB_pos k).le.trans hu.1),
          ywBump_zero_of_ge k hu.1]).trans intervalIntegral.integral_zero
    dsimp only [ywPhi]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcρ.intervalIntegrable 0 (ywA k))
        (hcρ.intervalIntegrable (ywA k) x), h0a, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hcρ.intervalIntegrable (ywA k) (ywB k))
        (hcρ.intervalIntegrable (ywB k) x), hab, hbx, add_zero]
  have hφ_nn : ∀ x, 0 ≤ x → 0 ≤ ywPhi k x := fun x hx ↦
    intervalIntegral.integral_nonneg hx fun u _ ↦ hρ_nn u
  have hφ_le1 : ∀ x, 0 ≤ x → ywPhi k x ≤ 1 := fun x hx ↦ by
    by_cases hbx : ywB k ≤ x
    · rw [hφ_one x hbx]
    · push Not at hbx
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hcρ.intervalIntegrable (μ := volume) 0 x) (hcρ.intervalIntegrable (μ := volume) x (ywB k))
      have hnn : 0 ≤ ∫ u in x..ywB k, ywRho k u :=
        intervalIntegral.integral_nonneg hbx.le fun u _ ↦ hρ_nn u
      have h1 : ∫ u in (0 : ℝ)..ywB k, ywRho k u = 1 := hφ_one (ywB k) le_rfl
      dsimp only [ywPhi]; linarith
  have heven : ∀ {P : ℝ → Prop}, (∀ x, P (-x) ↔ P x) → (∀ y ≥ 0, P y) → ∀ x, P x :=
    fun hsym hnn x ↦ (le_total 0 x).elim (hnn x) fun hx ↦ (hsym x).mp (hnn (-x) (neg_nonneg.mpr hx))
  refine ⟨by simp [ywPsi], heven (fun x ↦ by rw [hφ_neg, abs_neg]) fun y hy ↦ by
      rw [abs_of_nonneg (hφ_nn y hy)]; exact hφ_le1 y hy,
    heven (fun x ↦ by rw [hψ_neg, abs_neg]) fun y hy ↦ by
      rw [abs_of_nonneg hy]; by_cases hby : ywB k ≤ y
      · dsimp only [ywPsi]
        rw [← intervalIntegral.integral_add_adjacent_intervals (hcφ.intervalIntegrable 0 (ywB k))
          (hcφ.intervalIntegrable (ywB k) y)]
        have h1 : 0 ≤ ∫ u in (0 : ℝ)..ywB k, ywPhi k u :=
          intervalIntegral.integral_nonneg (ywB_pos k).le fun u hu ↦ hφ_nn u hu.1
        have h2 : ∫ u in ywB k..y, ywPhi k u = y - ywB k := by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun u hu ↦ by
            rw [Set.uIcc_of_le hby] at hu; exact hφ_one u hu.1,
            intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith
      · have hpos : 0 ≤ ywPsi k y := intervalIntegral.integral_nonneg hy fun u hu ↦ hφ_nn u hu.1
        linarith,
    heven (fun x ↦ by rw [hψ_neg, abs_neg]) fun y hy ↦ by
      rw [abs_of_nonneg hy]
      exact (intervalIntegral.integral_mono_on hy (hcφ.intervalIntegrable 0 y)
        intervalIntegrable_const fun u hu ↦ hφ_le1 u hu.1).trans_eq (by simp)⟩
private lemma yw_error_tendsto_zero (a b : ℝ) (T : ℝ≥0) :
    Tendsto (fun k : ℕ ↦ (ywB k + (a / (k : ℝ)) * (T : ℝ)) * Real.exp (|b| * (T : ℝ)))
      atTop (𝓝 0) := by
  have hB : Tendsto (fun k : ℕ ↦ ywB k) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
  simpa using (hB.add ((tendsto_const_nhds.div_atTop
    tendsto_natCast_atTop_atTop).mul_const (T : ℝ))).mul_const (Real.exp (|b| * (T : ℝ)))

end YamadaWatanabeSmoothings

/-! ### 3. $C^2$ test function for nonnegativity preservation -/

section NonnegativityTestFunction
private def negBump (u : ℝ) : ℝ := max 0 (-u * (1 + u))
private def negPhi1 (x : ℝ) : ℝ := ∫ u in (0 : ℝ)..x, negBump u
private def negPhi0 (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, negPhi1 y
private lemma continuous_negBump : Continuous negBump := by unfold negBump; fun_prop
private lemma negPhi0_derivs :
    deriv negPhi0 = negPhi1 ∧ deriv negPhi1 = negBump ∧ ContDiff ℝ 2 negPhi0 ∧
    (∀ u, |negBump u| ≤ 1) ∧ UniformContinuous negBump := by
  obtain ⟨hd0, hd1, hcd⟩ := contDiff_two_of_double_integral continuous_negBump
  refine ⟨hd0, hd1, hcd, fun u ↦ by
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by nlinarith [sq_nonneg (u + 1 / 2)]), ?_⟩
  refine (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 0))
    fun u hu ↦ ?_).uniformContinuous_of_continuous continuous_negBump
  by_contra hnot; rw [Set.mem_Icc] at hnot
  rcases lt_or_ge u (-1) with hlt | hge
  · exact hu (max_eq_left (by nlinarith))
  · have hpos : 0 < u := by by_contra h; exact hnot ⟨hge, not_lt.mp h⟩
    exact hu (max_eq_left (by nlinarith))
private lemma negPhi_eval :
    (∀ x, -1 ≤ x → x ≤ 0 → negPhi1 x = -(x ^ 2 / 2 + x ^ 3 / 3)) ∧
    (∀ x, x ≤ -1 → negPhi1 x = -1 / 6) ∧ (∀ x, 0 ≤ x → negPhi1 x = 0) ∧
    (∀ x, -1 ≤ x → x ≤ 0 → negPhi0 x = -(x ^ 3 / 6 + x ^ 4 / 12)) ∧
    (∀ x, x ≤ -1 → negPhi0 x = (-2 * x - 1) / 12) ∧ (∀ x, 0 ≤ x → negPhi0 x = 0) := by
  have hc1 : Continuous negPhi1 :=
    (negPhi0_derivs.2.2.1.continuous_deriv (by norm_num)).congr (congrFun negPhi0_derivs.1)
  have h1_icc : ∀ x, -1 ≤ x → x ≤ 0 → negPhi1 x = -(x ^ 2 / 2 + x ^ 3 / 3) := fun x h1 h2 ↦ by
    rw [show negPhi1 x = ∫ u in (0 : ℝ)..x, (-u - u ^ 2) from intervalIntegral.integral_congr
        fun u hu ↦ by rw [Set.uIcc_of_ge h2] at hu; rw [negBump, max_eq_right
          (by nlinarith [h1.trans hu.1, hu.2])]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(u ^ 2 / 2 + u ^ 3 / 3))
        (fun u _ ↦ by convert (((hasDerivAt_pow 2 u).div_const 2).add
          ((hasDerivAt_pow 3 u).div_const 3)).neg using 1; ring)
        ((by fun_prop : Continuous fun u : ℝ ↦ -u - u ^ 2).intervalIntegrable 0 x)]; ring
  have h1_le : ∀ x, x ≤ -1 → negPhi1 x = -1 / 6 := fun x hx ↦ by
    have h0 : ∫ u in (-1 : ℝ)..x, negBump u = 0 :=
      (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
        rw [Set.uIcc_of_ge hx] at hu; exact max_eq_left (by nlinarith [hu.2])).trans
        intervalIntegral.integral_zero
    dsimp only [negPhi1]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_negBump.intervalIntegrable _ _) (continuous_negBump.intervalIntegrable _ _),
      h0, add_zero]
    have := h1_icc (-1) le_rfl (by norm_num); dsimp only [negPhi1] at this; linarith
  have h1_nn : ∀ x, 0 ≤ x → negPhi1 x = 0 := fun x hx ↦
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [Set.uIcc_of_le hx] at hu; exact max_eq_left (by nlinarith [hu.1])).trans
      intervalIntegral.integral_zero
  have h0_icc : ∀ x, -1 ≤ x → x ≤ 0 → negPhi0 x = -(x ^ 3 / 6 + x ^ 4 / 12) := fun x h1 h2 ↦ by
    rw [show negPhi0 x = ∫ u in (0 : ℝ)..x, -(u ^ 2 / 2 + u ^ 3 / 3) from
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_ge h2] at hu; exact h1_icc u (h1.trans hu.1) hu.2,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ ↦ -(u ^ 3 / 6 + u ^ 4 / 12))
        (fun u _ ↦ by convert (((hasDerivAt_pow 3 u).div_const 6).add
          ((hasDerivAt_pow 4 u).div_const 12)).neg using 1; ring)
        ((by fun_prop : Continuous fun u : ℝ ↦ -(u ^ 2 / 2 + u ^ 3 / 3)).intervalIntegrable 0 x)]
    ring
  refine ⟨h1_icc, h1_le, h1_nn, h0_icc, fun x hx ↦ ?_, fun x hx ↦
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun u hu ↦ by
      rw [Set.uIcc_of_le hx] at hu; exact h1_nn u hu.1).trans intervalIntegral.integral_zero⟩
  have htail : ∫ u in (-1 : ℝ)..x, negPhi1 u = (-1 / 6) * (x + 1) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (-1 / 6 : ℝ)) fun u hu ↦ by
      rw [Set.uIcc_of_ge hx] at hu; exact h1_le u hu.2, intervalIntegral.integral_const,
      smul_eq_mul]; ring
  dsimp only [negPhi0]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable _ _)
    (hc1.intervalIntegrable _ _), htail]
  have := h0_icc (-1) le_rfl (by norm_num); dsimp only [negPhi0] at this; linarith
private lemma negPhi_props :
    ∀ u, 0 ≤ negPhi0 u ∧ (u < 0 → 0 < negPhi0 u) ∧ negPhi0 u ≤ |u| ∧
      negPhi1 u ≤ 0 ∧ |negPhi1 u| ≤ 1 ∧ ∀ b, b * u * negPhi1 u ≤ 6 * |b| * negPhi0 u := by
  obtain ⟨h1i, h1l, h1n, h0i, h0l, h0n⟩ := negPhi_eval; intro u
  have hmul : ∀ (p q : ℝ), 0 ≤ u * q → u * q ≤ 6 * p → ∀ b, b * u * q ≤ 6 * |b| * p :=
    fun p q hnn hle b ↦ calc b * u * q = b * (u * q) := by ring
      _ ≤ |b| * (u * q) := mul_le_mul_of_nonneg_right (le_abs_self b) hnn
      _ ≤ |b| * (6 * p) := mul_le_mul_of_nonneg_left hle (abs_nonneg b)
      _ = 6 * |b| * p := by ring
  rcases le_total 0 u with h0 | h0
  · rw [h0n u h0, h1n u h0]
    exact ⟨le_rfl, fun hu ↦ absurd h0 hu.not_ge, abs_nonneg u, le_rfl, by norm_num, fun _ ↦ by simp⟩
  · rcases le_total (-1) u with h1 | h1
    · rw [h0i u h1 h0, h1i u h1 h0, abs_of_nonpos h0]
      have h3 : 0 ≤ (-u) ^ 3 := pow_nonneg (by linarith) 3
      have hA : (-u) ^ 3 * (2 + u) / 12 = -(u ^ 3 / 6 + u ^ 4 / 12) := by ring
      have hB : 6 * -(u ^ 3 / 6 + u ^ 4 / 12) - u * -(u ^ 2 / 2 + u ^ 3 / 3) =
          (-u) ^ 3 * (3 + u) / 6 := by ring
      have h1le : -1 ≤ -(u ^ 2 / 2 + u ^ 3 / 3) ∧ -(u ^ 2 / 2 + u ^ 3 / 3) ≤ 0 := by
        constructor <;> nlinarith [sq_nonneg u]
      exact ⟨by nlinarith, fun hu ↦ by have : 0 < (-u) ^ 3 := pow_pos (by linarith) 3; nlinarith,
        by nlinarith [sq_nonneg u, sq_nonneg (u + 1)], h1le.2,
        abs_le.mpr ⟨h1le.1, h1le.2.trans zero_le_one⟩,
        hmul _ _ (mul_nonneg_of_nonpos_of_nonpos h0 h1le.2) (by nlinarith)⟩
    · rw [h0l u h1, h1l u h1, abs_of_nonpos h0]
      exact ⟨by linarith, fun _ ↦ by linarith, by linarith, by norm_num, by norm_num,
        hmul _ _ (by linarith) (by linarith)⟩
end NonnegativityTestFunction
/-! ### 4. Feller branching SDE definition, uniqueness, nonnegativity, and generator -/
section DefinitionAndUniqueness
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- A continuous $L^2$ Itô solution to the one-dimensional Feller branching / CIR / squared Bessel
SDE $\mathrm{d}X_t = (b X_t + c)\,\mathrm{d}t + \sqrt{2 a \max(X_t, 0)}\,\mathrm{d}W_t$. -/
def IsFellerBranchingSDE (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a b c : ℝ) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c)
    (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0))

/-- Characterization of `ProbabilityTheory.IsFellerBranchingSDE` in terms of
`ProbabilityTheory.IsL2ItoProcess`. -/
@[simp] theorem isFellerBranchingSDE_iff (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (a b c : ℝ) (X : ℝ≥0 → Ω → ℝ) :
    IsFellerBranchingSDE ℱ W P a b c X ↔ IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c)
        (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)) :=
  Iff.rfl
private lemma yw_l1_bound_of_itoProcess {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b c η : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) {σ₁ σ₂ : ℝ → ℝ}
    (hσ₁ : Continuous σ₁) (hσ₂ : Continuous σ₂)
    (hdiff : ∀ x y, (σ₁ x - σ₂ y) ^ 2 ≤ 2 * a * |x - y| + η) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c) (fun t ω ↦ σ₁ (X t ω)))
    (hY : IsL2ItoProcess ℱ W P Y (fun t ω ↦ b * Y t ω + c) (fun t ω ↦ σ₂ (Y t ω)))
    (h0 : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) (T : ℝ≥0) {k : ℕ} (hk : 1 ≤ k) :
    ∀ t ∈ Icc (0 : ℝ) (T : ℝ), (∫ ω, |X t.toNNReal ω - Y t.toNNReal ω| ∂P) ≤
      (ywB k + (a / (k : ℝ) + (1 / (2 * (ywNorm k * ywA k))) * η) * (T : ℝ)) *
        Real.exp (|b| * (T : ℝ)) := by
  have := (hX.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure; have hsub := hX.sub hY
  obtain ⟨hdψ, hdφ, hcdψ⟩ := ywPsi_derivs k; obtain ⟨hρ_nn, hρ_le, hρ_mul, hρ_uc⟩ := ywRho_props hk
  obtain ⟨hψ0, hφ_le, hψ_lo, hψ_hi⟩ := ywPsi_bounds hk
  have hcφ : Continuous (ywPhi k) := (hcdψ.continuous_deriv (by norm_num)).congr (congrFun hdψ)
  have hg_cont : ContinuousOn (fun t : ℝ ↦ ∫ ω, |X t.toNNReal ω - Y t.toNNReal ω| ∂P)
      (Icc 0 (T : ℝ)) := continuousOn_integral_comp_itoProcess hsub continuous_abs zero_le_one
        (fun x ↦ by rw [abs_abs]; linarith [abs_nonneg x]) T
  set Ck : ℝ := 1 / (ywNorm k * ywA k); set K : ℝ := a / (k : ℝ) + (1 / 2) * Ck * η
  set Aconst : ℝ := ywB k + K * (T : ℝ)
  have hCk_nn : 0 ≤ Ck := div_nonneg zero_le_one (mul_pos (ywNorm_pos hk) (ywA_pos k)).le
  have hK_nn : 0 ≤ K := by positivity
  let G : ℝ → Ω → ℝ := fun r ω ↦ deriv (ywPsi k) (X r.toNNReal ω - Y r.toNNReal ω) *
      ((b * X r.toNNReal ω + c) - (b * Y r.toNNReal ω + c)) + (1 / 2 : ℝ) *
      deriv (deriv (ywPsi k)) (X r.toNNReal ω - Y r.toNNReal ω) *
      (σ₁ (X r.toNNReal ω) - σ₂ (Y r.toNNReal ω)) ^ 2
  have hG_abs : ∀ r ω, |G r ω| ≤ K + |b| * |X r.toNNReal ω - Y r.toNNReal ω| := fun r ω ↦ by
    dsimp only [G]; rw [hdψ, hdφ]; set u := X r.toNNReal ω - Y r.toNNReal ω
    have hdrift : |ywPhi k u * ((b * X r.toNNReal ω + c) - (b * Y r.toNNReal ω + c))| ≤
        |b| * |u| := by
      rw [show (b * X r.toNNReal ω + c) - (b * Y r.toNNReal ω + c) = b * u by dsimp only [u]; ring,
        abs_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_right (hφ_le u) (by positivity)).trans_eq (one_mul _)
    have hdiff_bd : |(1 / 2 : ℝ) * ywRho k u * (σ₁ (X r.toNNReal ω) - σ₂ (Y r.toNNReal ω)) ^ 2| ≤
        K := by
      have hnn := hρ_nn u; rw [abs_of_nonneg (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left (hdiff (X r.toNNReal ω) (Y r.toNNReal ω))
        (by positivity : 0 ≤ (1 / 2 : ℝ) * ywRho k u)
      have h2 := (mul_le_mul_of_nonneg_left (hρ_mul u) ha).trans_eq
        (show a * (1 / (k : ℝ)) = a / (k : ℝ) by ring)
      have h3 : (1 / 2 : ℝ) * ywRho k u * η ≤ (1 / 2 : ℝ) * Ck * η := by have := hρ_le u; gcongr
      dsimp only [K]; rw [show |X r.toNNReal ω - Y r.toNNReal ω| = |u| from rfl] at h1; linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hG_meas : ∀ r : ℝ, AEStronglyMeasurable (G r) P := fun r ↦ by
    have hmX := (hX.isStronglyPredictable_X.stronglyAdapted r.toNNReal).mono (ℱ.le _)
    have hmY := (hY.isStronglyPredictable_X.stronglyAdapted r.toNNReal).mono (ℱ.le _)
    dsimp only [G]; rw [hdψ, hdφ]
    exact (((hcφ.comp_stronglyMeasurable (hmX.sub hmY)).mul
      (((hmX.const_mul b).add stronglyMeasurable_const).sub
        ((hmY.const_mul b).add stronglyMeasurable_const))).add
      ((((continuous_ywRho k).comp_stronglyMeasurable (hmX.sub hmY)).const_mul (1 / 2 : ℝ)).mul
        (((hσ₁.comp_stronglyMeasurable hmX).sub
          (hσ₂.comp_stronglyMeasurable hmY)).pow 2))).aestronglyMeasurable
  have hcont_l : ContinuousOn (fun r : ℝ ↦ ∫ ω, G r ω ∂P) (Icc 0 (T : ℝ)) := fun _ _ ↦
    continuousWithinAt_of_dominated
      (bound := fun ω ↦ K + |b| * (runningSupNorm (fun s ω ↦ X s ω - Y s ω) T ω).toReal)
      (eventually_of_mem self_mem_nhdsWithin fun r _ ↦ hG_meas r)
      (eventually_of_mem self_mem_nhdsWithin fun r hr ↦ hsub.ae_continuous_X.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs]; exact (hG_abs r ω).trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (abs_le_runningSupNorm_toReal (X := fun s ω ↦ X s ω - Y s ω)
            hω hr) (abs_nonneg b))))
      ((integrable_const K).add ((integrable_runningSupNorm_toReal hsub T).const_mul |b|))
      ((hX.ae_continuous_X.and hY.ae_continuous_X).mono fun ω ⟨hcX, hcY⟩ ↦ by
        dsimp only [G]; rw [hdψ, hdφ]
        have hc1 := hcX.comp continuous_real_toNNReal; have hc2 := hcY.comp continuous_real_toNNReal
        exact (((hcφ.comp (hc1.sub hc2)).mul (((continuous_const.mul hc1).add continuous_const).sub
          ((continuous_const.mul hc2).add continuous_const))).add
          ((continuous_const.mul ((continuous_ywRho k).comp (hc1.sub hc2))).mul
            (((hσ₁.comp hc1).sub (hσ₂.comp hc2)).pow 2))).continuousWithinAt)
  have hineq : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), (∫ ω, |X t.toNNReal ω - Y t.toNNReal ω| ∂P) ≤
      Aconst + |b| * ∫ r in (0 : ℝ)..t, ∫ ω, |X r.toNNReal ω - Y r.toNNReal ω| ∂P := fun t ht ↦ by
    have hito := integral_ito_space hsub hcdψ ⟨1, fun x ↦ by rw [hdψ]; exact hφ_le x⟩
      ⟨Ck, fun x ↦ by rw [hdψ, hdφ, abs_of_nonneg (hρ_nn x)]; exact hρ_le x⟩
      (by rw [hdψ, hdφ]; exact hρ_uc) (zero_le : (0 : ℝ≥0) ≤ t.toNNReal)
    have h0z : ∫ ω, ywPsi k (X 0 ω - Y 0 ω) ∂P = 0 :=
      (integral_congr_ae (h0.mono fun _ hω ↦ by simp [hω, hψ0])).trans (integral_zero Ω ℝ)
    rw [h0z, sub_zero, NNReal.coe_zero, Real.coe_toNNReal t ht.1] at hito
    have habs_int : ∀ r : ℝ, Integrable (fun ω ↦ |X r.toNNReal ω - Y r.toNNReal ω|) P := fun r ↦
      (((hX.memLp_eval r.toNNReal).sub (hY.memLp_eval r.toNNReal)).integrable one_le_two).norm
    have hle_psi : ∫ ω, |X t.toNNReal ω - Y t.toNNReal ω| ∂P ≤
        ywB k + ∫ ω, ywPsi k (X t.toNNReal ω - Y t.toNNReal ω) ∂P := by
      have h1 := integral_mono ((habs_int t).sub (integrable_const _))
        (((habs_int t).add (integrable_const (ywB k))).mono'
          (hcdψ.continuous.comp_stronglyMeasurable
            ((hsub.isStronglyPredictable_X.stronglyAdapted t.toNNReal).mono
              (ℱ.le _))).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_le]
            exact ⟨by linarith [hψ_lo (X t.toNNReal ω - Y t.toNNReal ω),
                abs_nonneg (X t.toNNReal ω - Y t.toNNReal ω), ywB_pos k],
              by linarith [hψ_hi (X t.toNNReal ω - Y t.toNNReal ω), ywB_pos k]⟩))
        fun _ ↦ hψ_lo _
      dsimp only [Pi.sub_apply] at h1
      rw [integral_sub (habs_int t) (integrable_const _), integral_const, probReal_univ,
        one_smul] at h1; linarith
    have h_sub : Set.uIcc 0 t ⊆ Icc 0 (T : ℝ) := by
      rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
    have h_ii_g := (hg_cont.mono h_sub).intervalIntegrable (μ := volume)
    have hint_mono := intervalIntegral.integral_mono_on ht.1 (hcont_l.mono h_sub).intervalIntegrable
      (intervalIntegrable_const.add (h_ii_g.const_mul |b|)) fun r _ ↦ by
        have hdom := (integrable_const K).add ((habs_int r).const_mul |b|)
        refine (integral_mono (hdom.mono' (hG_meas r) (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact hG_abs r ω)) hdom
          fun ω ↦ (le_abs_self _).trans (hG_abs r ω)).trans_eq ?_
        simp only [Pi.add_apply]
        rw [integral_add (integrable_const K) ((habs_int r).const_mul |b|),
          integral_const, probReal_univ, one_smul, integral_const_mul]
    rw [intervalIntegral.integral_add intervalIntegrable_const (h_ii_g.const_mul |b|),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      intervalIntegral.integral_const_mul] at hint_mono
    have htT : t * K ≤ K * (T : ℝ) := by nlinarith [ht.2]
    dsimp only [Aconst, G] at hito hint_mono ⊢; linarith
  intro t ht
  have hgron := integral_gronwall_of_continuousOn (abs_nonneg b) hg_cont hineq t ht
  have halg : Aconst = ywB k + (a / (k : ℝ) + (1 / (2 * (ywNorm k * ywA k))) * η) * (T : ℝ) := by
    dsimp only [Aconst, K, Ck]; ring
  rw [halg] at hgron
  exact hgron.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg b)))
    (by rw [← halg]; have := ywB_pos k; positivity))

/-- **Yamada–Watanabe pathwise uniqueness** for the Feller branching SDE: if $a \ge 0$ and two
$L^2$ Itô solutions $X, Y$ driven by the same filtered pre-Brownian motion $(\mathcal{F}, W, P)$
agree almost surely at time $0$, then $X$ and $Y$ are indistinguishable. -/
theorem indistinguishable_of_isFellerBranchingSDE {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} {a b c : ℝ} (ha : 0 ≤ a) {X Y : ℝ≥0 → Ω → ℝ}
    (hX : IsFellerBranchingSDE ℱ W P a b c X) (hY : IsFellerBranchingSDE ℱ W P a b c Y)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = Y 0 ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = Y t ω := by
  have hX' : IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)) := hX
  have hY' : IsL2ItoProcess ℱ W P Y (fun t ω ↦ b * Y t ω + c)
      (fun t ω ↦ Real.sqrt (2 * a * max (Y t ω) 0)) := hY
  have := (hX'.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hcσ : Continuous (fun x : ℝ ↦ Real.sqrt (2 * a * max x 0)) := by fun_prop
  have hdiff : ∀ x y : ℝ,
      (Real.sqrt (2 * a * max x 0) - Real.sqrt (2 * a * max y 0)) ^ 2 ≤ 2 * a * |x - y| + 0 :=
    fun x y ↦ by simpa using sq_sqrt_max_add_sub_le ha le_rfl le_rfl x y
  refine indist_of_forall_ae_eq hX'.ae_continuous_X hY'.ae_continuous_X fun T ↦ ?_
  have hbd : ∀ k : ℕ, 1 ≤ k →
      ∫ ω, |X T ω - Y T ω| ∂P ≤ (ywB k + (a / (k : ℝ)) * (T : ℝ)) * Real.exp (|b| * (T : ℝ)) :=
    fun k hk ↦ by simpa only [Real.toNNReal_coe, mul_zero, add_zero] using
      yw_l1_bound_of_itoProcess ha le_rfl hcσ hcσ hdiff hX' hY' h0 T hk (T : ℝ) ⟨T.coe_nonneg,
        le_rfl⟩
  have habs_int := (((hX'.memLp_eval T).sub (hY'.memLp_eval T)).integrable one_le_two).norm
  have hzero := le_antisymm
    (ge_of_tendsto (yw_error_tendsto_zero a b T) (eventually_atTop.mpr ⟨1, hbd⟩))
    (integral_nonneg fun _ ↦ abs_nonneg _)
  exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) habs_int).mp hzero).mono
    fun _ hω ↦ sub_eq_zero.mp (abs_eq_zero.mp hω)

/-- **Nonnegativity preservation** for the Feller branching SDE: if $a \ge 0$, $c \ge 0$, and
$X_0 \ge 0$ almost surely, then $X_t \ge 0$ for all $t \ge 0$ almost surely. -/
theorem IsFellerBranchingSDE.ae_nonneg {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {a b c : ℝ} (_ha : 0 ≤ a) (hc : 0 ≤ c) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsFellerBranchingSDE ℱ W P a b c X) (h0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω := by
  have hX' : IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c)
      (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)) := hX
  have := (hX'.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hd0, hd1, hcd0, hb_le, hb_uc⟩ := negPhi0_derivs
  have hc1 : Continuous negPhi1 := (hcd0.continuous_deriv (by norm_num)).congr (congrFun hd0)
  have hnc_int : ∀ s : ℝ≥0, Integrable (fun ω ↦ negPhi0 (X s ω)) P := fun s ↦
    (((hX'.memLp_eval s).integrable one_le_two).norm).mono'
      (hcd0.continuous.comp_stronglyMeasurable
        ((hX'.isStronglyPredictable_X.stronglyAdapted s).mono (ℱ.le _))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (negPhi_props _).1]; exact (negPhi_props _).2.2.1)
  have hpt : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, 0 ≤ X T ω := fun T ↦ by
    have hg_cont : ContinuousOn (fun t : ℝ ↦ ∫ ω, negPhi0 (X t.toNNReal ω) ∂P) (Icc 0 (T : ℝ)) :=
      continuousOn_integral_comp_itoProcess hX' hcd0.continuous zero_le_one
        (fun x ↦ by rw [abs_of_nonneg (negPhi_props x).1]; linarith [(negPhi_props x).2.2.1]) T
    have hinner_eq : ∀ r : ℝ, ∀ ω, deriv negPhi0 (X r.toNNReal ω) * (b * X r.toNNReal ω + c) +
          (1 / 2 : ℝ) * deriv (deriv negPhi0) (X r.toNNReal ω) *
            (Real.sqrt (2 * a * max (X r.toNNReal ω) 0)) ^ 2 =
          negPhi1 (X r.toNNReal ω) * (b * X r.toNNReal ω + c) := fun r ω ↦ by
      rw [hd0, hd1]
      have hdiff0 : negBump (X r.toNNReal ω) *
          (Real.sqrt (2 * a * max (X r.toNNReal ω) 0)) ^ 2 = 0 := by
        rcases lt_or_ge (X r.toNNReal ω) 0 with hneg | hnn
        · simp [max_eq_right hneg.le]
        · rw [show negBump (X r.toNNReal ω) = 0 from max_eq_left (by nlinarith), zero_mul]
      linarith
    have h_lhs_cont : ContinuousOn (fun r : ℝ ↦ ∫ ω,
        (deriv negPhi0 (X r.toNNReal ω) * (b * X r.toNNReal ω + c) +
          (1 / 2 : ℝ) * deriv (deriv negPhi0) (X r.toNNReal ω) *
            (Real.sqrt (2 * a * max (X r.toNNReal ω) 0)) ^ 2) ∂P) (Icc 0 (T : ℝ)) := by
      simp_rw [hinner_eq]
      exact continuousOn_integral_comp_itoProcess hX' (g := fun x ↦ negPhi1 x * (b * x + c))
        (hc1.mul ((continuous_const.mul continuous_id).add continuous_const))
        (C := |b| + |c|) (by positivity) (fun x ↦ by
          rw [abs_mul]
          have := mul_le_mul (negPhi_props x).2.2.2.2.1 ((abs_add_le (b * x) c).trans
            (by rw [abs_mul])) (abs_nonneg _) zero_le_one
          nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg x]) T
    have hineq : ∀ t ∈ Icc (0 : ℝ) (T : ℝ), (∫ ω, negPhi0 (X t.toNNReal ω) ∂P) ≤
        0 + (6 * |b|) * ∫ r in (0 : ℝ)..t, ∫ ω, negPhi0 (X r.toNNReal ω) ∂P := fun t ht ↦ by
      rw [zero_add]
      have hito := integral_ito_space hX' hcd0 ⟨1,
        fun x ↦ by rw [hd0]; exact (negPhi_props x).2.2.2.2.1⟩
        ⟨1, fun x ↦ by rw [hd0, hd1]; exact hb_le x⟩ (by rw [hd0, hd1]; exact hb_uc)
        (zero_le : (0 : ℝ≥0) ≤ t.toNNReal)
      have h0z : ∫ ω, negPhi0 (X 0 ω) ∂P = 0 :=
        (integral_congr_ae (h0.mono fun _ hω ↦ negPhi_eval.2.2.2.2.2 _ hω)).trans
          (integral_zero Ω ℝ)
      rw [h0z, sub_zero, NNReal.coe_zero, Real.coe_toNNReal t ht.1] at hito
      have h_sub : Set.uIcc 0 t ⊆ Icc 0 (T : ℝ) := by
        rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
      rw [hito]
      refine (intervalIntegral.integral_mono_on ht.1 (h_lhs_cont.mono h_sub).intervalIntegrable
        ((hg_cont.mono h_sub).intervalIntegrable.const_mul (6 * |b|)) fun r _ ↦ ?_).trans_eq
        (intervalIntegral.integral_const_mul _ _)
      have hm := (hX'.isStronglyPredictable_X.stronglyAdapted r.toNNReal).mono (ℱ.le _)
      have hlhs_int : Integrable (fun ω ↦ negPhi1 (X r.toNNReal ω) * (b * X r.toNNReal ω + c)) P :=
        (((((hX'.memLp_eval r.toNNReal).integrable one_le_two).norm).const_mul |b|).add
          (integrable_const |c|)).mono' (((hc1.comp_stronglyMeasurable hm).mul
            ((hm.const_mul b).add stronglyMeasurable_const)).aestronglyMeasurable)
          (.of_forall fun ω ↦ by
            dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul (negPhi_props _).2.2.2.2.1 ((abs_add_le _ _).trans (by rw [abs_mul]))
              (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
      simp_rw [hinner_eq r]; rw [← integral_const_mul]
      exact integral_mono hlhs_int ((hnc_int r.toNNReal).const_mul (6 * |b|)) fun ω ↦ by
        linarith [mul_nonpos_of_nonneg_of_nonpos hc (negPhi_props (X r.toNNReal ω)).2.2.2.1,
          (negPhi_props (X r.toNNReal ω)).2.2.2.2.2 b]
    have hgron := integral_gronwall_of_continuousOn (by positivity : 0 ≤ 6 * |b|)
      hg_cont hineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    simp only [zero_mul, Real.toNNReal_coe] at hgron
    have hzero := le_antisymm hgron (integral_nonneg fun _ ↦ (negPhi_props _).1)
    exact ((integral_eq_zero_iff_of_nonneg (fun _ ↦ (negPhi_props _).1) (hnc_int T)).mp hzero).mono
      fun _ hω ↦ by by_contra hneg; exact ((negPhi_props _).2.1 (not_le.mp hneg)).ne' hω
  filter_upwards [hX'.ae_continuous_X,
    ae_all_iff.mpr fun p : ℕ × ℕ ↦ hpt ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1))] with ω hcX hq t
  exact ge_of_tendsto ((hcX.tendsto t).comp (tendsto_rat_approx t))
    (.of_forall fun n ↦ hq (⌊(t : ℝ) * ((n : ℝ) + 1)⌋₊, n))

/-- **Sharpness witness for $c < 0$**: when $c < 0$ and $a \ge 0$, the deterministic path
$X_t = c t$ solves the Feller branching SDE with $b = 0$ and $X_0 = 0$, yet violates
almost-sure nonnegativity. -/
theorem not_ae_nonneg_of_neg_drift {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {a c : ℝ} (_ha : 0 ≤ a) (hc : c < 0) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a 0 c X ∧ (∀ ω, X 0 ω = 0) ∧
      ¬ (∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ X t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let X : ℝ≥0 → Ω → ℝ := fun t _ ↦ c * (t : ℝ)
  have hSDE : IsFellerBranchingSDE ℱ W P a 0 c X := by
    rw [isFellerBranchingSDE_iff]
    convert isL2ItoProcess_zero_diff_affine hW hcW 0 c using 1
    · ext t ω; simp [X]
    · ext t ω; simp [X]
    · ext t ω; simp [X, max_eq_right (mul_nonpos_of_nonpos_of_nonneg hc.le t.coe_nonneg)]
  refine ⟨X, hSDE, fun _ ↦ by simp [X], fun hnn ↦ ?_⟩
  obtain ⟨ω, hω⟩ := hnn.exists; have h1 : 0 ≤ X 1 ω := hω 1
  simp only [X, NNReal.coe_one, mul_one] at h1; linarith

/-- **Diffusion generator / martingale problem identity** for nonnegative solutions of the Feller
branching SDE: for $a \ge 0$, $c \ge 0$, $X_0 \ge 0$ a.s., $f \in C^2(\mathbb{R})$ with bounded
first and second derivatives and uniformly continuous second derivative, $s \le t$, and
$A \in \mathcal{F}_s$,
$\int_A f(X_t)\,\mathrm{d}P - \int_A f(X_s)\,\mathrm{d}P
  = \int_s^t \int_A (L f)(X_r)\,\mathrm{d}P\,\mathrm{d}r$,
where $(L f)(x) = (b x + c) f'(x) + a x f''(x)$ is `ProbabilityTheory.diffusionGenerator`. -/
theorem IsFellerBranchingSDE.setIntegral_diffusionGenerator {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {a b c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFellerBranchingSDE ℱ W P a b c X) (h0 : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hM₁ : ∃ M₁, ∀ x, |deriv f x| ≤ M₁) (hM₂ : ∃ M₂, ∀ x, |deriv (deriv f) x| ≤ M₂)
    (huc : UniformContinuous (deriv (deriv f)))
    {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    (∫ ω in A, f (X t ω) ∂P) - (∫ ω in A, f (X s ω) ∂P) = ∫ r in (s : ℝ)..(t : ℝ),
        ∫ ω in A, diffusionGenerator (fun x ↦ b * x + c) (fun x ↦ 2 * a * x) f
          (X r.toNNReal ω) ∂P := by
  have hnn := hX.ae_nonneg ha hc h0; rw [setIntegral_ito_space hX hf hM₁ hM₂ huc hst hA]
  refine intervalIntegral.integral_congr fun r _ ↦
    integral_congr_ae ((ae_restrict_of_ae hnn).mono fun ω hω ↦ ?_)
  dsimp only; have hr := hω r.toNNReal
  rw [max_eq_left hr, Real.sq_sqrt (by positivity), diffusionGenerator_apply]; ring

/-- **Drift-shift equivalence** for $b = 0$: adding the deterministic linear drift $c t$ to a
zero-drift $L^2$ Itô martingale $M$ with diffusion $\sqrt{2 a \max(M_t + c t, 0)}$ is equivalent
to $X_t = M_t + c t$ solving the constant-drift Feller branching SDE with parameters $(a, 0, c)$. -/
theorem isFellerBranchingSDE_add_linear_drift_iff {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {P : Measure Ω} (a c : ℝ) (M : ℝ≥0 → Ω → ℝ) :
    IsL2ItoProcess ℱ W P M 0 (fun t ω ↦ Real.sqrt (2 * a * max (M t ω + c * (t : ℝ)) 0)) ↔
      IsFellerBranchingSDE ℱ W P a 0 c (fun t ω ↦ M t ω + c * (t : ℝ)) := by
  rw [isFellerBranchingSDE_iff, show (fun t ω ↦ (0 : ℝ) * (M t ω + c * (t : ℝ)) + c) =
    fun t ω ↦ (0 : ℝ≥0 → Ω → ℝ) t ω + c by ext t ω; simp]
  exact (IsL2ItoProcess.add_linear_time_iff c).symm
end DefinitionAndUniqueness
/-! ### 5. Strong existence via globally Lipschitz regularization -/
section StrongExistence
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
private def regSigma (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * a * max x 0 + 1 / ((n : ℝ) + 1))
private lemma regSigma_lipschitz {a : ℝ} (ha : 0 ≤ a) (n : ℕ) (x y : ℝ) :
    |regSigma a n x - regSigma a n y| ≤ a * Real.sqrt ((n : ℝ) + 1) * |x - y| := by
  dsimp only [regSigma]
  set u := 2 * a * max x 0 + 1 / ((n : ℝ) + 1); set v := 2 * a * max y 0 + 1 / ((n : ℝ) + 1)
  have hu : 1 / ((n : ℝ) + 1) ≤ u :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) (le_max_right _ _))
  have hv : 1 / ((n : ℝ) + 1) ≤ v :=
    le_add_of_nonneg_left (mul_nonneg (by positivity) (le_max_right _ _))
  have hsd : 1 / Real.sqrt ((n : ℝ) + 1) = Real.sqrt (1 / ((n : ℝ) + 1)) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hsum_ge : 2 / Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt u + Real.sqrt v := by
    have h1 := hsd ▸ Real.sqrt_le_sqrt hu; have h2 := hsd ▸ Real.sqrt_le_sqrt hv
    linarith [show 2 / Real.sqrt ((n : ℝ) + 1) =
      1 / Real.sqrt ((n : ℝ) + 1) + 1 / Real.sqrt ((n : ℝ) + 1) by ring]
  have hdiff : |Real.sqrt u - Real.sqrt v| * (Real.sqrt u + Real.sqrt v) = |u - v| := by
    rw [← abs_of_pos (lt_of_lt_of_le (by positivity) hsum_ge), ← abs_mul]; congr 1
    nlinarith [Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hu),
      Real.sq_sqrt ((by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)).trans hv)]
  have huv : |u - v| ≤ 2 * a * |x - y| := by
    rw [show u - v = 2 * a * (max x 0 - max y 0) by dsimp only [u, v]; ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 2 * a)]
    exact mul_le_mul_of_nonneg_left (abs_max_zero_sub_le x y) (by positivity)
  have hmul := (mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)).trans (hdiff ▸ huv)
  have hsqn : 0 < Real.sqrt ((n : ℝ) + 1) := by positivity
  exact ((show |Real.sqrt u - Real.sqrt v| = |Real.sqrt u - Real.sqrt v| *
    (2 / Real.sqrt ((n : ℝ) + 1)) * (Real.sqrt ((n : ℝ) + 1) / 2) by
      field_simp [hsqn.ne']).trans_le (mul_le_mul_of_nonneg_right hmul (by positivity))).trans_eq
    (by ring)
private lemma bi_comp_of_linear_growth [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤)
    {g : ℝ → ℝ} (hg_meas : Measurable g) {A : ℝ} (hg_lin : ∀ x, |g x| ≤ A * (1 + |x|)) :
    BrownianIntegrable ℱ P (fun t ω ↦ g (X t ω)) := by
  refine ⟨hg_meas.stronglyMeasurable.comp_measurable hX_pred.measurable, fun T ↦ ?_⟩
  have hpt : ∀ᵐ p ∂((timeMeasure T).prod P),
      ‖g (X p.1 p.2)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2) * (1 + (runningSupNorm X T p.2) ^ 2) :=
    ((Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure T)).and
      (Measure.quasiMeasurePreserving_snd.ae hX_cont)).mono fun p ⟨hp1, hp2⟩ ↦ by
      have hfin := runningSupNorm_ne_top_of_continuous (T := T) hp2
      have habs : |X p.1 p.2| ≤ (runningSupNorm X T p.2).toReal := by
        simpa only [Real.toNNReal_coe] using
          abs_le_runningSupNorm_toReal hp2 ⟨p.1.coe_nonneg, NNReal.coe_le_coe.mpr hp1.2⟩
      have hsq : |g (X p.1 p.2)| ^ 2 ≤ 2 * A ^ 2 * (1 + (runningSupNorm X T p.2).toReal ^ 2) := by
        have h2 : (1 + |X p.1 p.2|) ^ 2 ≤ 2 * (1 + (runningSupNorm X T p.2).toReal ^ 2) := by
          nlinarith [sq_nonneg (|X p.1 p.2| - 1), abs_nonneg (X p.1 p.2)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (hg_lin _) 2).trans (by
          rw [mul_pow]; linarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg A)])
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2]
      exact (ENNReal.ofReal_le_ofReal hsq).trans_eq (by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one (sq_nonneg _),
          ENNReal.ofReal_one, ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin])
  have hlt : ∫⁻ p, ‖g (X p.1 p.2)‖ₑ ^ 2 ∂((timeMeasure T).prod P) < ⊤ := by
    have hms2 : Measurable (fun p : ℝ≥0 × Ω ↦ (1 : ℝ≥0∞) + (runningSupNorm X T p.2) ^ 2) :=
      measurable_const.add ((((measurable_runningSupNorm hX_pred.stronglyAdapted T).mono
        (ℱ.le T) le_rfl).pow_const 2).comp measurable_snd)
    refine (lintegral_mono_ae hpt).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [lintegral_prod _ hms2.aemeasurable]
    simp_rw [lintegral_add_left measurable_const, lintegral_const, one_mul]; rw [timeMeasure_univ]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (measure_lt_top P univ) ENNReal.coe_lt_top,
      ENNReal.mul_lt_top (hX_sup T) ENNReal.coe_lt_top⟩
  have htm : Measure.comap NNReal.toReal (volume.restrict (Set.Ioc (0 : ℝ) T)) = timeMeasure T := by
    simpa [timeMeasure_def] using Measure.comap_coe_nnreal_restrict_Ioc volume 0 T
  rw [htm]
  have hsm : StronglyMeasurable (Function.uncurry fun t ω ↦ g (X t ω)) :=
    (hg_meas.stronglyMeasurable.comp_measurable hX_pred.measurable).mono ℱ.predictable_le_prod
  rw [MemLp, inhmgELpNorm_eq_eLpNorm (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hsm.aestronglyMeasurable]
  simpa [ENNReal.toReal_ofNat, Function.uncurry] using hlt
private lemma lintegral_sq_runningSupNorm_tail_le {X : ℕ → ℝ≥0 → Ω → ℝ} {Xlim : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {K : ℕ} (hX_adp : ∀ k, StronglyAdapted ℱ (X k))
    (hlim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (Xlim t ω)))
    (hgeom : ∀ n ≥ K, ∫⁻ ω, (runningSupNorm (X (n + 1) - X n) T ω) ^ 2 ∂P ≤
      ENNReal.ofReal ((1 / 4 : ℝ) ^ n)) {k : ℕ} (hk : K ≤ k) :
    ∫⁻ ω, (runningSupNorm (X k - Xlim) T ω) ^ 2 ∂P ≤ ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ k) := by
  have hfin_j : ∀ j : ℕ, ∫⁻ ω, (runningSupNorm (X k - X (k + j)) T ω) ^ 2 ∂P ≤
      ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ k) := fun j ↦ by
    have htele : ∀ ω, runningSupNorm (X k - X (k + j)) T ω ≤
        ∑ i ∈ range j, runningSupNorm (X (k + i + 1) - X (k + i)) T ω := fun ω ↦ by
      induction j with
      | zero => simp [runningSupNorm_apply]
      | succ r ihr =>
        rw [Finset.sum_range_succ, show X k - X (k + (r + 1)) =
          (X k - X (k + r)) - (X (k + r + 1) - X (k + r)) by
            ext t ω; simp only [Pi.sub_apply, Nat.add_assoc]; ring]
        exact (runningSupNorm_sub_le _ _ T ω).trans (add_le_add ihr le_rfl)
    calc _ ≤ ∫⁻ ω, ∑ i ∈ range j, (2 : ℝ≥0∞) ^ (i + 1) *
            (runningSupNorm (X (k + i + 1) - X (k + i)) T ω) ^ 2 ∂P :=
          lintegral_mono fun ω ↦ (pow_le_pow_left (htele ω) 2).trans
            (sum_range_sq_le_weighted_ennreal _ j)
      _ = ∑ i ∈ range j, (2 : ℝ≥0∞) ^ (i + 1) *
            ∫⁻ ω, (runningSupNorm (X (k + i + 1) - X (k + i)) T ω) ^ 2 ∂P := by
          clear htele; induction j with
          | zero => simp
          | succ r ih =>
            simp_rw [Finset.sum_range_succ]
            rw [lintegral_add_right _ ((((measurable_runningSupNorm
                ((hX_adp (k + r + 1)).sub (hX_adp (k + r))) T).mono
                (ℱ.le T) le_rfl).pow_const 2).const_mul _), ih, lintegral_const_mul' _ _ (by simp)]
      _ ≤ ∑ i ∈ range j, ENNReal.ofReal ((2 : ℝ) ^ (i + 1) * (1 / 4 : ℝ) ^ (k + i)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have := hgeom (k + i) (hk.trans (Nat.le_add_right k i))
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num]; gcongr
      _ = ENNReal.ofReal (∑ i ∈ range j, (2 : ℝ) ^ (i + 1) * (1 / 4 : ℝ) ^ (k + i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
          have hsum : ∑ i ∈ range j, (2 : ℝ) ^ (i + 1) * (1 / 4 : ℝ) ^ (k + i) =
              2 * (1 / 4 : ℝ) ^ k * ∑ i ∈ range j, (1 / 2 : ℝ) ^ i := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            have h24 : (2 : ℝ) ^ i * (1 / 4 : ℝ) ^ i = (1 / 2 : ℝ) ^ i := by
              rw [← mul_pow]; norm_num
            rw [pow_succ', pow_add, show 2 * (2 : ℝ) ^ i * ((1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ i) =
              2 * (1 / 4 : ℝ) ^ k * ((2 : ℝ) ^ i * (1 / 4 : ℝ) ^ i) by ring, h24]
          rw [hsum, geom_sum_eq (by norm_num),
            show ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ j) by ring]
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k,
            pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j])
  have hpt_liminf : ∀ᵐ ω ∂P, (runningSupNorm (X k - Xlim) T ω) ^ 2 ≤
      liminf (fun j ↦ (runningSupNorm (X k - X (k + j)) T ω) ^ 2) atTop :=
    hlim.mono fun ω hω ↦ by
      have h1 : runningSupNorm (X k - Xlim) T ω ≤
          liminf (fun j ↦ runningSupNorm (X k - X (k + j)) T ω) atTop := by
        rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
        set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
        have hconv : Tendsto (fun j ↦ ‖X k q ω - X (k + j) q ω‖ₑ) atTop
            (𝓝 ‖X k q ω - Xlim q ω‖ₑ) :=
          (continuous_eNorm.tendsto _).comp ((tendsto_const_nhds (x := X k q ω)).sub
            ((hω q hp).comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat k)))
        rw [Pi.sub_apply, Pi.sub_apply, ← hconv.liminf_eq]
        exact liminf_le_liminf (.of_forall fun j ↦ by
          rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl)
          (by isBoundedDefault) (by isBoundedDefault)
      have hroot : liminf (fun j ↦ runningSupNorm (X k - X (k + j)) T ω) atTop ≤
          (liminf (fun j ↦ (runningSupNorm (X k - X (k + j)) T ω) ^ 2) atTop) ^ (1 / 2 : ℝ) := by
        rw [Filter.liminf_eq]; refine sSup_le fun d hd ↦ ?_
        have hpow := ENNReal.rpow_le_rpow
          (le_liminf_of_le (by isBoundedDefault) (hd.mono fun _ hj ↦ pow_le_pow_left hj 2))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
      refine (pow_le_pow_left (h1.trans hroot) 2).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  exact (lintegral_mono_ae hpt_liminf).trans ((lintegral_liminf_le' fun j ↦
    (((measurable_runningSupNorm ((hX_adp k).sub (hX_adp (k + j))) T).mono
      (ℱ.le T) le_rfl).pow_const 2).aemeasurable).trans (by
    rw [Filter.liminf_eq]; exact sSup_le fun b hb ↦ by
      obtain ⟨j, hj⟩ := hb.exists; exact hj.trans (hfin_j j)))

private lemma l2_sup_bound_of_l1_bound {a b c : ℝ} (ha : 0 ≤ a) {n m : ℕ}
    {Xn Xm In Im : ℝ≥0 → Ω → ℝ}
    (hXn : IsL2ItoProcess ℱ W P Xn (fun t ω ↦ b * Xn t ω + c) (fun t ω ↦ regSigma a n (Xn t ω)))
    (hXm : IsL2ItoProcess ℱ W P Xm (fun t ω ↦ b * Xm t ω + c) (fun t ω ↦ regSigma a m (Xm t ω)))
    (hIn : IsItoIntegral ℱ P W (fun t ω ↦ regSigma a n (Xn t ω)) In)
    (hIm : IsItoIntegral ℱ P W (fun t ω ↦ regSigma a m (Xm t ω)) Im)
    (hXn_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Xn t ω = Xn 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * Xn u.toNNReal ω + c)) + In t ω)
    (hXm_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Xm t ω = Xm 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * Xm u.toNNReal ω + c)) + Im t ω)
    (h0 : ∀ᵐ ω ∂P, Xn 0 ω = Xm 0 ω) (T : ℝ≥0) {δ : ℝ} (_hδ : 0 ≤ δ)
    (hL1 : ∀ s : ℝ≥0, s ≤ T → ∫ ω, |Xn s ω - Xm s ω| ∂P ≤ δ) :
    ∫⁻ ω, (runningSupNorm (Xn - Xm) T ω) ^ 2 ∂P ≤
      ENNReal.ofReal (4 * Real.exp (2 * |b| * (T : ℝ)) * (T : ℝ) *
        (2 * a * δ + (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)))) := by
  have hW := hXn.isFilteredPreBrownian; have hcW := hXn.ae_continuous_W
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hσ_sub := bi_sub hXn.brownianIntegrable_diff hXm.brownianIntegrable_diff
  have hI_sub := hIn.sub hIm
  have hdoob := (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_sub hI_sub).2.2.2 T
  have hpath : ∀ᵐ ω ∂P, runningSupNorm (Xn - Xm) T ω ≤ ENNReal.ofReal (Real.exp (|b| * (T : ℝ))) *
        runningSupNorm (fun t ω ↦ In t ω - Im t ω) T ω := by
    filter_upwards [hXn.ae_continuous_X, hXm.ae_continuous_X, hI_sub.ae_continuous,
      hXn_eq, hXm_eq, h0] with ω hc1 hc2 hcI heq1 heq2 h0ω
    have hSI_fin :=
      runningSupNorm_ne_top_of_continuous (X := fun s ω ↦ In s ω - Im s ω) (T := T) hcI
    set SI : ℝ := (runningSupNorm (fun t ω ↦ In t ω - Im t ω) T ω).toReal
    have hgron := integral_gronwall_of_continuousOn (abs_nonneg b)
      ((hc1.sub hc2).abs.comp continuous_real_toNNReal).continuousOn (A := SI) (T := (T : ℝ))
      fun t ht ↦ by
        have hii1 : IntervalIntegrable (fun u : ℝ ↦ b * Xn u.toNNReal ω + c) volume 0 t :=
          ((continuous_const.mul (hc1.comp continuous_real_toNNReal)).add
            continuous_const).intervalIntegrable 0 t
        have hii2 : IntervalIntegrable (fun u : ℝ ↦ b * Xm u.toNNReal ω + c) volume 0 t :=
          ((continuous_const.mul (hc2.comp continuous_real_toNNReal)).add
            continuous_const).intervalIntegrable 0 t
        have h1 := heq1 t.toNNReal; have h2 := heq2 t.toNNReal
        rw [Real.coe_toNNReal t ht.1] at h1 h2
        have hsub_int : (∫ u in (0 : ℝ)..t, (b * Xn u.toNNReal ω + c)) -
            (∫ u in (0 : ℝ)..t, (b * Xm u.toNNReal ω + c)) =
            b * ∫ u in (0 : ℝ)..t, (Xn u.toNNReal ω - Xm u.toNNReal ω) := by
          rw [← intervalIntegral.integral_sub hii1 hii2, ← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring
        dsimp only [Function.comp_apply, Pi.sub_apply]
        rw [show Xn t.toNNReal ω - Xm t.toNNReal ω =
          b * (∫ u in (0 : ℝ)..t, (Xn u.toNNReal ω - Xm u.toNNReal ω)) +
            (In t.toNNReal ω - Im t.toNNReal ω) by rw [h1, h2, h0ω]; linarith]
        have hI_le := abs_le_runningSupNorm_toReal (X := fun s ω ↦ In s ω - Im s ω) hcI ht
        have hint_abs : |b * ∫ u in (0 : ℝ)..t, (Xn u.toNNReal ω - Xm u.toNNReal ω)| ≤
            |b| * ∫ u in (0 : ℝ)..t, |Xn u.toNNReal ω - Xm u.toNNReal ω| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            (intervalIntegral.abs_integral_le_integral_abs ht.1) (abs_nonneg b)
        exact (abs_add_le _ _).trans (by linarith)
    rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
    set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
    have hq_le := hgron (q : ℝ) ⟨q.coe_nonneg, NNReal.coe_le_coe.mpr hp⟩
    simp only [Function.comp_apply, Pi.sub_apply, Real.toNNReal_coe] at hq_le
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_le_ofReal ((hq_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hp) (abs_nonneg b)))
      ENNReal.toReal_nonneg)).trans_eq (mul_comm _ _))).trans_eq
      (by rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hSI_fin])
  have hsup_sq : ∫⁻ ω, (runningSupNorm (Xn - Xm) T ω) ^ 2 ∂P ≤
      ENNReal.ofReal (Real.exp (2 * |b| * (T : ℝ))) *
        ∫⁻ ω, (runningSupNorm (fun t ω ↦ In t ω - Im t ω) T ω) ^ 2 ∂P :=
    (lintegral_mono_ae (hpath.mono fun _ h ↦ pow_le_pow_left h 2)).trans_eq
      ((lintegral_congr fun _ ↦ by
        rw [mul_pow, ← ENNReal.ofReal_pow (Real.exp_pos _).le, sq, ← Real.exp_add]
        congr 2; ring).trans (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top))
  have hprod_le : ∫⁻ p, ‖regSigma a n (Xn p.1 p.2) - regSigma a m (Xm p.1 p.2)‖ₑ ^ 2
        ∂((timeMeasure T).prod P) ≤
      ENNReal.ofReal ((T : ℝ) * (2 * a * δ + (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)))) := by
    have hm : Measurable (fun p : ℝ≥0 × Ω ↦
        ‖regSigma a n (Xn p.1 p.2) - regSigma a m (Xm p.1 p.2)‖ₑ ^ 2) :=
      ((hσ_sub.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const 2
    rw [lintegral_prod _ hm.aemeasurable]
    refine (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ ?_)).trans_eq (by
      rw [lintegral_const, timeMeasure_univ, mul_comm, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul T.coe_nonneg])
    have habs_int : Integrable (fun ω ↦ |Xn s ω - Xm s ω|) P :=
      (((hXn.memLp_eval s).sub (hXm.memLp_eval s)).integrable one_le_two).norm
    refine ((lintegral_mono (g := fun ω ↦ ENNReal.ofReal (2 * a) * ENNReal.ofReal |Xn s ω - Xm s ω|
        + ENNReal.ofReal (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1))) fun ω ↦ by
      dsimp only
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (sq_sqrt_max_add_sub_le ha (by positivity) (by positivity) (Xn s ω) (Xm s ω))).trans_eq (by
      rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const, measure_univ, mul_one,
        ← ofReal_integral_eq_lintegral_ofReal habs_int (.of_forall fun _ ↦ abs_nonneg _)])).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    gcongr; exact hL1 s hs.2
  refine (hsup_sq.trans (mul_le_mul' le_rfl (hdoob.trans
    (mul_le_mul' le_rfl hprod_le)))).trans_eq ?_
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
private lemma ito_tendstoInMeasure_of_regSeq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a : ℝ} (ha : 0 ≤ a)
    {idx : ℕ → ℕ} (hidx : ∀ k, k ≤ idx k) {Xseq Iseq : ℕ → ℝ≥0 → Ω → ℝ} {X I : ℝ≥0 → Ω → ℝ}
    (hXseq_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ Xseq k t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσk_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ regSigma a (idx k) (Xseq k s ω)))
    (hσ_bi : BrownianIntegrable ℱ P (fun s ω ↦ Real.sqrt (2 * a * max (X s ω) 0)))
    (hIk : ∀ k, IsItoIntegral ℱ P W (fun s ω ↦ regSigma a (idx k) (Xseq k s ω)) (Iseq k))
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ Real.sqrt (2 * a * max (X s ω) 0)) I)
    {t : ℝ≥0} {K : ℕ} (hK : ∀ k ≥ K, ∫⁻ ω, (runningSupNorm (Xseq k - X) t ω) ^ 2 ∂P ≤
      ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ k)) :
    TendstoInMeasure P (fun k ↦ Iseq k t) atTop (I t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hL2_0 : Tendsto (fun k ↦ ∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have hbd : ∀ k ≥ K, ∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (4 * (t : ℝ) * (10 * a * (1 / 2 : ℝ) ^ k + 1 / ((k : ℝ) + 1))) :=
      fun k hk ↦ by
      have hσ_sub := bi_sub (hσk_bi k) hσ_bi
      have hI_sub := (hIk k).sub hI
      have hdoob := (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_sub hI_sub).2.2.2 t
      have hstep1 := lintegral_mono_ae (μ := P) (hI_sub.ae_continuous.mono fun ω hω ↦
        pow_le_pow_left (le_runningSupNorm_of_continuous (X := fun s ω ↦ Iseq k s ω - I s ω)
          (s := t) (T := t) hω le_rfl) 2)
      have hprod := lintegral_prod_symm (μ := timeMeasure t) (ν := P)
        (fun p ↦ ‖regSigma a (idx k) (Xseq k p.1 p.2) -
          Real.sqrt (2 * a * max (X p.1 p.2) 0)‖ₑ ^ 2)
        (((hσ_sub.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const
          2).aemeasurable
      rw [hprod] at hdoob
      have hinner : ∀ᵐ ω ∂P,
          ∫⁻ s, ‖regSigma a (idx k) (Xseq k s ω) - Real.sqrt (2 * a * max (X s ω) 0)‖ₑ ^ 2
            ∂timeMeasure t ≤ (t : ℝ≥0∞) * (ENNReal.ofReal (2 * a) * runningSupNorm (Xseq k - X) t ω
              + ENNReal.ofReal (1 / ((k : ℝ) + 1))) :=
        ((hXseq_cont k).and hX_cont).mono fun ω hc ↦ by
          refine (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ ?_)).trans_eq
            (by rw [lintegral_const, timeMeasure_univ, mul_comm])
          have hidx_le : (1 : ℝ) / ((idx k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by gcongr; exact hidx k)
          have hsq := sq_sqrt_max_add_sub_le ha (by positivity : (0 : ℝ) ≤ 1 / ((idx k : ℝ) + 1))
            le_rfl (Xseq k s ω) (X s ω); rw [add_zero, add_zero] at hsq
          have h1 : ‖regSigma a (idx k) (Xseq k s ω) - Real.sqrt (2 * a * max (X s ω) 0)‖ₑ ^ 2 ≤
              ENNReal.ofReal (2 * a) * ‖(Xseq k - X) s ω‖ₑ + ENNReal.ofReal (1 / ((k : ℝ) +
                1)) := by
            rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
              ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (hsq.trans (by simp only [Pi.sub_apply]; linarith))
          exact h1.trans (add_le_add (mul_le_mul' le_rfl (le_runningSupNorm_of_continuous
            (X := Xseq k - X) (hc.1.sub hc.2) hs.2)) le_rfl)
      have hsup_l1 : ∫⁻ ω, runningSupNorm (Xseq k - X) t ω ∂P ≤
          ENNReal.ofReal (5 * (1 / 2 : ℝ) ^ k) := by
        refine ((lintegral_mono fun ω ↦ ennreal_le_half_pow_add_sq k _).trans_eq (by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top])).trans ?_
        refine (add_le_add le_rfl (mul_le_mul' le_rfl (hK k hk))).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; have h24 : (2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = (1 / 2 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        linarith [show (2 : ℝ) ^ k * (4 * (1 / 4 : ℝ) ^ k) =
          4 * ((2 : ℝ) ^ k * (1 / 4 : ℝ) ^ k) by ring]
      refine ((hstep1.trans hdoob).trans (mul_le_mul' le_rfl (lintegral_mono_ae hinner))).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
        mul_one, ← mul_assoc]
      refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hsup_l1) le_rfl)).trans_eq ?_
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (10 * a)).add
        tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (4 * (t : ℝ))))
      (.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨K, hbd⟩)
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) ?_
  have heq : (fun k ↦ eLpNorm (Iseq k t - I t) 2 P) =
      fun k ↦ (∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P) ^ (1 / 2 : ℝ) := funext fun k ↦ by
    have hm :=
      ((properties_of_isItoIntegral_brownianIntegrable hW hcW (hσk_bi k) (hIk k)).2.1 t).sub
        ((properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_bi hI).2.1 t)
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm.aestronglyMeasurable]
    simp [ENNReal.toReal_ofNat]
  rw [heq]; simpa [Function.comp_def] using
    (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ)) |>.tendsto 0).comp hL2_0
private lemma regSDE_cauchy_l2 {a b c : ℝ} (ha : 0 ≤ a) {ξ : Ω → ℝ} {Xr Ir : ℕ → ℝ≥0 → Ω → ℝ}
    (hXr : ∀ n, IsL2ItoProcess ℱ W P (Xr n) (fun t ω ↦ b * Xr n t ω + c)
      (fun t ω ↦ regSigma a n (Xr n t ω)))
    (hIr : ∀ n, IsItoIntegral ℱ P W (fun t ω ↦ regSigma a n (Xr n t ω)) (Ir n))
    (hXr0 : ∀ n, ∀ᵐ ω ∂P, Xr n 0 ω = ξ ω)
    (hXr_eq : ∀ n, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Xr n t ω = Xr n 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * Xr n u.toNNReal ω + c)) + Ir n t ω)
    (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      ∫⁻ ω, (runningSupNorm (Xr n - Xr m) T ω) ^ 2 ∂P ≤ ENNReal.ofReal ε := by
  set C0 : ℝ := 4 * Real.exp (2 * |b| * (T : ℝ)) * (T : ℝ) + 1
  set δ : ℝ := ε / (2 * (2 * a + 1) * C0)
  have hC0_pos : 0 < C0 := by positivity
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp
    ((yw_error_tendsto_zero a b T).eventually (eventually_lt_nhds (half_pos hδ_pos)))
  let k : ℕ := max 1 k₀; have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hk_lt := hk₀ k (le_max_right 1 k₀)
  set Mk : ℝ := (1 / (2 * (ywNorm k * ywA k))) * (T : ℝ) * Real.exp (|b| * (T : ℝ)) + 1
  have hMk_pos : 0 < Mk := by have := ywNorm_pos hk1; have := ywA_pos k; positivity
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (eventually_lt_nhds (show 0 < min (δ / (4 * Mk)) (ε / (4 * C0)) by positivity)))
  refine ⟨N₁, fun n hn m hm ↦ ?_⟩
  have hn1 := (hN₁ n hn).trans_le (min_le_left _ _); have hm1 :=
    (hN₁ m hm).trans_le (min_le_left _ _)
  have hn2 := (hN₁ n hn).trans_le (min_le_right _ _)
  have hm2 := (hN₁ m hm).trans_le (min_le_right _ _)
  have h0nm : ∀ᵐ ω ∂P, Xr n 0 ω = Xr m 0 ω :=
    ((hXr0 n).and (hXr0 m)).mono fun _ h ↦ h.1.trans h.2.symm
  have hL1 : ∀ s : ℝ≥0, s ≤ T → ∫ ω, |Xr n s ω - Xr m s ω| ∂P ≤ δ := fun s hs ↦ by
    have h1 := yw_l1_bound_of_itoProcess ha (by positivity) (by fun_prop) (by fun_prop)
      (sq_sqrt_max_add_sub_le ha (by positivity) (by positivity))
      (hXr n) (hXr m) h0nm T hk1 (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
    simp only [Real.toNNReal_coe] at h1
    have hq1 : δ / (4 * Mk) + δ / (4 * Mk) = δ / (2 * Mk) := by ring
    have h2 : ((1 / (2 * (ywNorm k * ywA k))) * (T : ℝ) * Real.exp (|b| * (T : ℝ))) *
        (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) ≤ δ / 2 :=
      (mul_le_mul (by dsimp only [Mk]; linarith) (by linarith) (by positivity) hMk_pos.le).trans_eq
        (by field_simp [hMk_pos.ne'])
    linarith
  refine (l2_sup_bound_of_l1_bound ha (hXr n) (hXr m) (hIr n) (hIr m)
    (hXr_eq n) (hXr_eq m) h0nm T hδ_pos.le hL1).trans (ENNReal.ofReal_le_ofReal ?_)
  have h2a_le : 2 * a * δ ≤ ε / (2 * C0) :=
    (by nlinarith [hδ_pos] : 2 * a * δ ≤ (2 * a + 1) * δ).trans_eq
      (by dsimp only [δ]; field_simp [(by positivity : (2 * a + 1) ≠ 0), hC0_pos.ne'])
  have hq2 : ε / (4 * C0) + ε / (4 * C0) = ε / (2 * C0) := by ring
  have hsum_le : 2 * a * δ + (1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) ≤ ε / C0 := by
    have hq3 : ε / (2 * C0) + ε / (2 * C0) = ε / C0 := by ring
    linarith
  exact (mul_le_mul (by dsimp only [C0]; linarith) hsum_le (by positivity) hC0_pos.le).trans_eq
    (mul_div_cancel₀ ε hC0_pos.ne')
private lemma ae_eventually_geometric_sup [IsProbabilityMeasure P] {Xseq : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_adp : ∀ k, StronglyAdapted ℱ (Xseq k)) (N : ℕ)
    (hgeom : ∀ k ≥ N, ∫⁻ ω, (runningSupNorm (Xseq (k + 1) - Xseq k) N ω) ^ 2 ∂P ≤
      ENNReal.ofReal ((1 / 16 : ℝ) ^ k)) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop,
      runningSupNorm (Xseq (k + 1) - Xseq k) N ω ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
  let E : ℕ → Set Ω := fun k ↦
    {ω | ENNReal.ofReal ((1 / 2 : ℝ) ^ k) < runningSupNorm (Xseq (k + 1) - Xseq k) N ω}
  have hbound : ∀ k : ℕ, P (E k) ≤ ENNReal.ofReal ((4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k) := fun k ↦ by
    by_cases hk : N ≤ k
    · have hms := ((measurable_runningSupNorm ((hX_adp (k + 1)).sub (hX_adp k)) N).mono
        (ℱ.le N) le_rfl).pow_const 2
      have hmark := (mul_le_mul' le_rfl (measure_mono (show E k ⊆
          {ω | (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) ^ 2 ≤
            (runningSupNorm (Xseq (k + 1) - Xseq k) N ω) ^ 2} from fun _ hω ↦
          Set.mem_ofPred.mpr (pow_le_pow_left (le_of_lt (Set.mem_ofPred.mp hω)) 2)))).trans
        ((mul_meas_ge_le_lintegral₀ hms.aemeasurable _).trans (hgeom k hk))
      rw [← ENNReal.ofReal_pow (by positivity), show ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k by
          rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num,
        show (1 / 16 : ℝ) ^ k = (1 / 4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k by rw [← mul_pow]; norm_num,
        ENNReal.ofReal_mul (by positivity)] at hmark
      exact ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top).mp hmark).trans (ENNReal.ofReal_le_ofReal
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
    · push Not at hk; refine (prob_le_one (μ := P) (s := E k)).trans (by
        rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (4 : ℝ) ^ k * (1 / 4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        nlinarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hk.le,
          pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k])
  have hsum : (∑' k : ℕ, P (E k)) ≠ ⊤ :=
    ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k : ℕ, (4 : ℝ) ^ N * (1 / 4 : ℝ) ^ k))
      ENNReal.ofReal_ne_top (by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
        exact tsum_le_tsum hbound)
  exact (ae_eventually_notMem hsum).mono fun _ hω ↦ hω.mono fun _ hk ↦ not_lt.mp hk
private lemma drift_tendsto_of_unif (b c : ℝ) {Xseq : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hXseq_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ Xseq k t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X t ω) atTop (Icc (0 : ℝ≥0) N))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ u in (0 : ℝ)..(t : ℝ), (b * Xseq k u.toNNReal ω + c)) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), (b * X u.toNNReal ω + c))) := by
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [hX_unif, ae_all_iff.mpr hXseq_cont, hX_cont] with ω hωu hωc hωX
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hωu N))
    (ε / (|b| * (t : ℝ) + 1)) (div_pos hε (by positivity)))
  refine ⟨M₀, fun k hk ↦ ?_⟩
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ b * Xseq k u.toNNReal ω + c) volume 0 (t : ℝ) :=
    ((continuous_const.mul ((hωc k).comp continuous_real_toNNReal)).add
      continuous_const).intervalIntegrable 0 (t : ℝ)
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ b * X u.toNNReal ω + c) volume 0 (t : ℝ) :=
    ((continuous_const.mul (hωX.comp continuous_real_toNNReal)).add
      continuous_const).intervalIntegrable 0 (t : ℝ)
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  have hle2 := (intervalIntegral.integral_mono_on t.coe_nonneg (hi1.sub hi2).abs
    intervalIntegrable_const fun u hu ↦ by
      have hdist := hM₀ k hk u.toNNReal ⟨bot_le, (show u.toNNReal ≤ t from by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]; exact hu.2).trans hN⟩
      rw [dist_comm, Real.dist_eq] at hdist
      rw [show (b * Xseq k u.toNNReal ω + c) - (b * X u.toNNReal ω + c) =
        b * (Xseq k u.toNNReal ω - X u.toNNReal ω) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_left hdist.le (abs_nonneg b)).trans_eq
    (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul])
  exact ((intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg).trans hle2).trans_lt (by
    have hfrac : |b| * (t : ℝ) / (|b| * (t : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    rw [show (t : ℝ) * (|b| * (ε / (|b| * (t : ℝ) + 1))) =
      ε * (|b| * (t : ℝ) / (|b| * (t : ℝ) + 1)) by ring]; nlinarith)

/-- **Strong existence** for the Feller branching / CIR / squared Bessel SDE: given an almost
surely continuous filtered pre-Brownian motion $(\mathcal{F}, W, P)$, parameters $a \ge 0$ and
$b, c \in \mathbb{R}$, and an $\mathcal{F}_0$-measurable square-integrable initial condition $\xi$,
there exists a solution $X$ to `ProbabilityTheory.IsFellerBranchingSDE` with $X_0 = \xi$ a.s. -/
theorem exists_isFellerBranchingSDE (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b c : ℝ} (ha : 0 ≤ a) {ξ : Ω → ℝ}
    (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_mem : MemLp ξ 2 P) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a b c X ∧ (∀ᵐ ω ∂P, X 0 ω = ξ ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hex_reg : ∀ n : ℕ, ∃ (X I : ℝ≥0 → Ω → ℝ),
      IsL2ItoProcess ℱ W P X (fun t ω ↦ b * X t ω + c) (fun t ω ↦ regSigma a n (X t ω)) ∧
      IsItoIntegral ℱ P W (fun t ω ↦ regSigma a n (X t ω)) I ∧ (∀ᵐ ω ∂P, X 0 ω = ξ ω) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X t ω = X 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * X u.toNNReal ω + c)) + I t ω) := fun n ↦ by
    obtain ⟨X, I, hpred, hcont, _, hμ_bi, hσ_bi, hI, hSDE⟩ := exists_lipschitz_itoSDE hW hcW
      ⟨max |b| (a * Real.sqrt ((n : ℝ) + 1)), le_max_of_le_left (abs_nonneg b),
        fun x y ↦ by
          rw [show (b * x + c) - (b * y + c) = b * (x - y) by ring, abs_mul]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _),
        fun x y ↦ (regSigma_lipschitz ha n x y).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))⟩ hξ_meas hξ_mem
    have hX0 : ∀ᵐ ω ∂P, X 0 ω = ξ ω :=
      (hSDE.and (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_bi hI).1).mono
        fun _ ⟨h1, h2⟩ ↦ by simpa [h2] using h1 0
    have hSDE' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X t ω = X 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * X u.toNNReal ω + c)) + I t ω :=
      (hSDE.and hX0).mono fun _ ⟨h1, h2⟩ t ↦ by rw [h2]; exact h1 t
    exact ⟨X, I, ⟨hW, hcW, hpred, hcont, hξ_mem.ae_eq (hX0.mono fun _ h ↦ h.symm),
      hμ_bi, hσ_bi, ⟨I, hI, hSDE'⟩⟩, hI, hX0, hSDE'⟩
  choose Xr Ir hXr hIr hXr0 hXr_eq using hex_reg
  choose M hM using fun k : ℕ ↦ regSDE_cauchy_l2 ha hXr hIr hXr0 hXr_eq ((k + 1 : ℕ) : ℝ≥0)
    (by positivity : (0 : ℝ) < (1 / 16) ^ k)
  let idx : ℕ → ℕ := Nat.rec (M 0) (fun k prev ↦ max (prev + 1) (M (k + 1)))
  have hidx_ge : ∀ k, k ≤ idx k := fun k ↦ by
    induction k with | zero => exact Nat.zero_le _ | succ k ih =>
      exact (Nat.succ_le_succ ih).trans (le_max_left _ _)
  have hidx_M : ∀ k, M k ≤ idx k := fun k ↦ by
    cases k with | zero => rfl | succ k => exact le_max_right _ _
  let Xseq : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ Xr (idx k)
  let Iseq : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ Ir (idx k)
  have hgeom_T : ∀ (T : ℝ≥0) (k : ℕ), T ≤ ((k + 1 : ℕ) : ℝ≥0) →
      ∫⁻ ω, (runningSupNorm (Xseq (k + 1) - Xseq k) T ω) ^ 2 ∂P ≤
        ENNReal.ofReal ((1 / 16 : ℝ) ^ k) := fun T k hTk ↦
    (lintegral_mono fun ω ↦ pow_le_pow_left (by
      rw [runningSupNorm_apply, runningSupNorm_apply]
      exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p (hp.trans hTk) le_rfl) 2).trans
      (hM k (idx (k + 1)) ((hidx_M k).trans ((Nat.le_succ _).trans (le_max_left _ _)))
        (idx k) (hidx_M k))
  let X₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    EReal.toReal (Filter.limsup (fun k ↦ (Xseq k t ω : EReal)) atTop)
  have hX₀_adp : StronglyAdapted ℱ X₀ := fun t ↦
    (measurable_ereal_toReal.comp (Measurable.limsup fun k ↦ measurable_coe_real_ereal.comp
      ((hXr (idx k)).isStronglyPredictable_X.stronglyAdapted t).measurable)).stronglyMeasurable
  have hX₀_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X₀ t ω) atTop (Icc (0 : ℝ≥0) N) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hXr (idx k)).ae_continuous_X,
      ae_all_iff.mpr fun N ↦ ae_eventually_geometric_sup
        (fun k ↦ (hXr (idx k)).isStronglyPredictable_X.stronglyAdapted) N
        fun k hk ↦ hgeom_T N k (by exact_mod_cast hk.trans (Nat.le_succ k))] with ω hωc hωu N
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hωu N)
    refine tendstoUniformlyOn_of_geometric_diff (M := M₀) fun m hm t ht ↦ ?_
    have h1 := (le_runningSupNorm_of_continuous (X := Xseq (m + 1) - Xseq m)
      ((hωc (m + 1)).sub (hωc m)) ht.2).trans (hM₀ m hm)
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hX₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₀ t ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (hXr (idx k)).ae_continuous_X, hX₀_unif] with ω hωc hωl
    rw [continuous_iff_continuousAt]; intro t; obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
    exact ((hωl N).continuousOn (.of_forall fun k ↦ (hωc k).continuousOn)).continuousAt
      (mem_nhds_iff.mpr ⟨Set.Iio (N : ℝ≥0), fun _ hx ↦ ⟨bot_le, hx.le⟩, isOpen_Iio,
        by exact_mod_cast hN⟩)
  obtain ⟨X, hX_loc, hX_indist⟩ :=
    hX₀_adp.exists_locallyBrownianIntegrable_indist_of_ae_continuous hX₀_cont
  have hX_pred : IsStronglyPredictable ℱ X := hX_loc.isStronglyPredictable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) :=
    (hX₀_cont.and hX_indist).mono fun _ h ↦ h.1.congr fun t ↦ (h.2 t).symm
  have hX_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X t ω) atTop (Icc (0 : ℝ≥0) N) :=
    (hX₀_unif.and hX_indist).mono fun _ h N ↦ (h.1 N).congr_right fun t _ ↦ (h.2 t).symm
  have htail_L2 : ∀ T : ℝ≥0, ∃ K : ℕ, ∀ k ≥ K, ∫⁻ ω, (runningSupNorm (Xseq k - X) T ω) ^ 2 ∂P ≤
        ENNReal.ofReal (4 * (1 / 4 : ℝ) ^ k) := fun T ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge T
    exact ⟨N, fun k hk ↦ lintegral_sq_runningSupNorm_tail_le
      (fun m ↦ (hXr (idx m)).isStronglyPredictable_X.stronglyAdapted)
      (hX_unif.mono fun ω hω t ht ↦ (hω N).tendsto_at ⟨bot_le, ht.trans hN⟩) (fun n hn ↦
        (hgeom_T T n (hN.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))).trans
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) (by norm_num) n))) hk⟩
  have hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤ := fun T ↦ by
    obtain ⟨K, hK⟩ := htail_L2 T
    have htri : ∀ ω, runningSupNorm X T ω ≤
        runningSupNorm (Xseq K) T ω + runningSupNorm (Xseq K - X) T ω := fun ω ↦ by
      simpa only [sub_sub_cancel] using runningSupNorm_sub_le (Xseq K) (Xseq K - X) T ω
    have hm1 := ((measurable_runningSupNorm
      (hXr (idx K)).isStronglyPredictable_X.stronglyAdapted T).mono (ℱ.le T) le_rfl).pow_const 2
    refine (lintegral_mono fun ω ↦ (pow_le_pow_left (htri ω) 2).trans
      (add_sq_le_two_ennreal _ _)).trans_lt ?_
    rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm1]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr
      ⟨(hXr (idx K)).lintegral_sq_runningSupNorm_lt_top T,
        (hK K le_rfl).trans_lt ENNReal.ofReal_lt_top⟩)
  have hμX_bi : BrownianIntegrable ℱ P (fun t ω ↦ b * X t ω + c) :=
    bi_comp_of_linear_growth hX_pred hX_cont hX_sup (g := fun x ↦ b * x + c) (by fun_prop)
      (A := |b| + |c|) fun x ↦ (abs_add_le (b * x) c).trans
        (by rw [abs_mul]; nlinarith [abs_nonneg b, abs_nonneg c, abs_nonneg x])
  have hσX_bi : BrownianIntegrable ℱ P (fun t ω ↦ Real.sqrt (2 * a * max (X t ω) 0)) :=
    bi_comp_of_linear_growth hX_pred hX_cont hX_sup (g := fun x ↦ Real.sqrt (2 * a * max x 0))
      (by fun_prop) (A := Real.sqrt (2 * a)) fun x ↦ by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
        refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (show max x 0 ≤ (1 + |x|) ^ 2 by
          rcases le_total x 0 with hx | hx
          · rw [max_eq_right hx]; positivity
          · rw [max_eq_left hx, abs_of_nonneg hx]; nlinarith [sq_nonneg x])
          (by positivity))).trans_eq (by rw [Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by positivity)])
  obtain ⟨I, hI_ito, _, _, _, _, _, _, _⟩ :=
    exists_isItoIntegral_of_brownianIntegrable hW hcW hσX_bi
  have hX0 : ∀ᵐ ω ∂P, X 0 ω = ξ ω := by
    filter_upwards [hX_unif, ae_all_iff.mpr fun k ↦ hXr0 (idx k)] with ω hωu hω0
    have h1 := (hωu 0).tendsto_at (by simp : (0 : ℝ≥0) ∈ Icc (0 : ℝ≥0) ((0 : ℕ) : ℝ≥0))
    rw [show (fun k ↦ Xseq k 0 ω) = fun _ ↦ ξ ω from funext fun k ↦ hω0 k] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hSDE : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = X 0 ω + (∫ u in (0 : ℝ)..(t : ℝ), (b * X u.toNNReal ω + c)) + I t ω := by
    refine indist_of_forall_ae_eq hX_cont
      ((hX_cont.and hI_ito.ae_continuous).mono fun ω ⟨hcX, hcI⟩ ↦
        (continuous_const.add ((intervalIntegral.continuous_primitive (fun u v ↦
          ((continuous_const.mul (hcX.comp continuous_real_toNNReal)).add
            continuous_const).intervalIntegrable u v) 0).comp NNReal.continuous_coe)).add hcI)
      fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t; obtain ⟨K, hK⟩ := htail_L2 t
    obtain ⟨ns, hns, hI_ae⟩ := (ito_tendstoInMeasure_of_regSeq hW hcW ha hidx_ge
      (fun k ↦ (hXr (idx k)).ae_continuous_X) hX_cont
      (fun k ↦ (hXr (idx k)).brownianIntegrable_diff) hσX_bi
      (fun k ↦ hIr (idx k)) hI_ito hK).exists_seq_tendsto_ae
    filter_upwards [hX_unif, drift_tendsto_of_unif b c (fun k ↦ (hXr (idx k)).ae_continuous_X)
      hX_cont hX_unif t, hI_ae, hX0, ae_all_iff.mpr fun k ↦ hXr_eq (idx k),
      ae_all_iff.mpr fun k ↦ hXr0 (idx k)] with ω hωX hωD hωI hωX0 hωeq hω0
    have hL : Tendsto (fun j ↦ Xseq (ns j) t ω) atTop (𝓝 (X t ω)) :=
      ((hωX N).tendsto_at ⟨bot_le, hN⟩).comp hns.tendsto_atTop
    rw [show (fun j ↦ Xseq (ns j) t ω) = fun j ↦ X 0 ω +
        (∫ u in (0 : ℝ)..(t : ℝ), (b * Xseq (ns j) u.toNNReal ω + c)) + Iseq (ns j) t ω from
      funext fun j ↦ by
        have h0j : Xseq (ns j) 0 ω = X 0 ω := (hω0 (ns j)).trans hωX0.symm
        simpa only [Xseq, Iseq, h0j] using hωeq (ns j) t] at hL
    exact tendsto_nhds_unique hL ((tendsto_const_nhds.add (hωD.comp hns.tendsto_atTop)).add hωI)
  exact ⟨X, ⟨hW, hcW, hX_pred, hX_cont, hξ_mem.ae_eq (hX0.mono fun _ h ↦ h.symm),
    hμX_bi, hσX_bi, ⟨I, hI_ito, hSDE⟩⟩, hX0⟩

/-- **Strong existence with deterministic initial value** for the Feller branching SDE:
for any $x \in \mathbb{R}$, there exists a solution $X$ with $X_0 = x$ almost surely. -/
theorem exists_isFellerBranchingSDE_const (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {a b c : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    ∃ X : ℝ≥0 → Ω → ℝ, IsFellerBranchingSDE ℱ W P a b c X ∧ (∀ᵐ ω ∂P, X 0 ω = x) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  exact exists_isFellerBranchingSDE hW hcW ha stronglyMeasurable_const (memLp_const x)

end StrongExistence

end ProbabilityTheory

end
