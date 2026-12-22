module

public import PaperLib.Probability.Diffusion.SquaredBesselCIR.FellerIto
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.Process.ContinuousAE
import TauCeti.Probability.Process.TimeAverage

/-!
# Globally Lipschitz One-Dimensional Itô SDEs: Existence, Moment Bounds, and Uniqueness

Strong $L^2$ theory for 1D Itô SDEs driven by an a.s. continuous filtered pre-Brownian motion
under standard Lean axioms:
* `ProbabilityTheory.lintegral_sq_runningSupNorm_le_of_linear_growth`: uniform linear-growth
  Gronwall $L^2$ running-supremum bound independent of Lipschitz constants.
* `ProbabilityTheory.indistinguishable_of_lipschitz_itoSDE`: pathwise uniqueness for globally
  Lipschitz coefficients.
* `ProbabilityTheory.exists_lipschitz_itoSDE`: strong existence via Picard iteration.
* `ProbabilityTheory.affine_itoSDE_solution`, `ProbabilityTheory.not_zero_itoSDE_of_unit_initial`:
  base and sharpness witnesses.

## References

* Miguel González, Pedro Martín-Chávez, Inés del Puerto, *Diffusion approximation of controlled
  branching processes using limit theorems for random step processes*, arXiv:2112.09887 (2021)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Integral Gronwall, Picard factorial bound, and analytic helpers -/

section AnalyticHelpers

private lemma integral_pow_div_factorial (C t : ℝ) (k : ℕ) :
    C * ∫ u in (0 : ℝ)..t, (C * u) ^ k / (k.factorial : ℝ) =
      (C * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have h1 : (fun u : ℝ ↦ (C * u) ^ k / (k.factorial : ℝ)) =
      fun u ↦ (C ^ k / (k.factorial : ℝ)) * u ^ k := by ext u; rw [mul_pow]; ring
  rw [h1, intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero]
  have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfac, mul_pow, pow_succ]; field_simp [hk1, hkf]; push_cast; ring

private lemma mul_integral_sum_pow_div_factorial (B t : ℝ) (n : ℕ) :
    B * ∫ u in (0 : ℝ)..t, (∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ)) =
      ∑ k ∈ range n, (B * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    have hc1 : Continuous fun u : ℝ ↦ ∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ) := by fun_prop
    have hc2 : Continuous fun u : ℝ ↦ (B * u) ^ n / (n.factorial : ℝ) := by fun_prop
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t),
      mul_add, ih, integral_pow_div_factorial]

private lemma integral_gronwall_bound {g : ℝ → ℝ} {T A B M : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hmono : MonotoneOn g (Icc 0 T))
    (hbd : ∀ t ∈ Icc 0 T, g t ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, g t ≤ A + B * ∫ u in (0 : ℝ)..t, g u) :
    ∀ t ∈ Icc 0 T, g t ≤ A * Real.exp (B * t) := by
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      g t ≤ A * (∑ k ∈ range n, (B * t) ^ k / (k.factorial : ℝ)) +
        M * ((B * t) ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero => intro t ht; simpa using hbd t ht
    | succ n ih =>
      intro t ht
      have hg_int : IntervalIntegrable g volume 0 t :=
        MonotoneOn.intervalIntegrable (by
          rw [Set.uIcc_of_le ht.1]; exact hmono.mono (Icc_subset_Icc_right ht.2))
      have hc1 : Continuous fun u : ℝ ↦ A * ∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ) := by
        fun_prop
      have hc2 : Continuous fun u : ℝ ↦ M * ((B * u) ^ n / (n.factorial : ℝ)) := by fun_prop
      have hmono_int : ∫ u in (0 : ℝ)..t, g u ≤
          ∫ u in (0 : ℝ)..t, (A * (∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ)) +
            M * ((B * u) ^ n / (n.factorial : ℝ))) :=
        intervalIntegral.integral_mono_on ht.1 hg_int
          ((hc1.add hc2).intervalIntegrable 0 t) fun u hu ↦ ih u ⟨hu.1, hu.2.trans ht.2⟩
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono_int
      calc g t ≤ A + B * ∫ u in (0 : ℝ)..t, g u := hineq t ht
        _ ≤ A + B * (A * (∫ u in (0 : ℝ)..t, ∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ)) +
              M * ∫ u in (0 : ℝ)..t, (B * u) ^ n / (n.factorial : ℝ)) := by gcongr
        _ = A + A * (B * ∫ u in (0 : ℝ)..t, ∑ k ∈ range n, (B * u) ^ k / (k.factorial : ℝ)) +
              M * (B * ∫ u in (0 : ℝ)..t, (B * u) ^ n / (n.factorial : ℝ)) := by ring
        _ = _ := by
            rw [mul_integral_sum_pow_div_factorial, integral_pow_div_factorial,
              Finset.sum_range_succ']
            simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]; ring
  intro t ht
  have hle : ∀ n : ℕ, g t ≤ A * Real.exp (B * t) + M * ((B * t) ^ n / (n.factorial : ℝ)) :=
    fun n ↦ (hiter n t ht).trans (by
      have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hB ht.1) n; gcongr)
  have hlim : Tendsto (fun n : ℕ ↦ A * Real.exp (B * t) + M * ((B * t) ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (A * Real.exp (B * t))) := by
    simpa using tendsto_const_nhds.add
      ((Real.summable_pow_div_factorial (B * t)).tendsto_atTop_zero.const_mul M)
  exact ge_of_tendsto' hlim hle

private lemma iterated_integral_factorial_bound {φ : ℕ → ℝ → ℝ} {T C M : ℝ}
    (hC : 0 ≤ C) (hmono : ∀ k, MonotoneOn (φ k) (Icc 0 T))
    (h0 : ∀ t ∈ Icc 0 T, φ 0 t ≤ M)
    (hstep : ∀ k, ∀ t ∈ Icc 0 T, φ (k + 1) t ≤ C * ∫ u in (0 : ℝ)..t, φ k u) :
    ∀ k, ∀ t ∈ Icc 0 T, φ k t ≤ M * ((C * t) ^ k / (k.factorial : ℝ)) := by
  intro k; induction k with
  | zero => intro t ht; simpa using h0 t ht
  | succ k ih =>
    intro t ht
    have hφ_int : IntervalIntegrable (φ k) volume 0 t :=
      MonotoneOn.intervalIntegrable (by
        rw [Set.uIcc_of_le ht.1]; exact (hmono k).mono (Icc_subset_Icc_right ht.2))
    have hr_cont : Continuous fun u : ℝ ↦ M * ((C * u) ^ k / (k.factorial : ℝ)) := by fun_prop
    have hint := intervalIntegral.integral_mono_on ht.1 hφ_int (hr_cont.intervalIntegrable 0 t)
      fun u hu ↦ ih u ⟨hu.1, hu.2.trans ht.2⟩
    calc φ (k + 1) t ≤ C * ∫ u in (0 : ℝ)..t, φ k u := hstep k t ht
      _ ≤ C * ∫ u in (0 : ℝ)..t, M * ((C * u) ^ k / (k.factorial : ℝ)) := by gcongr
      _ = M * (C * ∫ u in (0 : ℝ)..t, (C * u) ^ k / (k.factorial : ℝ)) := by
          rw [intervalIntegral.integral_const_mul]; ring
      _ = _ := by rw [integral_pow_div_factorial]

private lemma sq_intervalIntegral_abs_le {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf1 : IntervalIntegrable (fun u ↦ |f u|) volume 0 t)
    (hf2 : IntervalIntegrable (fun u ↦ f u ^ 2) volume 0 t) :
    (∫ u in (0 : ℝ)..t, |f u|) ^ 2 ≤ t * ∫ u in (0 : ℝ)..t, f u ^ 2 := by
  rcases ht.eq_or_lt with rfl | htpos
  · simp
  · set I₁ := ∫ u in (0 : ℝ)..t, |f u|; set I₂ := ∫ u in (0 : ℝ)..t, f u ^ 2; set c := I₁ / t
    have hnn : 0 ≤ ∫ u in (0 : ℝ)..t, (|f u| - c) ^ 2 :=
      intervalIntegral.integral_nonneg ht fun _ _ ↦ sq_nonneg _
    rw [show (fun u ↦ (|f u| - c) ^ 2) = fun u ↦ f u ^ 2 - 2 * c * |f u| + c ^ 2 from
        funext fun u ↦ by rw [sub_sq, sq_abs]; ring,
      intervalIntegral.integral_add (hf2.sub (hf1.const_mul (2 * c))) intervalIntegrable_const,
      intervalIntegral.integral_sub hf2 (hf1.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul] at hnn
    have hmul : 0 ≤ t * (I₂ - 2 * c * I₁ + t * c ^ 2) := mul_nonneg ht hnn
    have halg : t * (I₂ - 2 * c * I₁ + t * c ^ 2) = t * I₂ - I₁ ^ 2 := by
      dsimp only [c]; field_simp [htpos.ne']; ring
    linarith

private lemma add_sq_le_two_mul_ennreal (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      rw [← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
        ← ENNReal.coe_add, ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe,
        ← NNReal.coe_le_coe]
      push_cast; nlinarith [sq_nonneg ((a : ℝ) - b)]

private lemma add3_sq_le_three_mul_ennreal (a b c : ℝ≥0∞) :
    (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  induction a using ENNReal.recTopCoe with
  | top => simp
  | coe a =>
    induction b using ENNReal.recTopCoe with
    | top => simp
    | coe b =>
      induction c using ENNReal.recTopCoe with
      | top => simp
      | coe c =>
        rw [← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_pow, ← ENNReal.coe_pow,
          ← ENNReal.coe_pow, ← ENNReal.coe_pow, ← ENNReal.coe_add, ← ENNReal.coe_add,
          ← ENNReal.coe_ofNat, ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        push_cast
        nlinarith [sq_nonneg ((a : ℝ) - b), sq_nonneg ((b : ℝ) - c), sq_nonneg ((c : ℝ) - a)]

private lemma sum_range_sq_le_weighted_ennreal (a : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ range n, a i) ^ 2 ≤ ∑ i ∈ range n, (2 : ℝ≥0∞) ^ (i + 1) * a i ^ 2 := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ', add_comm (∑ i ∈ range n, a (i + 1)) (a 0)]
    calc (a 0 + ∑ i ∈ range n, a (i + 1)) ^ 2
        ≤ 2 * (a 0 ^ 2 + (∑ i ∈ range n, a (i + 1)) ^ 2) := add_sq_le_two_mul_ennreal _ _
      _ ≤ 2 * (a 0 ^ 2 + ∑ i ∈ range n, (2 : ℝ≥0∞) ^ (i + 1) * a (i + 1) ^ 2) := by
          gcongr; exact ih (fun i ↦ a (i + 1))
      _ = (∑ i ∈ range n, (2 : ℝ≥0∞) ^ (i + 1 + 1) * a (i + 1) ^ 2) +
            (2 : ℝ≥0∞) ^ (0 + 1) * a 0 ^ 2 := by
          rw [mul_add, Finset.mul_sum, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← pow_succ']
          · simp

private lemma tendstoUniformlyOn_of_geometric_diff {f : ℕ → ℝ≥0 → ℝ} {S : Set ℝ≥0} {M : ℕ}
    (hdiff : ∀ m ≥ M, ∀ t ∈ S, |f (m + 1) t - f m t| ≤ (1 / 2 : ℝ) ^ m) :
    TendstoUniformlyOn f
      (fun t ↦ EReal.toReal (Filter.limsup (fun m ↦ (f m t : EReal)) atTop)) atTop S := by
  have htail : ∀ m ≥ M, ∀ k : ℕ, ∀ t ∈ S, |f (m + k) t - f m t| ≤ 2 * (1 / 2 : ℝ) ^ m := by
    intro m hm k t ht
    have htele : |f (m + k) t - f m t| ≤ ∑ i ∈ range k, |f (m + i + 1) t - f (m + i) t| := by
      induction k with
      | zero => simp
      | succ r ihr =>
        rw [Finset.sum_range_succ, ← Nat.add_assoc]
        linarith [abs_sub_le (f (m + r + 1) t) (f (m + r) t) (f m t)]
    have hgeom : ∑ i ∈ range k, (1 / 2 : ℝ) ^ (m + i) ≤ 2 * (1 / 2 : ℝ) ^ m := by
      rw [show (∑ i ∈ range k, (1 / 2 : ℝ) ^ (m + i)) =
          (1 / 2 : ℝ) ^ m * ∑ i ∈ range k, (1 / 2 : ℝ) ^ i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_add _ _ _,
        geom_sum_eq (by norm_num)]
      have heq : ((1 / 2 : ℝ) ^ k - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ k) := by ring
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m,
        pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    exact htele.trans ((Finset.sum_le_sum fun i _ ↦
      hdiff (m + i) (hm.trans (Nat.le_add_right m i)) t ht).trans hgeom)
  have hlim_eq : ∀ t ∈ S, Tendsto (fun m ↦ f m t) atTop
      (𝓝 (EReal.toReal (Filter.limsup (fun m ↦ (f m t : EReal)) atTop))) := fun t ht ↦ by
    have hc : CauchySeq (fun m ↦ f m t) := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ :=
        exists_pow_lt_of_lt_one (by linarith : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨max M K, fun i hi j hj ↦ ?_⟩
      have hmi := htail (max M K) (le_max_left _ _) (i - max M K) t ht
      have hmj := htail (max M K) (le_max_left _ _) (j - max M K) t ht
      rw [Nat.add_sub_of_le hi] at hmi; rw [Nat.add_sub_of_le hj] at hmj
      have hpow : (1 / 2 : ℝ) ^ max M K ≤ (1 / 2 : ℝ) ^ K :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right _ _)
      rw [Real.dist_eq]
      linarith [abs_sub_le (f i t) (f (max M K) t) (f j t), abs_sub_comm (f j t) (f (max M K) t)]
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    have hls : Filter.limsup (fun m ↦ (f m t : EReal)) atTop = (L : EReal) :=
      ((continuous_coe_real_ereal.tendsto L).comp hL).limsup_eq
    simpa [hls] using hL
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop (max M K)] with m hm t ht
  have hdist_lim : Tendsto (fun k ↦ |f (m + k) t - f m t|) atTop
      (𝓝 |EReal.toReal (Filter.limsup (fun j ↦ (f j t : EReal)) atTop) - f m t|) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _).comp
      ((hlim_eq t ht).comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat m))
  have hle := le_of_tendsto' hdist_lim fun k ↦ htail m ((le_max_left _ _).trans hm) k t ht
  have hpow : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ K :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ((le_max_right _ _).trans hm)
  rw [Real.dist_eq]; linarith

private lemma timeMeasure_map_coe (t : ℝ≥0) :
    (timeMeasure t).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) (t : ℝ)) := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  rw [timeMeasure_def]
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by ext s; simp
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    hemb.map_comap, NNReal.range_coe,
    Measure.restrict_restrict_of_subset fun x (hx : x ∈ Ioc (0 : ℝ) (t : ℝ)) ↦ hx.1.le]

private lemma integral_timeMeasure_eq_interval {g : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s, g s ∂timeMeasure t = ∫ r in (0 : ℝ)..(t : ℝ), g r.toNNReal := by
  have him := NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map
    (μ := timeMeasure t) (g := fun r : ℝ ↦ g r.toNNReal)
  rw [timeMeasure_map_coe] at him
  rw [intervalIntegral.integral_of_le t.coe_nonneg, him]
  exact integral_congr_ae (.of_forall fun s ↦ by simp)

private lemma lintegral_timeMeasure_of_monotone {f : ℝ≥0 → ℝ≥0∞} (hf : Monotone f)
    {t : ℝ≥0} (hft : f t < ⊤) :
    ∫⁻ s, f s ∂timeMeasure t =
      ENNReal.ofReal (∫ u in (0 : ℝ)..(t : ℝ), (f u.toNNReal).toReal) := by
  have hint : Integrable (fun s ↦ (f s).toReal) (timeMeasure t) := by
    refine ⟨(ENNReal.measurable_toReal.comp hf.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine (lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ ?_)).trans_lt
      (by rw [lintegral_const, timeMeasure_univ]; exact ENNReal.mul_lt_top hft ENNReal.coe_lt_top)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top hft.ne (hf hs.2))]
    exact hf hs.2
  rw [← integral_timeMeasure_eq_interval (g := fun s ↦ (f s).toReal) t,
    ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ ENNReal.toReal_nonneg)]
  exact lintegral_congr_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top hft.ne (hf hs.2))).symm)

end AnalyticHelpers

/-! ### 2. Running supremum, drift-integral, and energy bounds -/

section ProcessHelpers

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma runningSupNorm_mono {X : ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    runningSupNorm X s ω ≤ runningSupNorm X t ω := by
  simp only [runningSupNorm_apply]; exact iSup₂_le fun p hp ↦ le_iSup₂_of_le p (hp.trans hst) le_rfl

private lemma runningSupNorm_le_of_forall {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {ω : Ω} {c : ℝ≥0∞}
    (h : ∀ s ≤ T, ‖X s ω‖ₑ ≤ c) : runningSupNorm X T ω ≤ c := by
  rw [runningSupNorm_apply]; exact iSup₂_le fun p hp ↦ h _ hp

private lemma runningSupNorm_sub_le_sum {X Y : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (ω : Ω) :
    runningSupNorm (X - Y) T ω ≤ runningSupNorm X T ω + runningSupNorm Y T ω := by
  rw [runningSupNorm_apply]
  refine iSup₂_le fun p hp ↦ eNorm_sub_le.trans ?_
  rw [runningSupNorm_apply, runningSupNorm_apply]
  exact add_le_add (le_iSup₂_of_le p hp le_rfl) (le_iSup₂_of_le p hp le_rfl)

private lemma lintegral_sq_runningSupNorm_sub_lt_top {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X Y : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} (hX_adp : StronglyAdapted ℱ X)
    (hX_sup : ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤)
    (hY_sup : ∫⁻ ω, (runningSupNorm Y T ω) ^ 2 ∂P < ⊤) :
    ∫⁻ ω, (runningSupNorm (X - Y) T ω) ^ 2 ∂P < ⊤ := by
  have hle : ∫⁻ ω, (runningSupNorm (X - Y) T ω) ^ 2 ∂P ≤
      2 * (∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P + ∫⁻ ω, (runningSupNorm Y T ω) ^ 2 ∂P) := by
    calc _ ≤ ∫⁻ ω, 2 * ((runningSupNorm X T ω) ^ 2 + (runningSupNorm Y T ω) ^ 2) ∂P :=
          lintegral_mono fun ω ↦ (pow_le_pow_left (runningSupNorm_sub_le_sum T ω) 2).trans
            (add_sq_le_two_mul_ennreal _ _)
      _ = _ := by
          rw [lintegral_const_mul' _ _ (by norm_num),
            lintegral_add_left
              (((measurable_runningSupNorm hX_adp T).mono (ℱ.le T) le_rfl).pow_const 2)]
  exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hX_sup, hY_sup⟩))

private lemma lintegral_sq_eNorm_lt_top_of_memLp {P : Measure Ω} {ξ : Ω → ℝ}
    (hξ : MemLp ξ 2 P) : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P < ⊤ := by
  have h := hξ
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hξ.aestronglyMeasurable] at h
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using h

private lemma bi_comp_of_lin {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {X : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤)
    {f : ℝ → ℝ} (hf_meas : Measurable f) {A : ℝ} (hf_lin : ∀ x, |f x| ≤ A * (1 + |x|)) :
    BrownianIntegrable ℱ P (fun t ω ↦ f (X t ω)) := by
  have hpred : IsStronglyPredictable ℱ (fun t ω ↦ f (X t ω)) :=
    (hf_meas.comp hX_pred.measurable).stronglyMeasurable
  refine ⟨hpred, fun T ↦ ?_⟩
  rw [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, ← timeMeasure_def]
  have hsm : StronglyMeasurable (Function.uncurry fun t ω ↦ f (X t ω)) :=
    hpred.mono ℱ.predictable_le_prod
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hsm.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖f (X p.1 p.2)‖ₑ ^ 2) ((timeMeasure T).prod P) :=
    ((hsm.measurable.eNorm).pow_const 2).aemeasurable
  change ∫⁻ p, ‖f (X p.1 p.2)‖ₑ ^ 2 ∂((timeMeasure T).prod P) < ⊤
  rw [lintegral_prod_symm _ hm]
  have hbound : ∀ᵐ ω ∂P, ∫⁻ s, ‖f (X s ω)‖ₑ ^ 2 ∂timeMeasure T ≤
      ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) * (1 + (runningSupNorm X T ω) ^ 2) :=
    hX_cont.mono fun ω hω ↦ by
      calc _ ≤ ∫⁻ _s, ENNReal.ofReal (2 * A ^ 2) * (1 +
        (runningSupNorm X T ω) ^ 2) ∂timeMeasure T := by
            refine lintegral_mono_ae ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ ?_)
            have h1 : ‖f (X s ω)‖ₑ ^ 2 ≤ ENNReal.ofReal (2 * A ^ 2) * (1 + ‖X s ω‖ₑ ^ 2) := by
              rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
                ← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
                ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (sq_nonneg _),
                ← ENNReal.ofReal_mul (by positivity)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hle := hf_lin (X s ω)
              nlinarith [abs_nonneg (f (X s ω)), abs_nonneg (X s ω), sq_nonneg (1 - |X s ω|)]
            have hsle := le_runningSupNorm_of_continuous hω hs.2
            exact h1.trans (by gcongr)
        _ = _ := by rw [lintegral_const, timeMeasure_univ]; ring
  calc ∫⁻ ω, (∫⁻ s, ‖f (X s ω)‖ₑ ^ 2 ∂timeMeasure T) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) * (1 + (runningSupNorm X T ω) ^ 2) ∂P :=
        lintegral_mono_ae hbound
    _ = ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) * (P univ +
      ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top),
          lintegral_add_left measurable_const, lintegral_const, one_mul]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.coe_lt_top)
        (ENNReal.add_lt_top.mpr ⟨measure_lt_top P univ, hX_sup T⟩)

private lemma ae_intervalIntegrable_of_brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      IntervalIntegrable (fun u ↦ H u.toNNReal ω) volume 0 T ∧
      IntervalIntegrable (fun u ↦ |H u.toNNReal ω|) volume 0 T ∧
      IntervalIntegrable (fun u ↦ H u.toNNReal ω ^ 2) volume 0 T := by
  have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
  filter_upwards [hH.locallyBrownianIntegrable.ae_memLp_timeMeasure] with ω hω T
  have hmem : MemLp (fun t ↦ H t ω) 2 (timeMeasure T) := hω T
  have hconv : ∀ (g : ℝ≥0 → ℝ), Integrable g (timeMeasure T) →
      IntervalIntegrable (fun u ↦ g u.toNNReal) volume 0 (T : ℝ) := fun g hg ↦ by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
    change Integrable (fun u : ℝ ↦ g u.toNNReal) (volume.restrict (Ioc 0 (T : ℝ)))
    rw [← timeMeasure_map_coe T, hemb.integrable_map_iff]
    exact hg.congr (.of_forall fun s ↦ by simp)
  exact ⟨hconv _ (hmem.integrable one_le_two), hconv _ (hmem.integrable one_le_two).abs,
    hconv _ hmem.integrable_sq⟩

private lemma ae_continuous_drift_of_brownianIntegrable {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω) := by
  filter_upwards [ae_intervalIntegrable_of_brownianIntegrable hH] with ω hω
  have hint_all : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ H u.toNNReal ω) volume a b := fun a b ↦ by
    let lo := min (min a b) 0; let hi := max (max a b) 0
    have h1 : IntervalIntegrable (fun u ↦ H u.toNNReal ω) volume lo 0 :=
      (intervalIntegrable_const (c := H 0 ω)).congr fun u hu ↦ by
        rw [uIoc_of_le (min_le_right _ _)] at hu; simp [Real.toNNReal_of_nonpos hu.2]
    have h2 : IntervalIntegrable (fun u ↦ H u.toNNReal ω) volume 0 hi := by
      have := (hω hi.toNNReal).1; rwa [Real.coe_toNNReal hi (le_max_right _ _)] at this
    refine (h1.trans h2).mono_set ?_
    have hlohi : lo ≤ hi := (min_le_right _ _).trans (le_max_right _ _)
    rw [Set.uIcc_of_le hlohi]
    exact uIcc_subset_Icc ⟨(min_le_left _ _).trans (min_le_left _ _),
        (le_max_left _ _).trans (le_max_left _ _)⟩
      ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  exact (intervalIntegral.continuous_primitive hint_all 0).comp NNReal.continuous_coe

private lemma lintegral_sq_runningSupNorm_drift_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [SFinite P] {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (T : ℝ≥0) :
    ∫⁻ ω, (runningSupNorm (fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω) T ω) ^ 2 ∂P ≤
      (T : ℝ≥0∞) * ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P) := by
  have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ₑ ^ 2) ((timeMeasure T).prod P) :=
    (((hH.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const
      2).aemeasurable
  rw [lintegral_prod_symm _ hm, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_mono_ae ((ae_intervalIntegrable_of_brownianIntegrable hH).mono fun ω hω ↦ ?_)
  have hT := hω T
  have hI2_nn : 0 ≤ ∫ u in (0 : ℝ)..(T : ℝ), H u.toNNReal ω ^ 2 :=
    intervalIntegral.integral_nonneg T.coe_nonneg fun _ _ ↦ sq_nonneg _
  have hsup : runningSupNorm (fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω) T ω ≤
      ENNReal.ofReal (Real.sqrt ((T : ℝ) * ∫ u in (0 : ℝ)..(T : ℝ), H u.toNNReal ω ^ 2)) := by
    refine runningSupNorm_le_of_forall fun s hs ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    have hst : (s : ℝ) ≤ (T : ℝ) := NNReal.coe_le_coe.mpr hs
    have hle1 : |∫ u in (0 : ℝ)..(s : ℝ), H u.toNNReal ω| ≤
      ∫ u in (0 : ℝ)..(s : ℝ), |H u.toNNReal ω| :=
      intervalIntegral.abs_integral_le_integral_abs s.coe_nonneg
    have hle2 : ∫ u in (0 : ℝ)..(s : ℝ), |H u.toNNReal ω| ≤
      ∫ u in (0 : ℝ)..(T : ℝ), |H u.toNNReal ω| := by
      have hsub2 := hT.2.1.mono_set (by
        rw [Set.uIcc_of_le hst, Set.uIcc_of_le T.coe_nonneg]
        exact Icc_subset_Icc_left s.coe_nonneg)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hω s).2.1 hsub2]
      exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hst fun _ _ ↦ abs_nonneg _)
    exact (pow_le_pow_left₀ (abs_nonneg _) (hle1.trans hle2) 2).trans
      (sq_intervalIntegral_abs_le T.coe_nonneg hT.2.1 hT.2.2)
  have hsq_enn : (runningSupNorm (fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), H u.toNNReal ω) T ω) ^ 2 ≤
      ENNReal.ofReal ((T : ℝ) * ∫ u in (0 : ℝ)..(T : ℝ), H u.toNNReal ω ^ 2) := by
    calc _ ≤ ENNReal.ofReal (Real.sqrt ((T : ℝ) * ∫ u in (0 : ℝ)..(T : ℝ),
      H u.toNNReal ω ^ 2)) ^ 2 :=
          pow_le_pow_left hsup 2
      _ = ENNReal.ofReal ((Real.sqrt ((T : ℝ) * ∫ u in (0 : ℝ)..(T : ℝ),
        H u.toNNReal ω ^ 2)) ^ 2) :=
          (ENNReal.ofReal_pow (Real.sqrt_nonneg _) 2).symm
      _ = _ := by rw [Real.sq_sqrt (mul_nonneg T.coe_nonneg hI2_nn)]
  refine hsq_enn.trans_eq ?_
  rw [ENNReal.ofReal_mul T.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ← integral_timeMeasure_eq_interval (g := fun s ↦ H s ω ^ 2) T]
  congr 1
  have hint_sq : Integrable (fun s ↦ H s ω ^ 2) (timeMeasure T) := by
    have h := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp hT.2.2
    change Integrable (fun u : ℝ ↦ H u.toNNReal ω ^ 2) (volume.restrict (Ioc 0 (T : ℝ))) at h
    rw [← timeMeasure_map_coe T,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff] at h
    exact h.congr (.of_forall fun s ↦ by simp)
  rw [ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)]
  exact lintegral_congr fun s ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]; simp

private lemma lintegral_prod_sq_le_of_pointwise {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    [IsProbabilityMeasure P] {H Z : ℝ≥0 → Ω → ℝ}
    (hH_pred : IsStronglyPredictable ℱ H)
    (hZ_adp : StronglyAdapted ℱ Z) (hZ_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Z t ω))
    (hZ_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm Z T ω) ^ 2 ∂P < ⊤)
    {C₀ C₁ : ℝ≥0∞} (hpt : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, ‖H s ω‖ₑ ^ 2 ≤ C₀ + C₁ * ‖Z s ω‖ₑ ^ 2)
    (t : ℝ≥0) :
    ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure t).prod P) ≤
      C₀ * (t : ℝ≥0∞) + C₁ * ENNReal.ofReal
        (∫ u in (0 : ℝ)..(t : ℝ), (∫⁻ ω, (runningSupNorm Z u.toNNReal ω) ^ 2 ∂P).toReal) := by
  have hm : AEMeasurable (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ₑ ^ 2) ((timeMeasure t).prod P) :=
    (((hH_pred.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const 2).aemeasurable
  rw [lintegral_prod _ hm]
  let f : ℝ≥0 → ℝ≥0∞ := fun s ↦ ∫⁻ ω, (runningSupNorm Z s ω) ^ 2 ∂P
  have hf_mono : Monotone f := fun _ _ h12 ↦
    lintegral_mono fun ω ↦ pow_le_pow_left (runningSupNorm_mono h12 ω) 2
  have hinner : ∀ s : ℝ≥0, ∫⁻ ω, ‖H s ω‖ₑ ^ 2 ∂P ≤ C₀ + C₁ * f s := fun s ↦ by
    calc _ ≤ ∫⁻ ω, (C₀ + C₁ * (runningSupNorm Z s ω) ^ 2) ∂P := by
          refine lintegral_mono_ae ((hpt.and hZ_cont).mono fun ω h ↦ ?_)
          have hle : ‖Z s ω‖ₑ ≤ runningSupNorm Z s ω :=
            le_runningSupNorm_of_continuous h.2 (le_rfl : s ≤ s)
          exact (h.1 s).trans (by gcongr)
      _ = C₀ + C₁ * f s := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (((measurable_runningSupNorm hZ_adp s).mono (ℱ.le s)
              le_rfl).pow_const 2)]
  calc _ ≤ ∫⁻ s, (C₀ + C₁ * f s) ∂timeMeasure t := lintegral_mono hinner
    _ = C₀ * (t : ℝ≥0∞) + C₁ * ∫⁻ s, f s ∂timeMeasure t := by
        rw [lintegral_add_left measurable_const, lintegral_const, timeMeasure_univ,
          lintegral_const_mul _ hf_mono.measurable]
    _ = _ := by rw [lintegral_timeMeasure_of_monotone hf_mono (hZ_sup t)]

private lemma linear_growth_of_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) :
    Continuous f ∧ ∀ x, |f x| ≤ (L + |f 0|) * (1 + |x|) := by
  refine ⟨(LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq]; exact hf x y).continuous, fun x ↦ ?_⟩
  have h1 := hf x 0; simp only [sub_zero] at h1
  have h2 : |f x| ≤ |f x - f 0| + |f 0| := by simpa using abs_add_le (f x - f 0) (f 0)
  nlinarith [abs_nonneg x, abs_nonneg (f 0)]

private lemma lintegral_sq_runningSupNorm_diff_step_le {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ σ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hμ_lip : ∀ x y, |μ x - μ y| ≤ L * |x - y|) (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {X₁ X₂ Y₁ Y₂ I₁ I₂ : ℝ≥0 → Ω → ℝ}
    (hX₁_pred : IsStronglyPredictable ℱ X₁) (hX₂_pred : IsStronglyPredictable ℱ X₂)
    (hX₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₁ t ω))
    (hX₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₂ t ω))
    (hX₁_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X₁ T ω) ^ 2 ∂P < ⊤)
    (hX₂_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X₂ T ω) ^ 2 ∂P < ⊤)
    (hI₁ : IsItoIntegral ℱ P W (fun t ω ↦ σ (X₁ t ω)) I₁)
    (hI₂ : IsItoIntegral ℱ P W (fun t ω ↦ σ (X₂ t ω)) I₂)
    (hdiff : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y₁ t ω - Y₂ t ω = (∫ u in (0 : ℝ)..(t : ℝ), μ (X₁ u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(t : ℝ), μ (X₂ u.toNNReal ω)) + (I₁ t ω - I₂ t ω))
    {T t : ℝ≥0} (htT : t ≤ T) :
    (∫⁻ ω, (runningSupNorm (Y₁ - Y₂) t ω) ^ 2 ∂P).toReal ≤
      2 * L ^ 2 * ((T : ℝ) + 4) *
        ∫ u in (0 : ℝ)..(t : ℝ), (∫⁻ ω, (runningSupNorm (X₁ - X₂) u.toNNReal ω) ^ 2 ∂P).toReal := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hμ_cont, hμ_lin⟩ := linear_growth_of_lipschitz hL hμ_lip
  obtain ⟨hσ_cont, hσ_lin⟩ := linear_growth_of_lipschitz hL hσ_lip
  have hμ₁_bi := bi_comp_of_lin hX₁_pred hX₁_cont hX₁_sup hμ_cont.measurable hμ_lin
  have hμ₂_bi := bi_comp_of_lin hX₂_pred hX₂_cont hX₂_sup hμ_cont.measurable hμ_lin
  have hσ₁_bi := bi_comp_of_lin hX₁_pred hX₁_cont hX₁_sup hσ_cont.measurable hσ_lin
  have hσ₂_bi := bi_comp_of_lin hX₂_pred hX₂_cont hX₂_sup hσ_cont.measurable hσ_lin
  have hμ_sub : BrownianIntegrable ℱ P (fun r ω ↦ μ (X₁ r ω) - μ (X₂ r ω)) :=
    ⟨hμ₁_bi.isStronglyPredictable.sub hμ₂_bi.isStronglyPredictable,
      fun r ↦ (hμ₁_bi.memLp r).sub (hμ₂_bi.memLp r)⟩
  have hσ_sub : BrownianIntegrable ℱ P (fun r ω ↦ σ (X₁ r ω) - σ (X₂ r ω)) :=
    ⟨hσ₁_bi.isStronglyPredictable.sub hσ₂_bi.isStronglyPredictable,
      fun r ↦ (hσ₁_bi.memLp r).sub (hσ₂_bi.memLp r)⟩
  have hI_doob := (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_sub
    (hI₁.sub hI₂)).2.2.2 t
  have hZ_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ (X₁ - X₂) r ω) :=
    (hX₁_cont.and hX₂_cont).mono fun _ h ↦ h.1.sub h.2
  have hZ_sup := fun r ↦
    lintegral_sq_runningSupNorm_sub_lt_top hX₁_pred.stronglyAdapted (hX₁_sup r) (hX₂_sup r)
  let D : ℝ≥0 → Ω → ℝ :=
    fun r ω ↦ ∫ u in (0 : ℝ)..(r : ℝ), (μ (X₁ u.toNNReal ω) - μ (X₂ u.toNNReal ω))
  have hD_meas : Measurable (fun ω ↦ (runningSupNorm D t ω) ^ 2) :=
    ((measurable_runningSupNorm
      hμ_sub.isStronglyPredictable.isStronglyProgressive.stronglyAdapted_timeIntegral t).mono
      (ℱ.le t) le_rfl).pow_const 2
  have hsup_pt : ∀ᵐ ω ∂P, (runningSupNorm (Y₁ - Y₂) t ω) ^ 2 ≤
      2 * ((runningSupNorm D t ω) ^ 2 + (runningSupNorm (fun r ω ↦ I₁ r ω - I₂ r ω) t ω) ^ 2) := by
    filter_upwards [hdiff, ae_intervalIntegrable_of_brownianIntegrable hμ₁_bi,
      ae_intervalIntegrable_of_brownianIntegrable hμ₂_bi] with ω hω hi1 hi2
    have hle : runningSupNorm (Y₁ - Y₂) t ω ≤
        runningSupNorm D t ω + runningSupNorm (fun r ω ↦ I₁ r ω - I₂ r ω) t ω := by
      rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
      set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
      have hsub : (Y₁ - Y₂) q ω = D q ω + (I₁ q ω - I₂ q ω) := by
        change Y₁ q ω - Y₂ q ω = _
        rw [hω q, show D q ω = (∫ u in (0 : ℝ)..(q : ℝ), μ (X₁ u.toNNReal ω)) -
          (∫ u in (0 : ℝ)..(q : ℝ),
            μ (X₂ u.toNNReal ω)) from intervalIntegral.integral_sub (hi1 q).1 (hi2 q).1]
      rw [hsub]; exact (eNorm_add_le _ _).trans (add_le_add
        (by rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl)
        (by rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl))
    exact (pow_le_pow_left hle 2).trans (add_sq_le_two_mul_ennreal _ _)
  have hlip_pt : ∀ {f : ℝ → ℝ}, (∀ x y, |f x - f y| ≤ L * |x - y|) →
      ∀ᵐ ω ∂P, ∀ r : ℝ≥0, ‖f (X₁ r ω) - f (X₂ r ω)‖ₑ ^ 2 ≤
        0 + ENNReal.ofReal (L ^ 2) * ‖(X₁ - X₂) r ω‖ₑ ^ 2 := by
    intro f hf; refine .of_forall fun ω r ↦ ?_
    rw [zero_add, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
      ← ENNReal.ofReal_mul (sq_nonneg L)]
    exact ENNReal.ofReal_le_ofReal (by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hf (X₁ r ω) (X₂ r ω)) 2
      rwa [mul_pow] at h)
  have hμ_en := lintegral_prod_sq_le_of_pointwise hμ_sub.isStronglyPredictable
    (hX₁_pred.stronglyAdapted.sub hX₂_pred.stronglyAdapted) hZ_cont hZ_sup (hlip_pt hμ_lip) t
  have hσ_en := lintegral_prod_sq_le_of_pointwise hσ_sub.isStronglyPredictable
    (hX₁_pred.stronglyAdapted.sub hX₂_pred.stronglyAdapted) hZ_cont hZ_sup (hlip_pt hσ_lip) t
  simp only [zero_mul, zero_add] at hμ_en hσ_en
  have hD_le := (lintegral_sq_runningSupNorm_drift_le hμ_sub t).trans (mul_le_mul' le_rfl hμ_en)
  have hI_le := hI_doob.trans (mul_le_mul' le_rfl hσ_en)
  set I_g := ∫ u in (0 : ℝ)..(t : ℝ), (∫⁻ ω, (runningSupNorm (X₁ - X₂) u.toNNReal ω) ^ 2 ∂P).toReal
  have hIg_nn : 0 ≤ I_g :=
    intervalIntegral.integral_nonneg t.coe_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
  have hcomb : ∫⁻ ω, (runningSupNorm (Y₁ - Y₂) t ω) ^ 2 ∂P ≤
      ENNReal.ofReal (2 * L ^ 2 * ((T : ℝ) + 4) * I_g) := by
    have ht_le : (t : ℝ≥0∞) ≤ (T : ℝ≥0∞) := ENNReal.coe_le_coe.mpr htT
    have h1 : ∫⁻ ω, (runningSupNorm (Y₁ - Y₂) t ω) ^ 2 ∂P ≤
        2 * ((T : ℝ≥0∞) + 4) * ENNReal.ofReal (L ^ 2) * ENNReal.ofReal I_g := by
      calc _ ≤ ∫⁻ ω, 2 * ((runningSupNorm D t ω) ^ 2 +
              (runningSupNorm (fun r ω ↦ I₁ r ω - I₂ r ω) t ω) ^ 2) ∂P := lintegral_mono_ae hsup_pt
        _ = 2 * (∫⁻ ω, (runningSupNorm D t ω) ^ 2 ∂P +
              ∫⁻ ω, (runningSupNorm (fun r ω ↦ I₁ r ω - I₂ r ω) t ω) ^ 2 ∂P) := by
            rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left hD_meas]
        _ ≤ 2 * ((T : ℝ≥0∞) * (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal I_g) +
              4 * (ENNReal.ofReal (L ^ 2) * ENNReal.ofReal I_g)) := by
            gcongr
            · exact hD_le.trans (mul_le_mul' ht_le le_rfl)
            · exact hI_le
        _ = _ := by ring
    refine h1.trans_eq ?_
    conv_rhs =>
      rw [show 2 * L ^ 2 * ((T : ℝ) + 4) * I_g = 2 * ((T : ℝ) + 4) * L ^ 2 * I_g by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add T.coe_nonneg (by norm_num),
        ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
  rwa [ENNReal.toReal_ofReal (by positivity)] at htoR

end ProcessHelpers

/-! ### 3. Uniform linear-growth $L^2$-sup bound and pathwise uniqueness -/

section GronwallAndUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Uniform linear-growth $L^2$-sup bound**: for any continuous predictable solution $(X, I)$
of $X_t = \xi + \int_0^t \mu(X_u)\,\mathrm{d}u + I_t$ with linearly growing measurable coefficients
$|\mu(x)|, |\sigma(x)| \le A(1 + |x|)$ ($A \ge 0$), the $L^2$ running supremum up to horizon $T$
obeys a Gronwall bound depending only on $A$, $T$, and $\int \xi^2\,\mathrm{d}P$. -/
theorem lintegral_sq_runningSupNorm_le_of_linear_growth {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ σ : ℝ → ℝ} (hμ_meas : Measurable μ) (hσ_meas : Measurable σ)
    {A : ℝ} (_hA : 0 ≤ A)
    (hμ_lin : ∀ x, |μ x| ≤ A * (1 + |x|)) (hσ_lin : ∀ x, |σ x| ≤ A * (1 + |x|))
    {ξ : Ω → ℝ} (hξ_mem : MemLp ξ 2 P)
    {X I : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤)
    (hI : IsItoIntegral ℱ P W (fun t ω ↦ σ (X t ω)) I)
    (hSDE : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I t ω)
    (T : ℝ≥0) :
    ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P ≤
      ENNReal.ofReal
        ((3 * (∫ ω, ξ ω ^ 2 ∂P) + 6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) *
          Real.exp (6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ))) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hμ_bi := bi_comp_of_lin hX_pred hX_cont hX_sup hμ_meas hμ_lin
  have hσ_bi := bi_comp_of_lin hX_pred hX_cont hX_sup hσ_meas hσ_lin
  have hI_doob := (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_bi hI).2.2.2
  let g : ℝ → ℝ := fun r ↦ (∫⁻ ω, (runningSupNorm X r.toNNReal ω) ^ 2 ∂P).toReal
  have hg_mono : MonotoneOn g (Icc 0 (T : ℝ)) := fun r₁ _ r₂ _ h12 ↦
    ENNReal.toReal_mono (hX_sup r₂.toNNReal).ne
      (lintegral_mono fun ω ↦ pow_le_pow_left (runningSupNorm_mono (Real.toNNReal_mono h12) ω) 2)
  have hξ_eq : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P = ENNReal.ofReal (∫ ω, ξ ω ^ 2 ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hξ_mem.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun _ ↦ by rw [← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _) 2]; simp
  have hξ_nn : 0 ≤ ∫ ω, ξ ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hlin_pt : ∀ {f : ℝ → ℝ}, (∀ x, |f x| ≤ A * (1 + |x|)) →
      ∀ᵐ ω ∂P, ∀ s : ℝ≥0,
        ‖f (X s ω)‖ₑ ^ 2 ≤
          ENNReal.ofReal (2 * A ^ 2) + ENNReal.ofReal (2 * A ^ 2) * ‖X s ω‖ₑ ^ 2 := by
    intro f hf; refine .of_forall fun ω s ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      have hle := hf (X s ω); nlinarith [abs_nonneg (f (X s ω)), abs_nonneg (X s ω), sq_nonneg (1 -
        |X s ω|)])
  have hineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
      g r ≤ (3 * (∫ ω, ξ ω ^ 2 ∂P) + 6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) +
        (6 * A ^ 2 * ((T : ℝ) + 4)) * ∫ u in (0 : ℝ)..r, g u := by
    intro r hr
    set t : ℝ≥0 := r.toNNReal
    have ht_eq : (t : ℝ) = r := Real.coe_toNNReal r hr.1
    have htT : t ≤ T := by rw [← NNReal.coe_le_coe, ht_eq]; exact hr.2
    let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ ∫ u in (0 : ℝ)..(s : ℝ), μ (X u.toNNReal ω)
    have hsup_pt : ∀ᵐ ω ∂P, (runningSupNorm X t ω) ^ 2 ≤
        3 * ((‖ξ ω‖ₑ ^ 2 + (runningSupNorm D t ω) ^ 2) + (runningSupNorm I t ω) ^ 2) :=
      hSDE.mono fun ω hω ↦ (pow_le_pow_left (by
        rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
        set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1); rw [hω q]
        have h1 := (eNorm_add_le (ξ ω + D q ω) (I q ω)).trans (add_le_add (eNorm_add_le _ _) le_rfl)
        have hD1 : ‖D q ω‖ₑ ≤ runningSupNorm D t ω := by
          rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
        have hI1 : ‖I q ω‖ₑ ≤ runningSupNorm I t ω := by
          rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
        exact h1.trans (by gcongr)) 2).trans (add3_sq_le_three_mul_ennreal _ _ _)
    have hD_am : AEMeasurable (fun ω ↦ (runningSupNorm D t ω) ^ 2) P :=
      (((measurable_runningSupNorm
        (hμ_bi.isStronglyPredictable.isStronglyProgressive.stronglyAdapted_timeIntegral) t).mono
        (ℱ.le t) le_rfl).pow_const 2).aemeasurable
    have hξ_am : AEMeasurable (fun ω ↦ ‖ξ ω‖ₑ ^ 2) P :=
      (hξ_mem.aestronglyMeasurable.eNorm).pow_const 2
    have hμ_en := lintegral_prod_sq_le_of_pointwise hμ_bi.isStronglyPredictable
      hX_pred.stronglyAdapted hX_cont hX_sup (hlin_pt hμ_lin) t
    have hσ_en := lintegral_prod_sq_le_of_pointwise hσ_bi.isStronglyPredictable
      hX_pred.stronglyAdapted hX_cont hX_sup (hlin_pt hσ_lin) t
    have hIg_nn : 0 ≤ ∫ u in (0 : ℝ)..r, g u :=
      intervalIntegral.integral_nonneg hr.1 fun _ _ ↦ ENNReal.toReal_nonneg
    have ht_le : (t : ℝ≥0∞) ≤ (T : ℝ≥0∞) := ENNReal.coe_le_coe.mpr htT
    have hD_le' : ∫⁻ ω, (runningSupNorm D t ω) ^ 2 ∂P ≤
        (T : ℝ≥0∞) * (ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) +
          ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (∫ u in (0 : ℝ)..r, g u)) :=
      ((lintegral_sq_runningSupNorm_drift_le hμ_bi t).trans (mul_le_mul' le_rfl hμ_en)).trans
        (by rw [ht_eq]; gcongr)
    have hI_le' : ∫⁻ ω, (runningSupNorm I t ω) ^ 2 ∂P ≤
        4 * (ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) +
          ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (∫ u in (0 : ℝ)..r, g u)) :=
      ((hI_doob t).trans (mul_le_mul' le_rfl hσ_en)).trans (by rw [ht_eq]; gcongr)
    have hcomb : ∫⁻ ω, (runningSupNorm X t ω) ^ 2 ∂P ≤
        ENNReal.ofReal ((3 * (∫ ω, ξ ω ^ 2 ∂P) + 6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) +
          6 * A ^ 2 * ((T : ℝ) + 4) * ∫ u in (0 : ℝ)..r, g u) := by
      have h1 : ∫⁻ ω, (runningSupNorm X t ω) ^ 2 ∂P ≤
          3 * ENNReal.ofReal (∫ ω, ξ ω ^ 2 ∂P) +
          3 * ((T : ℝ≥0∞) + 4) * (ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) +
            ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (∫ u in (0 : ℝ)..r, g u)) := by
        calc _ ≤ ∫⁻ ω, 3 * ((‖ξ ω‖ₑ ^ 2 + (runningSupNorm D t ω) ^ 2) +
                (runningSupNorm I t ω) ^ 2) ∂P := lintegral_mono_ae hsup_pt
          _ = 3 * (∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P + ∫⁻ ω, (runningSupNorm D t ω) ^ 2 ∂P +
                ∫⁻ ω, (runningSupNorm I t ω) ^ 2 ∂P) := by
              rw [lintegral_const_mul' _ _ (by norm_num),
                lintegral_add_left' (f := fun ω ↦ ‖ξ ω‖ₑ ^ 2 + (runningSupNorm D t ω) ^ 2)
                  (hξ_am.add hD_am), lintegral_add_left' hξ_am]
          _ ≤ 3 * (ENNReal.ofReal (∫ ω, ξ ω ^ 2 ∂P) +
                (T : ℝ≥0∞) * (ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) +
                  ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (∫ u in (0 : ℝ)..r, g u)) +
                4 * (ENNReal.ofReal (2 * A ^ 2) * (T : ℝ≥0∞) +
                  ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal (∫ u in (0 : ℝ)..r, g u))) := by
              rw [hξ_eq]; gcongr
          _ = _ := by ring
      refine h1.trans_eq ?_
      have hA2 : 0 ≤ 2 * A ^ 2 := by positivity
      conv_rhs =>
        rw [show (3 * (∫ ω, ξ ω ^ 2 ∂P) + 6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) +
              6 * A ^ 2 * ((T : ℝ) + 4) * ∫ u in (0 : ℝ)..r, g u =
            3 * (∫ ω, ξ ω ^ 2 ∂P) +
              3 * ((T : ℝ) + 4) * ((2 * A ^ 2) * (T : ℝ) + (2 * A ^ 2) * ∫ u in (0 : ℝ)..r, g u)
              by ring,
          ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_add T.coe_nonneg (by norm_num),
          ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul hA2, ENNReal.ofReal_mul hA2,
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcomb
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoR
  have hgron := integral_gronwall_bound (T := (T : ℝ))
    (A := 3 * (∫ ω, ξ ω ^ 2 ∂P) + 6 * A ^ 2 * ((T : ℝ) + 4) * (T : ℝ))
    (B := 6 * A ^ 2 * ((T : ℝ) + 4)) (M := g (T : ℝ)) (by positivity) (by positivity) hg_mono
    (fun r hr ↦ hg_mono hr ⟨T.coe_nonneg, le_rfl⟩ hr.2) hineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  rw [show ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P = ENNReal.ofReal (g (T : ℝ)) by
    simp only [g, Real.toNNReal_coe]; exact (ENNReal.ofReal_toReal (hX_sup T).ne).symm]
  exact ENNReal.ofReal_le_ofReal hgron

/-- **Pathwise uniqueness for globally Lipschitz 1D Itô SDEs**: any two continuous predictable
solutions with finite $L^2$ running suprema on finite horizons and the same initial condition
$\xi$ are indistinguishable. -/
theorem indistinguishable_of_lipschitz_itoSDE {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ σ : ℝ → ℝ}
    (hLip : ∃ L ≥ 0, (∀ x y, |μ x - μ y| ≤ L * |x - y|) ∧ (∀ x y, |σ x - σ y| ≤ L * |x - y|))
    {ξ : Ω → ℝ} {X Y I_X I_Y : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hY_pred : IsStronglyPredictable ℱ Y)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω))
    (hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤)
    (hY_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm Y T ω) ^ 2 ∂P < ⊤)
    (hI_X : IsItoIntegral ℱ P W (fun t ω ↦ σ (X t ω)) I_X)
    (hI_Y : IsItoIntegral ℱ P W (fun t ω ↦ σ (Y t ω)) I_Y)
    (hX_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I_X t ω)
    (hY_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Y t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (Y u.toNNReal ω)) + I_Y t ω) :
    X ≡ᵐ[P] Y := by
  obtain ⟨L, hL, hμ_lip, hσ_lip⟩ := hLip
  have hZ_sup := fun T ↦
    lintegral_sq_runningSupNorm_sub_lt_top hX_pred.stronglyAdapted (hX_sup T) (hY_sup T)
  have hdiff : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω - Y t ω = (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(t : ℝ), μ (Y u.toNNReal ω)) + (I_X t ω - I_Y t ω) :=
    (hX_eq.and hY_eq).mono fun _ h t ↦ by rw [h.1 t, h.2 t]; ring
  have hzero_T : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm (X - Y) T ω) ^ 2 ∂P = 0 := fun T ↦ by
    let g : ℝ → ℝ := fun r ↦ (∫⁻ ω, (runningSupNorm (X - Y) r.toNNReal ω) ^ 2 ∂P).toReal
    have hg_mono : MonotoneOn g (Icc 0 (T : ℝ)) := fun r₁ _ r₂ _ h12 ↦
      ENNReal.toReal_mono (hZ_sup r₂.toNNReal).ne
        (lintegral_mono fun ω ↦ pow_le_pow_left (runningSupNorm_mono (Real.toNNReal_mono h12) ω) 2)
    have hineq : ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        g r ≤ 0 + (2 * L ^ 2 * ((T : ℝ) + 4)) * ∫ u in (0 : ℝ)..r, g u := fun r hr ↦ by
      have htT : r.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
      have h := lintegral_sq_runningSupNorm_diff_step_le hW hcW hL hμ_lip hσ_lip
        hX_pred hY_pred hX_cont hY_cont hX_sup hY_sup hI_X hI_Y hdiff htT
      rw [Real.coe_toNNReal r hr.1] at h; simpa only [zero_add] using h
    have hgron := integral_gronwall_bound (T := (T : ℝ)) (A := 0)
      (B := 2 * L ^ 2 * ((T : ℝ) + 4)) (M := g (T : ℝ)) le_rfl (by positivity) hg_mono
      (fun r hr ↦ hg_mono hr ⟨T.coe_nonneg, le_rfl⟩ hr.2) hineq (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
    have hg0 : g (T : ℝ) = 0 := le_antisymm (by simpa using hgron) ENNReal.toReal_nonneg
    rw [show ∫⁻ ω, (runningSupNorm (X - Y) T ω) ^ 2 ∂P = ENNReal.ofReal (g (T : ℝ)) by
      simp only [g, Real.toNNReal_coe]; exact (ENNReal.ofReal_toReal (hZ_sup T).ne).symm,
      hg0, ENNReal.ofReal_zero]
  have hae_N : ∀ N : ℕ, ∀ᵐ ω ∂P, runningSupNorm (X - Y) N ω = 0 := fun N ↦ by
    have hmeas : AEMeasurable (fun ω ↦ (runningSupNorm (X - Y) N ω) ^ 2) P :=
      (((measurable_runningSupNorm (hX_pred.stronglyAdapted.sub hY_pred.stronglyAdapted) N).mono
        (ℱ.le N) le_rfl).pow_const 2).aemeasurable
    exact ((lintegral_eq_zero_iff' hmeas).mp (hzero_T N)).mono fun _ h ↦ by simpa using h
  filter_upwards [hX_cont, hY_cont, ae_all_iff.mpr hae_N] with ω h1 h2 h0 t
  obtain ⟨N, hN⟩ := exists_nat_ge t
  have hle : ‖(X - Y) t ω‖ₑ ≤ runningSupNorm (X - Y) N ω :=
    le_runningSupNorm_of_continuous (h1.sub h2) hN
  rw [h0 N, nonpos_iff_eq_zero, eNorm_eq_zero] at hle
  exact sub_eq_zero.mp hle

end GronwallAndUniqueness

/-! ### 4. Strong existence via Picard iteration -/

section PicardExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private structure PicardState (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (μ σ : ℝ → ℝ) where
  X : ℝ≥0 → Ω → ℝ
  I : ℝ≥0 → Ω → ℝ
  hX_pred : IsStronglyPredictable ℱ X
  hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)
  hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤
  hμ_bi : BrownianIntegrable ℱ P (fun t ω ↦ μ (X t ω))
  hσ_bi : BrownianIntegrable ℱ P (fun t ω ↦ σ (X t ω))
  hI_ito : IsItoIntegral ℱ P W (fun t ω ↦ σ (X t ω)) I
  hI_pred : IsStronglyPredictable ℱ I

private lemma picard_step {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ σ : ℝ → ℝ} (hμ_meas : Measurable μ) (hσ_meas : Measurable σ)
    {A : ℝ} (hμ_lin : ∀ x, |μ x| ≤ A * (1 + |x|)) (hσ_lin : ∀ x, |σ x| ≤ A * (1 + |x|))
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_mem : MemLp ξ 2 P)
    (st : PicardState ℱ W P μ σ) :
    Nonempty { st' : PicardState ℱ W P μ σ //
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        st'.X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (st.X u.toNNReal ω)) + st.I t ω } := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let D : ℝ≥0 → Ω → ℝ := fun t ω ↦ ∫ u in (0 : ℝ)..(t : ℝ), μ (st.X u.toNNReal ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω + D t ω + st.I t ω
  have hD_adp : StronglyAdapted ℱ D :=
    st.hμ_bi.isStronglyPredictable.isStronglyProgressive.stronglyAdapted_timeIntegral
  have hY_adp : StronglyAdapted ℱ Y := fun t ↦
    ((hξ_meas.mono (ℱ.mono bot_le)).add (hD_adp t)).add (st.hI_pred.stronglyAdapted t)
  have hY_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Y t ω) :=
    ((ae_continuous_drift_of_brownianIntegrable st.hμ_bi).and st.hI_ito.ae_continuous).mono
      fun _ h ↦ (continuous_const.add h.1).add h.2
  obtain ⟨X', hX'_loc, hX'_indist⟩ :=
    hY_adp.exists_locallyBrownianIntegrable_indist_of_ae_continuous hY_cont
  have hX'_pred : IsStronglyPredictable ℱ X' := hX'_loc.isStronglyPredictable
  have hX'_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X' t ω) :=
    (hY_cont.and hX'_indist).mono fun _ h ↦ h.1.congr fun t ↦ (h.2 t).symm
  have hI_doob := (properties_of_isItoIntegral_brownianIntegrable hW hcW st.hσ_bi st.hI_ito).2.2.2
  have hX'_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X' T ω) ^ 2 ∂P < ⊤ := fun T ↦ by
    have hbi_fin : ∀ {H : ℝ≥0 → Ω → ℝ}, BrownianIntegrable ℱ P H →
        ∫⁻ p, ‖H p.1 p.2‖ₑ ^ 2 ∂((timeMeasure T).prod P) < ⊤ := fun {H} hH ↦ by
      have hmem := hH.memLp_timeMeasure T
      rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
        eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
          (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable] at hmem
      have heq : (fun p : ℝ≥0 × Ω ↦ ‖H p.1 p.2‖ₑ ^ 2) = fun p ↦ ‖Function.uncurry H p‖ₑ ^ 2 :=
        funext fun ⟨_, _⟩ ↦ rfl
      rw [heq]; simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using hmem
    have hD_fin : ∫⁻ ω, (runningSupNorm D T ω) ^ 2 ∂P < ⊤ :=
      (lintegral_sq_runningSupNorm_drift_le st.hμ_bi T).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (hbi_fin st.hμ_bi))
    have hI_fin : ∫⁻ ω, (runningSupNorm st.I T ω) ^ 2 ∂P < ⊤ :=
      (hI_doob T).trans_lt (ENNReal.mul_lt_top (by norm_num) (hbi_fin st.hσ_bi))
    have hξ_fin : ∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P < ⊤ := lintegral_sq_eNorm_lt_top_of_memLp hξ_mem
    have hD_am : AEMeasurable (fun ω ↦ (runningSupNorm D T ω) ^ 2) P :=
      (((measurable_runningSupNorm hD_adp T).mono (ℱ.le T) le_rfl).pow_const 2).aemeasurable
    have hξ_am : AEMeasurable (fun ω ↦ ‖ξ ω‖ₑ ^ 2) P :=
      (hξ_mem.aestronglyMeasurable.eNorm).pow_const 2
    have hle : ∫⁻ ω, (runningSupNorm X' T ω) ^ 2 ∂P ≤
        3 * (∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P + ∫⁻ ω, (runningSupNorm D T ω) ^ 2 ∂P +
          ∫⁻ ω, (runningSupNorm st.I T ω) ^ 2 ∂P) := by
      calc _ = ∫⁻ ω, (runningSupNorm Y T ω) ^ 2 ∂P :=
            lintegral_congr_ae (hX'_indist.mono fun ω hω ↦ by
              simp only [runningSupNorm_apply]; congr 1
              exact iSup_congr fun p ↦ iSup_congr fun _ ↦ by rw [hω])
        _ ≤ ∫⁻ ω, 3 * ((‖ξ ω‖ₑ ^ 2 + (runningSupNorm D T ω) ^ 2) +
              (runningSupNorm st.I T ω) ^ 2) ∂P := lintegral_mono fun ω ↦ (pow_le_pow_left (by
            rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
            set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
            have ha := (eNorm_add_le (ξ ω +
              D q ω) (st.I q ω)).trans (add_le_add (eNorm_add_le _ _) le_rfl)
            have hD1 : ‖D q ω‖ₑ ≤ runningSupNorm D T ω := by
              rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
            have hI1 : ‖st.I q ω‖ₑ ≤ runningSupNorm st.I T ω := by
              rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
            exact ha.trans (by gcongr)) 2).trans (add3_sq_le_three_mul_ennreal _ _ _)
        _ = _ := by
            rw [lintegral_const_mul' _ _ (by norm_num),
              lintegral_add_left' (f := fun ω ↦ ‖ξ ω‖ₑ ^ 2 + (runningSupNorm D T ω) ^ 2)
                (hξ_am.add hD_am), lintegral_add_left' hξ_am]
    exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hξ_fin, hD_fin⟩, hI_fin⟩))
  have hμ'_bi := bi_comp_of_lin hX'_pred hX'_cont hX'_sup hμ_meas hμ_lin
  have hσ'_bi := bi_comp_of_lin hX'_pred hX'_cont hX'_sup hσ_meas hσ_lin
  obtain ⟨I', hI'_ito, hI'_pred, _, _, _, _, _, _⟩ :=
    exists_isItoIntegral_of_brownianIntegrable hW hcW hσ'_bi
  exact ⟨⟨⟨X', I', hX'_pred, hX'_cont, hX'_sup, hμ'_bi, hσ'_bi, hI'_ito, hI'_pred⟩, hX'_indist⟩⟩

private lemma lintegral_sq_runningSupNorm_tail_le {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {X : ℕ → ℝ≥0 → Ω → ℝ} {Xlim : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {K : ℕ}
    (hX_adp : ∀ k, StronglyAdapted ℱ (X k))
    (hlim : ∀ᵐ ω ∂P, ∀ t ≤ T, Tendsto (fun k ↦ X k t ω) atTop (𝓝 (Xlim t ω)))
    (hgeom : ∀ n ≥ K, ∫⁻ ω, (runningSupNorm (X (n + 1) - X n) T ω) ^ 2 ∂P ≤
      (((1 / 4 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞))
    {k : ℕ} (hk : K ≤ k) :
    ∫⁻ ω, (runningSupNorm (X k - Xlim) T ω) ^ 2 ∂P ≤
      4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
  have hfin_j : ∀ j : ℕ, ∫⁻ ω, (runningSupNorm (X k - X (k + j)) T ω) ^ 2 ∂P ≤
      4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := fun j ↦ by
    have htele : ∀ ω, runningSupNorm (X k - X (k + j)) T ω ≤
        ∑ i ∈ range j, runningSupNorm (X (k + i + 1) - X (k + i)) T ω := fun ω ↦ by
      induction j with
      | zero => simp [runningSupNorm_apply]
      | succ r ihr =>
        rw [Finset.sum_range_succ]
        have htri : runningSupNorm (X k - X (k + (r + 1))) T ω ≤
            runningSupNorm (X k - X (k + r)) T ω + runningSupNorm (X (k + r + 1) - X (k +
              r)) T ω := by
          rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
          set q : ℝ≥0 := (p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)
          have hsp : (X k - X (k + (r + 1))) q ω =
              (X k - X (k + r)) q ω - (X (k + r + 1) - X (k + r)) q ω := by
            simp only [Pi.sub_apply, Nat.add_assoc]; ring
          rw [hsp]; exact eNorm_sub_le.trans (add_le_add
            (by rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl)
            (by rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl))
        exact htri.trans (add_le_add ihr le_rfl)
    calc ∫⁻ ω, (runningSupNorm (X k - X (k + j)) T ω) ^ 2 ∂P
        ≤ ∫⁻ ω, ∑ i ∈ range j, (2 : ℝ≥0∞) ^ (i + 1) *
            (runningSupNorm (X (k + i + 1) - X (k + i)) T ω) ^ 2 ∂P :=
          lintegral_mono fun ω ↦ (pow_le_pow_left (htele ω) 2).trans
            (sum_range_sq_le_weighted_ennreal _ j)
      _ = ∑ i ∈ range j, (2 : ℝ≥0∞) ^ (i + 1) *
            ∫⁻ ω, (runningSupNorm (X (k + i + 1) - X (k + i)) T ω) ^ 2 ∂P := by
          clear htele
          induction j with
          | zero => simp
          | succ r ih =>
            simp_rw [Finset.sum_range_succ]
            rw [lintegral_add_right _ ((((measurable_runningSupNorm
                ((hX_adp (k + r + 1)).sub (hX_adp (k + r))) T).mono
                (ℱ.le T) le_rfl).pow_const 2).const_mul _), ih, lintegral_const_mul' _ _ (by simp)]
      _ ≤ ∑ i ∈ range j, (2 : ℝ≥0∞) ^ (i + 1) * (((1 / 4 : ℝ≥0) ^ (k + i) : ℝ≥0) : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ ↦ by
            have hg := hgeom (k + i) (hk.trans (Nat.le_add_right k i)); gcongr
      _ = 2 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) *
            ∑ i ∈ range j, (((1 / 2 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0∞) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_succ', pow_add, ENNReal.coe_mul, show (2 : ℝ≥0∞) ^ i =
            (((2 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0∞) by simp]
          have h24 : ((2 : ℝ≥0) ^ i : ℝ≥0) * ((1 / 4 : ℝ≥0) ^ i : ℝ≥0) = (1 / 2 : ℝ≥0) ^ i := by
            rw [← mul_pow]; congr 1; rw [← NNReal.coe_inj]; norm_num
          calc (2 : ℝ≥0∞) * (((2 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0∞) *
                ((((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) * (((1 / 4 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0∞))
              = 2 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) *
                ((((2 : ℝ≥0) ^ i : ℝ≥0) * ((1 / 4 : ℝ≥0) ^ i : ℝ≥0) : ℝ≥0) : ℝ≥0∞) := by
                rw [ENNReal.coe_mul]; ring
            _ = _ := by rw [h24]
      _ ≤ 2 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) * 2 := by
          gcongr
          have hgeom2 : (∑ i ∈ range j, (1 / 2 : ℝ≥0) ^ i) ≤ 2 := by
            rw [← NNReal.coe_le_coe]; push_cast; rw [geom_sum_eq (by norm_num)]
            have heq : ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ j) := by ring
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) j]
          exact_mod_cast hgeom2
      _ = 4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by ring
  have hpt_liminf : ∀ᵐ ω ∂P, (runningSupNorm (X k - Xlim) T ω) ^ 2 ≤
      liminf (fun j ↦ (runningSupNorm (X k - X (k + j)) T ω) ^ 2) atTop :=
    hlim.mono fun ω hω ↦ by
      have h1 : runningSupNorm (X k - Xlim) T ω ≤
          liminf (fun j ↦ runningSupNorm (X k - X (k + j)) T ω) atTop := by
        rw [runningSupNorm_apply]; refine iSup₂_le fun p hp ↦ ?_
        have hconv : Tendsto (fun j ↦ ‖(X k - X (k + j)) ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)) ω‖ₑ)
            atTop (𝓝 ‖(X k - Xlim) ((p.1 : ℝ≥0) / ((p.2 : ℝ≥0) + 1)) ω‖ₑ) :=
          (continuous_eNorm.tendsto _).comp (tendsto_const_nhds.sub
            ((hω _ hp).comp (by simpa [Nat.add_comm] using tendsto_add_atTop_nat k)))
        rw [← hconv.liminf_eq]
        refine liminf_le_liminf (.of_forall fun j ↦ ?_) (by isBoundedDefault) (by isBoundedDefault)
        rw [runningSupNorm_apply]; exact le_iSup₂_of_le p hp le_rfl
      have hroot : liminf (fun j ↦ runningSupNorm (X k - X (k + j)) T ω) atTop ≤
          (liminf (fun j ↦ (runningSupNorm (X k - X (k + j)) T ω) ^ 2) atTop) ^ (1 / 2 : ℝ) := by
        rw [Filter.liminf_eq]; refine sSup_le fun d hd ↦ ?_
        have hd2 := le_liminf_of_le (by isBoundedDefault) (hd.mono fun j hj ↦ pow_le_pow_left hj 2)
        have hpow := ENNReal.rpow_le_rpow hd2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one] at hpow
      refine (pow_le_pow_left (h1.trans hroot) 2).trans_eq ?_
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, ENNReal.rpow_one]
  calc ∫⁻ ω, (runningSupNorm (X k - Xlim) T ω) ^ 2 ∂P
      ≤ ∫⁻ ω, liminf (fun j ↦ (runningSupNorm (X k - X (k + j)) T ω) ^ 2) atTop ∂P :=
        lintegral_mono_ae hpt_liminf
    _ ≤ liminf (fun j ↦ ∫⁻ ω, (runningSupNorm (X k - X (k + j)) T ω) ^ 2 ∂P) atTop :=
        lintegral_liminf_le' fun j ↦
          (((measurable_runningSupNorm ((hX_adp k).sub (hX_adp (k + j))) T).mono
            (ℱ.le T) le_rfl).pow_const 2).aemeasurable
    _ ≤ 4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) := by
        rw [Filter.liminf_eq]
        exact sSup_le fun b hb ↦ by obtain ⟨j, hj⟩ := hb.exists; exact hj.trans (hfin_j j)

private lemma picard_drift_tendsto_ae {P : Measure Ω} {μ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hμ_lip : ∀ x y, |μ x - μ y| ≤ L * |x - y|)
    {Xseq : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hXseq_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ Xseq k t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hX_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X t ω) atTop (Icc (0 : ℝ≥0) N))
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∫ u in (0 : ℝ)..(t : ℝ), μ (Xseq k u.toNNReal ω)) atTop
      (𝓝 (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω))) := by
  have hμ_cont := (linear_growth_of_lipschitz hL hμ_lip).1
  obtain ⟨N, hN⟩ := exists_nat_ge t
  filter_upwards [hX_unif, ae_all_iff.mpr hXseq_cont, hX_cont] with ω hωu hωc hωX
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((Metric.tendstoUniformlyOn_iff.mp (hωu N))
    (ε / (L * (t : ℝ) + 1)) (div_pos hε (by positivity)))
  refine ⟨M, fun k hk ↦ ?_⟩
  have hi1 : IntervalIntegrable (fun u : ℝ ↦ μ (Xseq k u.toNNReal ω)) volume 0 (t : ℝ) :=
    (hμ_cont.comp ((hωc k).comp continuous_real_toNNReal)).intervalIntegrable 0 t
  have hi2 : IntervalIntegrable (fun u : ℝ ↦ μ (X u.toNNReal ω)) volume 0 (t : ℝ) :=
    (hμ_cont.comp (hωX.comp continuous_real_toNNReal)).intervalIntegrable 0 t
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hi1 hi2]
  have hle1 : |∫ u in (0 : ℝ)..(t : ℝ), (μ (Xseq k u.toNNReal ω) - μ (X u.toNNReal ω))| ≤
      ∫ u in (0 : ℝ)..(t : ℝ), |μ (Xseq k u.toNNReal ω) - μ (X u.toNNReal ω)| :=
    intervalIntegral.abs_integral_le_integral_abs t.coe_nonneg
  have hle2 : ∫ u in (0 : ℝ)..(t : ℝ), |μ (Xseq k u.toNNReal ω) - μ (X u.toNNReal ω)| ≤
      ∫ _u in (0 : ℝ)..(t : ℝ), L * (ε / (L * (t : ℝ) + 1)) := by
    refine intervalIntegral.integral_mono_on t.coe_nonneg (hi1.sub hi2).abs
      intervalIntegrable_const fun u hu ↦ ?_
    have huN : u.toNNReal ∈ Icc (0 : ℝ≥0) N := ⟨bot_le, (show u.toNNReal ≤ t from by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu.1]; exact hu.2).trans hN⟩
    have hdist := hM k hk u.toNNReal huN; rw [dist_comm, Real.dist_eq] at hdist
    exact (hμ_lip _ _).trans (mul_le_mul_of_nonneg_left hdist.le hL)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle2
  have hden : 0 < L * (t : ℝ) + 1 := by positivity
  have hfrac : L * (t : ℝ) / (L * (t : ℝ) + 1) < 1 := (div_lt_one hden).mpr (by linarith)
  have hlt : (t : ℝ) * (L * (ε / (L * (t : ℝ) + 1))) < ε := by
    rw [show (t : ℝ) * (L * (ε / (L * (t : ℝ) + 1))) =
      ε * (L * (t : ℝ) / (L * (t : ℝ) + 1)) by ring]
    nlinarith
  exact (hle1.trans hle2).trans_lt hlt

private lemma picard_ito_l2_bound {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σ : ℝ → ℝ} {L : ℝ} (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {Xk X Ik I : ℝ≥0 → Ω → ℝ}
    (hXk_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ Xk t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσk_bi : BrownianIntegrable ℱ P (fun s ω ↦ σ (Xk s ω)))
    (hσ_bi : BrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω)))
    (hIk : IsItoIntegral ℱ P W (fun s ω ↦ σ (Xk s ω)) Ik)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ σ (X s ω)) I) (t : ℝ≥0) :
    ∫⁻ ω, ‖Ik t ω - I t ω‖ₑ ^ 2 ∂P ≤
      4 * ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) * ∫⁻ ω, (runningSupNorm (Xk - X) t ω) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hσ_sub : BrownianIntegrable ℱ P (fun s ω ↦ σ (Xk s ω) - σ (X s ω)) :=
    ⟨hσk_bi.isStronglyPredictable.sub hσ_bi.isStronglyPredictable, fun r ↦ by
      change MemLp (Function.uncurry (fun s ω ↦ σ (Xk s ω)) -
        Function.uncurry (fun s ω ↦ σ (X s ω))) 2 _
      exact (hσk_bi.memLp r).sub (hσ_bi.memLp r)⟩
  have hI_sub := hIk.sub hI
  have hdoob := (properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_sub hI_sub).2.2.2 t
  have hstep1 : ∫⁻ ω, ‖Ik t ω - I t ω‖ₑ ^ 2 ∂P ≤
      ∫⁻ ω, (runningSupNorm (fun s ω ↦ Ik s ω - I s ω) t ω) ^ 2 ∂P :=
    lintegral_mono_ae (hI_sub.ae_continuous.mono fun ω hω ↦
      pow_le_pow_left (le_runningSupNorm_of_continuous
        (X := fun s ω ↦ Ik s ω - I s ω) hω le_rfl) 2)
  have hprod : ∫⁻ p, ‖σ (Xk p.1 p.2) - σ (X p.1 p.2)‖ₑ ^ 2 ∂((timeMeasure t).prod P) =
      ∫⁻ ω, (∫⁻ s, ‖σ (Xk s ω) - σ (X s ω)‖ₑ ^ 2 ∂timeMeasure t) ∂P :=
    lintegral_prod_symm _
      (((hσ_sub.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.eNorm).pow_const
        2).aemeasurable
  have hinner : ∀ᵐ ω ∂P, ∫⁻ s, ‖σ (Xk s ω) - σ (X s ω)‖ₑ ^ 2 ∂timeMeasure t ≤
      ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) * (runningSupNorm (Xk - X) t ω) ^ 2 :=
    (hXk_cont.and hX_cont).mono fun ω hc ↦ by
      have hconst : ∫⁻ s, ‖σ (Xk s ω) - σ (X s ω)‖ₑ ^ 2 ∂timeMeasure t ≤
          ∫⁻ _s, ENNReal.ofReal (L ^ 2) * (runningSupNorm (Xk - X) t ω) ^ 2 ∂timeMeasure t := by
        refine lintegral_mono_ae ((ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ ?_)
        have h1 : ‖σ (Xk s ω) - σ (X s ω)‖ₑ ^ 2 ≤
            ENNReal.ofReal (L ^ 2) * ‖(Xk - X) s ω‖ₑ ^ 2 := by
          rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
            ← ENNReal.ofReal_pow (abs_nonneg _) 2, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
            ← ENNReal.ofReal_mul (sq_nonneg L)]
          exact ENNReal.ofReal_le_ofReal (by
            have h := pow_le_pow_left₀ (abs_nonneg _) (hσ_lip (Xk s ω) (X s ω)) 2
            rwa [mul_pow] at h)
        have hsle : ‖(Xk - X) s ω‖ₑ ≤ runningSupNorm (Xk - X) t ω :=
          le_runningSupNorm_of_continuous (X := Xk - X) (hc.1.sub hc.2) hs.2
        exact h1.trans (mul_le_mul' le_rfl (pow_le_pow_left hsle 2))
      exact hconst.trans_eq (by rw [lintegral_const, timeMeasure_univ]; ring)
  calc ∫⁻ ω, ‖Ik t ω - I t ω‖ₑ ^ 2 ∂P
      ≤ 4 * ∫⁻ p, ‖σ (Xk p.1 p.2) - σ (X p.1 p.2)‖ₑ ^ 2 ∂((timeMeasure t).prod P) :=
        hstep1.trans hdoob
    _ = 4 * ∫⁻ ω, (∫⁻ s, ‖σ (Xk s ω) - σ (X s ω)‖ₑ ^ 2 ∂timeMeasure t) ∂P := by rw [hprod]
    _ ≤ 4 * ∫⁻ ω, ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) *
          (runningSupNorm (Xk - X) t ω) ^ 2 ∂P := mul_le_mul' le_rfl (lintegral_mono_ae hinner)
    _ = 4 * (ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) *
          ∫⁻ ω, (runningSupNorm (Xk - X) t ω) ^ 2 ∂P) := by
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top)]
    _ = _ := by ring

private lemma picard_ito_tendstoInMeasure {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {σ : ℝ → ℝ} {L : ℝ} (hσ_lip : ∀ x y, |σ x - σ y| ≤ L * |x - y|)
    {Xseq Iseq : ℕ → ℝ≥0 → Ω → ℝ} {X I : ℝ≥0 → Ω → ℝ}
    (hXseq_cont : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ Xseq k t ω))
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσk_bi : ∀ k, BrownianIntegrable ℱ P (fun s ω ↦ σ (Xseq k s ω)))
    (hσ_bi : BrownianIntegrable ℱ P (fun s ω ↦ σ (X s ω)))
    (hIk : ∀ k, IsItoIntegral ℱ P W (fun s ω ↦ σ (Xseq k s ω)) (Iseq k))
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ σ (X s ω)) I) {t : ℝ≥0} {K : ℕ}
    (hK : ∀ k ≥ K, ∫⁻ ω, (runningSupNorm (Xseq k - X) t ω) ^ 2 ∂P ≤
      4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)) :
    TendstoInMeasure P (fun k ↦ Iseq k t) atTop (I t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hL2_0 : Tendsto (fun k ↦ ∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P) atTop (𝓝 0) := by
    have hbd : ∀ k ≥ K, ∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P ≤
        16 * ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) :=
      fun k hk ↦ ((picard_ito_l2_bound hW hcW hσ_lip (hXseq_cont k) hX_cont
        (hσk_bi k) hσ_bi (hIk k) hI t).trans (mul_le_mul' le_rfl (hK k hk))).trans_eq (by ring)
    have hlim0 : Tendsto (fun k : ℕ ↦ 16 * ENNReal.ofReal (L ^ 2) * (t : ℝ≥0∞) *
        (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ ((1 / 4 : ℝ≥0) ^ k : ℝ≥0)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ≥0)) bot_le
          (by rw [← NNReal.coe_lt_coe]; norm_num)
      simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_coe.mpr h1)
        (Or.inr (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
          ENNReal.coe_ne_top))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim0
      (.of_forall fun _ ↦ bot_le) (eventually_atTop.mpr ⟨K, hbd⟩)
  intro ε hε
  have hε' : (min ε 1) ^ 2 ≠ 0 := pow_ne_zero 2 (lt_min hε zero_lt_one).ne'
  have hε'_top : (min ε 1) ^ 2 ≠ ⊤ :=
    ENNReal.pow_ne_top ((min_le_right ε 1).trans_lt ENNReal.one_lt_top).ne
  have hdiv0 : Tendsto (fun k ↦ (∫⁻ ω, ‖Iseq k t ω - I t ω‖ₑ ^ 2 ∂P) / (min ε 1) ^ 2)
      atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using ENNReal.Tendsto.mul_const hL2_0 (Or.inr (ENNReal.inv_ne_top.mpr hε'))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv0
    (fun _ ↦ bot_le) fun k ↦ ?_
  have hsub : {ω | ε ≤ edist (Iseq k t ω) (I t ω)} ⊆
      {ω | (min ε 1) ^ 2 ≤ ‖Iseq k t ω - I t ω‖ₑ ^ 2} := fun ω hω ↦ by
    have hω' : ε ≤ ‖Iseq k t ω - I t ω‖ₑ := by
      simpa only [Set.mem_ofPred, eDist_eq_eNorm_sub] using hω
    exact Set.mem_ofPred.mpr (pow_le_pow_left ((min_le_left ε 1).trans hω') 2)
  have hmem_k :=
    ((properties_of_isItoIntegral_brownianIntegrable hW hcW (hσk_bi k) (hIk k)).2.1 t).sub
      ((properties_of_isItoIntegral_brownianIntegrable hW hcW hσ_bi hI).2.1 t)
  have hmark := mul_meas_ge_le_lintegral₀ (hmem_k.aestronglyMeasurable.eNorm.pow_const 2)
    ((min ε 1) ^ 2)
  refine (measure_mono hsub).trans
    ((ENNReal.le_div_iff_mul_le (Or.inl hε') (Or.inl hε'_top)).mpr ?_)
  rwa [mul_comm]

/-- **Strong existence of 1D globally Lipschitz Itô SDEs**: given an almost surely continuous
filtered pre-Brownian motion $(\mathcal{F}, W, P)$, globally Lipschitz coefficients $\mu, \sigma$,
and an $\mathcal{F}_0$-measurable square-integrable initial condition $\xi$, there exists a
continuous, strongly predictable solution $(X, I)$ with finite $L^2$ running suprema on every
finite horizon. -/
theorem exists_lipschitz_itoSDE {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {μ σ : ℝ → ℝ}
    (hLip : ∃ L ≥ 0, (∀ x y, |μ x - μ y| ≤ L * |x - y|) ∧ (∀ x y, |σ x - σ y| ≤ L * |x - y|))
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_mem : MemLp ξ 2 P) :
    ∃ (X I : ℝ≥0 → Ω → ℝ),
      IsStronglyPredictable ℱ X ∧
      (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
      (∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤) ∧
      BrownianIntegrable ℱ P (fun t ω ↦ μ (X t ω)) ∧
      BrownianIntegrable ℱ P (fun t ω ↦ σ (X t ω)) ∧
      IsItoIntegral ℱ P W (fun t ω ↦ σ (X t ω)) I ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨L, hL, hμ_lip, hσ_lip⟩ := hLip
  obtain ⟨hμ_cont, hμ_lin₀⟩ := linear_growth_of_lipschitz hL hμ_lip
  obtain ⟨hσ_cont, hσ_lin₀⟩ := linear_growth_of_lipschitz hL hσ_lip
  let A : ℝ := L + |μ 0| + |σ 0|
  have hμ_lin : ∀ x, |μ x| ≤ A * (1 + |x|) := fun x ↦
    (hμ_lin₀ x).trans (by nlinarith [abs_nonneg x, abs_nonneg (σ 0)])
  have hσ_lin : ∀ x, |σ x| ≤ A * (1 + |x|) := fun x ↦
    (hσ_lin₀ x).trans (by nlinarith [abs_nonneg x, abs_nonneg (μ 0)])
  have hst0 : Nonempty (PicardState ℱ W P μ σ) := by
    let X₀ : ℝ≥0 → Ω → ℝ := fun _ ω ↦ ξ ω
    have hX₀_adp : StronglyAdapted ℱ X₀ := fun _ ↦ hξ_meas.mono (ℱ.mono bot_le)
    have hX₀_pred : IsStronglyPredictable ℱ X₀ :=
      hX₀_adp.isStronglyPredictable_of_continuous fun _ ↦ continuous_const
    have hX₀_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X₀ T ω) ^ 2 ∂P < ⊤ := fun _ ↦
      (lintegral_mono fun _ ↦ pow_le_pow_left
        (runningSupNorm_le_of_forall fun _ _ ↦ le_rfl) 2).trans_lt
        (lintegral_sq_eNorm_lt_top_of_memLp hξ_mem)
    have hμ0 := bi_comp_of_lin hX₀_pred (.of_forall fun _ ↦ continuous_const)
      hX₀_sup hμ_cont.measurable hμ_lin
    have hσ0 := bi_comp_of_lin hX₀_pred (.of_forall fun _ ↦ continuous_const)
      hX₀_sup hσ_cont.measurable hσ_lin
    obtain ⟨I₀, hI₀_ito, hI₀_pred, _, _, _, _, _, _⟩ :=
      exists_isItoIntegral_of_brownianIntegrable hW hcW hσ0
    exact ⟨⟨X₀, I₀, hX₀_pred, .of_forall fun _ ↦ continuous_const, hX₀_sup, hμ0, hσ0,
      hI₀_ito, hI₀_pred⟩⟩
  let stepFn := fun s ↦ Classical.choice
    (picard_step hW hcW hμ_cont.measurable hσ_cont.measurable hμ_lin hσ_lin hξ_meas hξ_mem s)
  let seq : ℕ → PicardState ℱ W P μ σ :=
    fun k ↦ Nat.rec (Classical.choice hst0) (fun _ s ↦ (stepFn s).val) k
  have hseq_eq : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      (seq (k + 1)).X t ω =
        ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ ((seq k).X u.toNNReal ω)) + (seq k).I t ω :=
    fun k ↦ (stepFn (seq k)).property
  let Xseq : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ (seq k).X
  let Iseq : ℕ → ℝ≥0 → Ω → ℝ := fun k ↦ (seq k).I
  have hdiff_sup_fin : ∀ (k : ℕ) (T : ℝ≥0),
      ∫⁻ ω, (runningSupNorm (Xseq (k + 1) - Xseq k) T ω) ^ 2 ∂P < ⊤ := fun k T ↦
    lintegral_sq_runningSupNorm_sub_lt_top (seq (k + 1)).hX_pred.stronglyAdapted
      ((seq (k + 1)).hX_sup T) ((seq k).hX_sup T)
  have hfac : ∀ (T : ℝ≥0) (k : ℕ),
      (∫⁻ ω, (runningSupNorm (Xseq (k + 1) - Xseq k) T ω) ^ 2 ∂P).toReal ≤
        (∫⁻ ω, (runningSupNorm (Xseq 1 - Xseq 0) T ω) ^ 2 ∂P).toReal *
          ((2 * L ^ 2 * ((T : ℝ) + 4) * (T : ℝ)) ^ k / (k.factorial : ℝ)) := by
    intro T k
    let φ : ℕ → ℝ → ℝ := fun j r ↦
      (∫⁻ ω, (runningSupNorm (Xseq (j + 1) - Xseq j) r.toNNReal ω) ^ 2 ∂P).toReal
    have hφ_mono : ∀ j, MonotoneOn (φ j) (Icc 0 (T : ℝ)) := fun j r₁ _ r₂ _ h12 ↦
      ENNReal.toReal_mono (hdiff_sup_fin j r₂.toNNReal).ne
        (lintegral_mono fun ω ↦ pow_le_pow_left (runningSupNorm_mono (Real.toNNReal_mono h12) ω) 2)
    have hφ_step : ∀ j, ∀ r ∈ Icc (0 : ℝ) (T : ℝ),
        φ (j + 1) r ≤ (2 * L ^ 2 * ((T : ℝ) + 4)) * ∫ u in (0 : ℝ)..r, φ j u := fun j r hr ↦ by
      have htT : r.toNNReal ≤ T := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr.1]; exact hr.2
      have hdiff_j : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
          Xseq (j + 2) t ω - Xseq (j + 1) t ω =
            (∫ u in (0 : ℝ)..(t : ℝ), μ (Xseq (j + 1) u.toNNReal ω)) -
            (∫ u in (0 : ℝ)..(t : ℝ), μ (Xseq j u.toNNReal ω)) + (Iseq (j + 1) t ω - Iseq j t ω) :=
        ((hseq_eq (j + 1)).and (hseq_eq j)).mono fun _ h t ↦ by
          dsimp only [Xseq, Iseq]; rw [h.1 t, h.2 t]; ring
      have h := lintegral_sq_runningSupNorm_diff_step_le hW hcW hL hμ_lip hσ_lip
        (seq (j + 1)).hX_pred (seq j).hX_pred (seq (j + 1)).hX_cont (seq j).hX_cont
        (seq (j + 1)).hX_sup (seq j).hX_sup (seq (j + 1)).hI_ito (seq j).hI_ito hdiff_j htT
      rwa [Real.coe_toNNReal r hr.1] at h
    simpa only [φ, Real.toNNReal_coe, Nat.zero_add] using iterated_integral_factorial_bound (φ := φ)
      (T := (T : ℝ)) (C := 2 * L ^ 2 * ((T : ℝ) + 4)) (M := φ 0 (T : ℝ)) (by positivity) hφ_mono
      (fun r hr ↦ hφ_mono 0 hr ⟨T.coe_nonneg, le_rfl⟩ hr.2) hφ_step k (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩
  have hmul4 : ∀ (M C : ℝ) (n : ℕ),
      M * (C ^ n / (n.factorial : ℝ)) = (1 / 4 : ℝ) ^ n * (M * ((4 * C) ^ n / (n.factorial : ℝ))) :=
    fun M C n ↦ by
      have h14 : (1 / 4 : ℝ) ^ n * (4 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [mul_pow]; linear_combination -M * (C ^ n / (n.factorial : ℝ)) * h14
  have h_unif_N : ∀ N : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      runningSupNorm (Xseq (n + 1) - Xseq n) N ω ≤ (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro N
    set M : ℝ := (∫⁻ ω, (runningSupNorm (Xseq 1 - Xseq 0) N ω) ^ 2 ∂P).toReal
    set C : ℝ := 2 * L ^ 2 * ((N : ℝ) + 4) * (N : ℝ)
    have hterm : ∀ n : ℕ, P {ω | (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) <
        runningSupNorm (Xseq (n + 1) - Xseq n) N ω} ≤
        ENNReal.ofReal (M * ((4 * C) ^ n / (n.factorial : ℝ))) := fun n ↦ by
      have hmeas_sup : Measurable (fun ω ↦ (runningSupNorm (Xseq (n + 1) - Xseq n) N ω) ^ 2) :=
        ((measurable_runningSupNorm ((seq (n + 1)).hX_pred.stronglyAdapted.sub
          (seq n).hX_pred.stronglyAdapted) N).mono (ℱ.le N) le_rfl).pow_const 2
      have hsub : {ω | (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) <
            runningSupNorm (Xseq (n + 1) - Xseq n) N ω} ⊆
          {ω | ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 2) ≤
            (runningSupNorm (Xseq (n + 1) - Xseq n) N ω) ^ 2} :=
        fun _ hω ↦ Set.mem_ofPred.mpr (pow_le_pow_left (le_of_lt (Set.mem_ofPred.mp hω)) 2)
      have hmark : ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 2) *
          P {ω | (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) < runningSupNorm (Xseq (n + 1) - Xseq n) N ω} ≤
          ENNReal.ofReal (M * (C ^ n / (n.factorial : ℝ))) := by
        calc _ ≤ ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 2) *
              P {ω | ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 2) ≤
                (runningSupNorm (Xseq (n + 1) - Xseq n) N ω) ^ 2} := by gcongr
          _ ≤ ∫⁻ ω, (runningSupNorm (Xseq (n + 1) - Xseq n) N ω) ^ 2 ∂P :=
              mul_meas_ge_le_lintegral₀ hmeas_sup.aemeasurable _
          _ = ENNReal.ofReal ((∫⁻ ω, (runningSupNorm (Xseq (n + 1) - Xseq n) N ω) ^ 2 ∂P).toReal) :=
              (ENNReal.ofReal_toReal (hdiff_sup_fin n N).ne).symm
          _ ≤ ENNReal.ofReal (M * (C ^ n / (n.factorial : ℝ))) :=
              ENNReal.ofReal_le_ofReal (by simpa [M, C] using hfac N n)
      have hpow2 : ((((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) ^ 2) = ENNReal.ofReal ((1 / 4 : ℝ) ^ n) := by
        rw [← ENNReal.coe_pow, ← pow_mul, Nat.mul_comm, pow_mul, ← ENNReal.ofReal_coe_nnreal]
        push_cast; norm_num
      rw [hpow2, hmul4 M C n, ENNReal.ofReal_mul (by positivity)] at hmark
      exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (by positivity)).ne'
        ENNReal.ofReal_ne_top).mp hmark
    have hsum : (∑' n : ℕ, P {ω | (((1 / 2 : ℝ≥0) ^ n : ℝ≥0) : ℝ≥0∞) <
        runningSupNorm (Xseq (n + 1) - Xseq n) N ω}) ≠ ⊤ := by
      have hs : Summable fun n : ℕ ↦ M * ((4 * C) ^ n / (n.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial (4 * C)).mul_left M
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n, M * ((4 * C) ^ n / (n.factorial : ℝ))))
        ENNReal.ofReal_ne_top ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hs]
      exact tsum_le_tsum hterm
    exact (ae_eventually_notMem hsum).mono fun _ hω ↦ hω.mono fun _ hn ↦ not_lt.mp hn
  let X₀ : ℝ≥0 → Ω → ℝ := fun t ω ↦
    EReal.toReal (Filter.limsup (fun k ↦ (Xseq k t ω : EReal)) atTop)
  have hX₀_adp : StronglyAdapted ℱ X₀ := fun t ↦
    (measurable_ereal_toReal.comp (Measurable.limsup fun k ↦
      measurable_coe_real_ereal.comp
        ((seq k).hX_pred.stronglyAdapted t).measurable)).stronglyMeasurable
  have hX₀_unif : ∀ᵐ ω ∂P, ∀ N : ℕ,
      TendstoUniformlyOn (fun k t ↦ Xseq k t ω) (fun t ↦ X₀ t ω) atTop (Icc (0 : ℝ≥0) N) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (seq k).hX_cont,
      ae_all_iff.mpr h_unif_N] with ω hωc hωu N
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hωu N)
    refine tendstoUniformlyOn_of_geometric_diff (M := M) fun m hm t ht ↦ ?_
    have h1 := (le_runningSupNorm_of_continuous (X := Xseq (m + 1) - Xseq m)
      ((hωc (m + 1)).sub (hωc m)) ht.2).trans (hM m hm)
    rw [Pi.sub_apply, Real.eNorm_eq_ofReal_abs,
      show (((1 / 2 : ℝ≥0) ^ m : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) by
        rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hX₀_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₀ t ω) := by
    filter_upwards [ae_all_iff.mpr fun k ↦ (seq k).hX_cont, hX₀_unif] with ω hωc hωl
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
  have htail_L2 : ∀ T : ℝ≥0, ∃ K : ℕ, ∀ k ≥ K,
      ∫⁻ ω, (runningSupNorm (Xseq k - X) T ω) ^ 2 ∂P ≤ 4 * (((1 / 4 : ℝ≥0) ^ k : ℝ≥0) : ℝ≥0∞) :=
        fun T ↦ by
    set M : ℝ := (∫⁻ ω, (runningSupNorm (Xseq 1 - Xseq 0) T ω) ^ 2 ∂P).toReal
    set C : ℝ := 2 * L ^ 2 * ((T : ℝ) + 4) * (T : ℝ)
    have hlim0 : Tendsto (fun n : ℕ ↦ M * ((4 * C) ^ n / (n.factorial : ℝ))) atTop (𝓝 0) := by
      simpa using ((Real.summable_pow_div_factorial (4 * C)).tendsto_atTop_zero).const_mul M
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlim0.eventually (eventually_lt_nhds zero_lt_one))
    obtain ⟨N, hN⟩ := exists_nat_ge T
    refine ⟨K, fun k hk ↦ lintegral_sq_runningSupNorm_tail_le
      (fun m ↦ (seq m).hX_pred.stronglyAdapted)
      (hX_unif.mono fun ω hω t ht ↦ (hω N).tendsto_at ⟨bot_le, ht.trans hN⟩) (fun n hn ↦ ?_) hk⟩
    have h1 : (∫⁻ ω, (runningSupNorm (Xseq (n + 1) - Xseq n) T ω) ^ 2 ∂P).toReal ≤
      (1 / 4 : ℝ) ^ n := by
      have h2 := hfac T n
      rw [hmul4 M C n] at h2
      exact h2.trans (mul_le_of_le_one_right (by positivity) (hK n hn).le)
    rw [(ENNReal.ofReal_toReal (hdiff_sup_fin n T).ne).symm]
    exact (ENNReal.ofReal_le_ofReal h1).trans_eq
      (by rw [← ENNReal.ofReal_coe_nnreal]; push_cast; rfl)
  have hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤ := fun T ↦ by
    obtain ⟨K, hK⟩ := htail_L2 T
    have hXeq : X = Xseq K - (Xseq K - X) := by ext t ω; simp
    rw [hXeq]
    exact lintegral_sq_runningSupNorm_sub_lt_top (seq K).hX_pred.stronglyAdapted ((seq K).hX_sup T)
      ((hK K le_rfl).trans_lt (ENNReal.mul_lt_top (by norm_num) ENNReal.coe_lt_top))
  have hμX_bi := bi_comp_of_lin hX_pred hX_cont hX_sup hμ_cont.measurable hμ_lin
  have hσX_bi := bi_comp_of_lin hX_pred hX_cont hX_sup hσ_cont.measurable hσ_lin
  obtain ⟨I, hI_ito, _, _, _, _, _, _, _⟩ :=
    exists_isItoIntegral_of_brownianIntegrable hW hcW hσX_bi
  have hSDE : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I t ω := by
    have hRHS_cont : ∀ᵐ ω ∂P, Continuous
        (fun t : ℝ≥0 ↦ ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I t ω) :=
      ((ae_continuous_drift_of_brownianIntegrable hμX_bi).and hI_ito.ae_continuous).mono
        fun _ h ↦ (continuous_const.add h.1).add h.2
    refine indist_of_forall_ae_eq hX_cont hRHS_cont fun t ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge t
    obtain ⟨K, hK⟩ := htail_L2 t
    have hdrift_lim := picard_drift_tendsto_ae hL hμ_lip (fun k ↦ (seq k).hX_cont) hX_cont hX_unif t
    have hI_meas := picard_ito_tendstoInMeasure hW hcW hσ_lip (fun k ↦ (seq k).hX_cont) hX_cont
      (fun k ↦ (seq k).hσ_bi) hσX_bi (fun k ↦ (seq k).hI_ito) hI_ito hK
    obtain ⟨ns, hns, hI_ae⟩ := hI_meas.exists_seq_tendsto_ae
    filter_upwards [hX_unif, hdrift_lim, hI_ae, ae_all_iff.mpr hseq_eq] with ω hωX hωD hωI hωeq
    have hL : Tendsto (fun j ↦ Xseq (ns j + 1) t ω) atTop (𝓝 (X t ω)) :=
      ((hωX N).tendsto_at ⟨bot_le, hN⟩).comp ((tendsto_add_atTop_nat 1).comp hns.tendsto_atTop)
    have hR : Tendsto (fun j ↦ ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (Xseq (ns j) u.toNNReal ω)) +
        Iseq (ns j) t ω) atTop (𝓝 (ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (X u.toNNReal ω)) + I t ω)) :=
      (tendsto_const_nhds.add (hωD.comp hns.tendsto_atTop)).add hωI
    rw [show (fun j ↦ Xseq (ns j + 1) t ω) =
      fun j ↦ ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), μ (Xseq (ns j) u.toNNReal ω)) + Iseq (ns j) t ω from
      funext fun j ↦ hωeq (ns j) t] at hL
    exact tendsto_nhds_unique hL hR
  exact ⟨X, I, hX_pred, hX_cont, hX_sup, hμX_bi, hσX_bi, hI_ito, hSDE⟩

end PicardExistence

/-! ### 5. Base and sharpness witnesses -/

section Witnesses

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Affine-drift base witness**: for constant drift $\mu(x) = c$, zero diffusion $\sigma(x) = 0$,
and an $\mathcal{F}_0$-measurable square-integrable initial condition $\xi$, the explicit affine
process $X_t(\omega) = \xi(\omega) + c t$ with $I = 0$ solves the Itô SDE and satisfies all
regularity and $L^2$-sup properties of `exists_lipschitz_itoSDE`. -/
theorem affine_itoSDE_solution {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (c : ℝ)
    {ξ : Ω → ℝ} (hξ_meas : StronglyMeasurable[ℱ 0] ξ) (hξ_mem : MemLp ξ 2 P) :
    let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω + c * (t : ℝ)
    let I : ℝ≥0 → Ω → ℝ := fun _ _ ↦ 0
    IsStronglyPredictable ℱ X ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    (∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤) ∧
    BrownianIntegrable ℱ P (fun t ω ↦ (fun _ : ℝ ↦ c) (X t ω)) ∧
    BrownianIntegrable ℱ P (fun t ω ↦ (fun _ : ℝ ↦ (0 : ℝ)) (X t ω)) ∧
    IsItoIntegral ℱ P W (fun t ω ↦ (fun _ : ℝ ↦ (0 : ℝ)) (X t ω)) I ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω = ξ ω + (∫ u in (0 : ℝ)..(t : ℝ), (fun _ : ℝ ↦ c) (X u.toNNReal ω)) + I t ω) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  dsimp only
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ ξ ω + c * (t : ℝ)
  have hX_adp : StronglyAdapted ℱ X := fun _ ↦
    (hξ_meas.mono (ℱ.mono bot_le)).add stronglyMeasurable_const
  have hX_cont : ∀ ω, Continuous (fun t ↦ X t ω) := fun _ ↦
    continuous_const.add (continuous_const.mul NNReal.continuous_coe)
  have hX_pred : IsStronglyPredictable ℱ X := hX_adp.isStronglyPredictable_of_continuous hX_cont
  have hX_sup : ∀ T : ℝ≥0, ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P < ⊤ := fun T ↦ by
    have hpt : ∀ ω, runningSupNorm X T ω ≤ ‖ξ ω‖ₑ + ENNReal.ofReal (|c| * (T : ℝ)) := fun ω ↦
      runningSupNorm_le_of_forall fun s hs ↦ (eNorm_add_le _ _).trans (add_le_add le_rfl (by
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_nonneg s.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs) (abs_nonneg c))))
    have hle : ∫⁻ ω, (runningSupNorm X T ω) ^ 2 ∂P ≤
        2 * (∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P + ENNReal.ofReal ((|c| * (T : ℝ)) ^ 2)) := by
      calc _ ≤ ∫⁻ ω, 2 * (‖ξ ω‖ₑ ^ 2 + ENNReal.ofReal ((|c| * (T : ℝ)) ^ 2)) ∂P :=
            lintegral_mono fun ω ↦ (pow_le_pow_left (hpt ω) 2).trans
              ((add_sq_le_two_mul_ennreal _ _).trans_eq
                (by rw [ENNReal.ofReal_pow (by positivity) 2]))
        _ = _ := by
            rw [lintegral_const_mul' _ _ (by norm_num),
              lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact hle.trans_lt (ENNReal.mul_lt_top (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨lintegral_sq_eNorm_lt_top_of_memLp hξ_mem, ENNReal.ofReal_lt_top⟩))
  refine ⟨hX_pred, .of_forall hX_cont, hX_sup, ?_, ?_, IsItoIntegral.zero, ?_⟩
  · exact bi_comp_of_lin hX_pred (.of_forall hX_cont) hX_sup
      measurable_const (A := |c|) fun x ↦ by nlinarith [abs_nonneg x, abs_nonneg c]
  · exact bi_comp_of_lin hX_pred (.of_forall hX_cont) hX_sup
      measurable_const (A := 0) fun _ ↦ by simp
  · exact .of_forall fun _ _ ↦ by simp [intervalIntegral.integral_const, mul_comm]

/-- **Sharpness witness**: for unit initial condition $\xi \equiv 1$ and any drift $\mu$, the
identically zero pair $(X, I) = (0, 0)$ fails to satisfy the Itô SDE. -/
theorem not_zero_itoSDE_of_unit_initial {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (μ : ℝ → ℝ) :
    ¬ (∀ᵐ _ω ∂P, ∀ t : ℝ≥0,
        (0 : ℝ) = (1 : ℝ) + (∫ _u in (0 : ℝ)..(t : ℝ), μ 0) + 0) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  intro h; obtain ⟨_, hω⟩ := h.exists; simpa using hω 0

end Witnesses

end ProbabilityTheory

end
