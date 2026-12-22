module

public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import Mathlib.Topology.Order.IntermediateValue

/-!
# KL-Ball Exponential Integrability and Gibbs Variational Maximization

Measure-theoretic variational theory of Kullback–Leibler divergence balls and exponentially
tilted (Gibbs) probability measures on general measurable spaces, proved under standard Lean
axioms:

* `InformationTheory.klBall`: KL-divergence balls around a reference measure `μ₀`.
* `InformationTheory.exists_integrable_exp_div_of_forall_klBall_integrable`: Orlicz exponential
  integrability of a nonnegative observable `f` integrable across a positive-radius KL ball.
* `InformationTheory.toReal_klDiv_tilted_eq`, `InformationTheory.toReal_klDiv_tilted_self_eq`,
  `InformationTheory.klDiv_tilted_add_eq`, `InformationTheory.tilted_maximizes_of_klDiv_eq`,
  `InformationTheory.eq_tilted_of_maximizes`: Gibbs relative-entropy identities and uniqueness of
  the exponentially tilted maximizer of `∫ x, f x ∂μ` on a KL ball.
* `InformationTheory.tiltedKl` and `InformationTheory.existsUnique_tiltedKl_eq`: strict
  antitonicity, continuity, vanishing at infinity, and existence/uniqueness of the positive
  inverse-temperature multiplier `lam > 0` matching a prescribed KL radius.

## References

* Shenglun Yi, Mattia Zorzi, *Robust fixed-lag smoothing under model perturbations*,
  arXiv:2210.16802 (2022) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal Topology

namespace InformationTheory

/-! ### 1. KL-Divergence Balls -/

/-- KL-divergence ball `{μ | IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c}` centered at
a reference measure `μ₀`. -/
def klBall {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (c : ℝ) : Set (Measure α) :=
  {μ : Measure α | IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c}

/-- Defining equation for `klBall`. -/
theorem klBall_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (c : ℝ) :
    klBall μ₀ c = {μ : Measure α | IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c} := by
  rfl

/-- Membership characterization for `klBall`. -/
@[simp]
theorem mem_klBall_iff {α : Type*} [MeasurableSpace α] {μ μ₀ : Measure α} {c : ℝ} :
    μ ∈ klBall μ₀ c ↔ IsProbabilityMeasure μ ∧ klDiv μ μ₀ ≤ ENNReal.ofReal c := by rfl

/-- Any probability measure lies in its own KL ball of nonnegative radius. -/
theorem self_mem_klBall {α : Type*} [MeasurableSpace α] (μ₀ : Measure α)
    [IsProbabilityMeasure μ₀] {c : ℝ} (hc : 0 ≤ c) : μ₀ ∈ klBall μ₀ c := by
  refine ⟨inferInstance, ?_⟩
  rw [klDiv_self, ← ENNReal.ofReal_zero]
  exact ENNReal.ofReal_le_ofReal hc

/-! ### 2. Orlicz Exponential Integrability on Positive-Radius KL Balls -/

private lemma log_div_self_le_of_ge {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ k : ℕ, M ≤ k → Real.log (k : ℝ) / (k : ℝ) ≤ ε := by
  refine ⟨Nat.ceil ((2 / ε) ^ 2) + 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hsq : (2 / ε) ^ 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 / ε) ^ 2) ≤ k))
  have hsqrt : 2 / ε ≤ √(k : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / ε)]; exact Real.sqrt_le_sqrt hsq
  have hsqrt_pos : 0 < √(k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hlog : Real.log (k : ℝ) ≤ 2 * √(k : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (k : ℝ) = 2 * Real.log √(k : ℝ) := by
      rw [← Real.sq_sqrt hk_pos.le, Real.log_pow]; norm_num
    linarith
  have hdiv : Real.log (k : ℝ) / (k : ℝ) ≤ 2 / √(k : ℝ) := by
    rw [div_le_div_iff₀ hk_pos hsqrt_pos]
    calc Real.log (k : ℝ) * √(k : ℝ) ≤ 2 * √(k : ℝ) * √(k : ℝ) :=
          mul_le_mul_of_nonneg_right hlog hsqrt_pos.le
      _ = 2 * (k : ℝ) := by rw [mul_assoc, Real.mul_self_sqrt hk_pos.le]
  exact hdiv.trans ((div_le_iff₀ hsqrt_pos).mpr (by linarith [(div_le_iff₀ hε).mp hsqrt]))

private lemma half_pow_add_eq (c : ℝ) (j m : ℕ) :
    c / (2 : ℝ) ^ (m + j) = (c / (2 : ℝ) ^ j) * ((2 : ℝ)⁻¹) ^ m := by
  rw [pow_add, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

private lemma tsum_half_pow_add (c : ℝ) (j : ℕ) :
    ∑' m : ℕ, c / (2 : ℝ) ^ (m + j) = c * (2 : ℝ) / (2 : ℝ) ^ j := by
  simp_rw [half_pow_add_eq]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (by norm_num)]; ring

private lemma summable_half_pow_add (c : ℝ) (j : ℕ) :
    Summable fun m : ℕ ↦ c / (2 : ℝ) ^ (m + j) := by
  simp_rw [half_pow_add_eq]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _

/-- **Orlicz exponential integrability**: if a measurable nonnegative function `f` is integrable
with respect to every probability measure in a positive-radius KL ball around `μ₀`, then
`exp (f / lam)` is `μ₀`-integrable for some `lam > 0`. -/
theorem exists_integrable_exp_div_of_forall_klBall_integrable
    {α : Type*} [MeasurableSpace α] {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {c : ℝ} (hc : 0 < c) (hball : ∀ μ ∈ klBall μ₀ c, Integrable f μ) :
    ∃ lam > 0, Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ := by
  by_contra hno; push Not at hno
  have hno_mul : ∀ a > 0, ¬ Integrable (fun x ↦ Real.exp (a * f x)) μ₀ := fun a ha hint ↦
    hno a⁻¹ (inv_pos.mpr ha) (by simpa [div_inv_eq_mul, mul_comm] using hint)
  have hf_int : Integrable f μ₀ := hball μ₀ (self_mem_klBall μ₀ hc.le)
  let A : ℕ → Set α := fun k ↦ {x | (k : ℝ) ≤ f x ∧ f x < (k : ℝ) + 1}
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const hf_meas).inter (measurableSet_lt hf_meas measurable_const)
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro k j hkj; rw [Function.onFun, Set.disjoint_left]; intro x hxk hxj
    rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
      linarith [hxk.2, hxj.1]
    · have : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
      linarith [hxj.2, hxk.1]
  have hA_cover : ⋃ k : ℕ, A k = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨Nat.floor (f x), Nat.floor_le (hf_nonneg x), Nat.lt_floor_add_one (f x)⟩
  let p : ℕ → ℝ := fun k ↦ (μ₀ (A k)).toReal
  have hp_nonneg : ∀ k, 0 ≤ p k := fun _ ↦ ENNReal.toReal_nonneg
  have hp_ofReal : ∀ k, ENNReal.ofReal (p k) = μ₀ (A k) := fun k ↦
    ENNReal.ofReal_toReal (measure_ne_top μ₀ _)
  have hkp_summable : Summable fun k : ℕ ↦ (k : ℝ) * p k := by
    have hle : ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * p k) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ := by
      calc ∑' k : ℕ, ENNReal.ofReal ((k : ℝ) * p k)
          ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (f x) ∂μ₀ := tsum_le_tsum fun k ↦ by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), hp_ofReal k, ← setLIntegral_const]
            exact setLIntegral_mono_ae' (hA_meas k)
              (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal hx.1)
        _ = ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (f x) ∂μ₀ :=
            (lintegral_iUnion hA_meas hA_disj _).symm
        _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ₀ := by rw [hA_cover, Measure.restrict_univ]
    have hfin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)).mp hf_int.2
    convert ENNReal.summable_toReal (lt_of_le_of_lt hle hfin).ne using 1
    ext k; exact (ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg k) (hp_nonneg k))).symm
  rcases Filter.eventually_atTop.mp
      ((tendsto_order.mp hkp_summable.tendsto_atTop_zero).2 1 zero_lt_one) with ⟨N₀, hN₀⟩
  have htail : ∀ a > 0, ∀ N : ℕ, ∃ k ≥ N, Real.exp (-a * (k : ℝ)) / ((k : ℝ) ^ 2) < p k := by
    intro a ha N; by_contra hle; push Not at hle
    have hterm_sum : Summable fun k : ℕ ↦ Real.exp a * Real.exp (a * (k : ℝ)) * p k := by
      have hinv2 : Summable fun k : ℕ ↦ Real.exp a * (1 / ((k : ℝ) ^ 2)) :=
        (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (f := fun k ↦
          if k < max N 1 then Real.exp a * Real.exp (a * (k : ℝ)) * p k
          else Real.exp a * (1 / ((k : ℝ) ^ 2))) (fun k ↦ ?_) ?_
      · split_ifs with hk
        · exact le_rfl
        · have hk_pos : (0 : ℝ) < (k : ℝ) := by
            have : 1 ≤ k := le_trans (le_max_right N 1) (not_lt.mp hk); positivity
          calc Real.exp a * Real.exp (a * (k : ℝ)) * p k
              ≤ Real.exp a * Real.exp (a * (k : ℝ)) *
                  (Real.exp (-a * (k : ℝ)) / ((k : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left
                (hle k (le_trans (le_max_left N 1) (not_lt.mp hk))) (by positivity)
            _ = Real.exp a * (1 / ((k : ℝ) ^ 2)) := by
                rw [neg_mul, Real.exp_neg]; field_simp [(Real.exp_pos (a * (k : ℝ))).ne',
                  hk_pos.ne']
      · refine hinv2.congr_cofinite ?_; rw [Nat.cofinite_eq_atTop]
        filter_upwards [Filter.eventually_ge_atTop (max N 1)] with k hk; simp [not_lt.mpr hk]
    have hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (a * f x)) ∂μ₀ < ⊤ := by
      calc ∫⁻ x, ENNReal.ofReal (Real.exp (a * f x)) ∂μ₀
          = ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (Real.exp (a * f x)) ∂μ₀ := by
            rw [hA_cover, Measure.restrict_univ]
        _ = ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (Real.exp (a * f x)) ∂μ₀ :=
            lintegral_iUnion hA_meas hA_disj _
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (Real.exp a * Real.exp (a * (k : ℝ)) * p k) :=
            tsum_le_tsum fun k ↦ by
              rw [ENNReal.ofReal_mul (by positivity), hp_ofReal k, ← setLIntegral_const]
              refine setLIntegral_mono_ae' (hA_meas k)
                (ae_of_all _ fun x hx ↦ ENNReal.ofReal_le_ofReal ?_)
              rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hx.2])
        _ = ENNReal.ofReal (∑' k : ℕ, Real.exp a * Real.exp (a * (k : ℝ)) * p k) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hterm_sum).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    exact hno_mul a ha ⟨(Real.measurable_exp.comp (hf_meas.const_mul a)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr hfin⟩
  have hstep : ∀ (m prev : ℕ), ∃ k : ℕ,
      prev < k ∧ N₀ ≤ k ∧ 2 ^ (m + 2) ≤ k ∧
      Real.log (k : ℝ) / (k : ℝ) ≤ c / (2 : ℝ) ^ (m + 2) ∧
      Real.exp (-(c / (2 : ℝ) ^ (m + 2)) * (k : ℝ)) / ((k : ℝ) ^ 2) < p k := by
    intro m prev
    have ha_pos : 0 < c / (2 : ℝ) ^ (m + 2) := by positivity
    rcases log_div_self_le_of_ge ha_pos with ⟨M, hM⟩
    rcases htail (c / (2 : ℝ) ^ (m + 2)) ha_pos (max (max (prev + 1) N₀) (max (2 ^ (m + 2)) M))
      with ⟨k, hkB, hpk⟩
    refine ⟨k, by omega, le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hkB,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hkB,
      hM k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hkB), hpk⟩
  obtain ⟨kSeq, hk0, hk_succ⟩ : ∃ kSeq : ℕ → ℕ,
      kSeq 0 = (hstep 0 0).choose ∧ ∀ m, kSeq (m + 1) = (hstep (m + 1) (kSeq m)).choose :=
    ⟨Nat.rec (hstep 0 0).choose (fun m prev ↦ (hstep (m + 1) prev).choose), rfl, fun _ ↦ rfl⟩
  have hk_spec : ∀ m, N₀ ≤ kSeq m ∧ 2 ^ (m + 2) ≤ kSeq m ∧
      Real.log (kSeq m : ℝ) / (kSeq m : ℝ) ≤ c / (2 : ℝ) ^ (m + 2) ∧
      Real.exp (-(c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ)) / ((kSeq m : ℝ) ^ 2) < p (kSeq m) := by
    rintro (_ | m)
    · rw [hk0]; exact (hstep 0 0).choose_spec.2
    · rw [hk_succ]; exact (hstep (m + 1) (kSeq m)).choose_spec.2
  have hk_strict : StrictMono kSeq :=
    strictMono_nat_of_lt_succ fun m ↦ by rw [hk_succ]; exact (hstep (m + 1) (kSeq m)).choose_spec.1
  have hk_pos : ∀ m, (0 : ℝ) < (kSeq m : ℝ) := fun m ↦
    Nat.cast_pos.mpr (lt_of_lt_of_le (pow_pos (by omega : 0 < 2) (m + 2)) (hk_spec m).2.1)
  let w : ℕ → ℝ := fun m ↦ 1 / (kSeq m : ℝ)
  have hw_pos : ∀ m, 0 < w m := fun m ↦ one_div_pos.mpr (hk_pos m)
  have hp_pos : ∀ m, 0 < p (kSeq m) := fun m ↦
    lt_trans (div_pos (Real.exp_pos _) (sq_pos_of_pos (hk_pos m))) (hk_spec m).2.2.2
  have hp_lt_w : ∀ m, p (kSeq m) < w m := fun m ↦ by
    rw [show w m = 1 / (kSeq m : ℝ) from rfl, lt_div_iff₀ (hk_pos m), mul_comm]
    exact hN₀ (kSeq m) (hk_spec m).1
  have hw_le : ∀ m, w m ≤ 1 / (2 : ℝ) ^ (m + 2) := fun m ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (hk_spec m).2.1)
  have hw_sum : Summable w :=
    Summable.of_nonneg_of_le (fun m ↦ (hw_pos m).le) hw_le (summable_half_pow_add 1 2)
  have hp_sum : Summable fun m ↦ p (kSeq m) :=
    Summable.of_nonneg_of_le (fun _ ↦ hp_nonneg _) (fun m ↦ (hp_lt_w m).le) hw_sum
  let W : ℝ := ∑' m, w m
  let P : ℝ := ∑' m, p (kSeq m)
  have hW_le : W ≤ 2⁻¹ := by
    calc W ≤ ∑' m : ℕ, 1 / (2 : ℝ) ^ (m + 2) :=
          hw_sum.tsum_le_tsum hw_le (summable_half_pow_add 1 2)
      _ = 1 * 2 / (2 : ℝ) ^ 2 := tsum_half_pow_add 1 2
      _ = 2⁻¹ := by norm_num
  have hP_lt_W : P < W :=
    hp_sum.tsum_lt_tsum (i := 0) (fun m ↦ (hp_lt_w m).le) (hp_lt_w 0) hw_sum
  have h1W_pos : 0 < 1 - W := by linarith
  have h1P_pos : 0 < 1 - P := by linarith
  let r₀ : ℝ := (1 - W) / (1 - P)
  have hr₀_pos : 0 < r₀ := div_pos h1W_pos h1P_pos
  have hr₀_lt_one : r₀ < 1 := (div_lt_one h1P_pos).mpr (by linarith)
  have hAk_meas : ∀ m, MeasurableSet (A (kSeq m)) := fun m ↦ hA_meas (kSeq m)
  have hAk_disj : Pairwise (Function.onFun Disjoint fun m ↦ A (kSeq m)) :=
    fun _ _ hne ↦ hA_disj (hk_strict.injective.ne hne)
  let S : Set α := ⋃ m : ℕ, A (kSeq m)
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion hAk_meas
  have hμ₀_S : μ₀ S = ENNReal.ofReal P := by
    dsimp only [S, P]
    rw [measure_iUnion hAk_disj hAk_meas,
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ hp_nonneg _) hp_sum]
    exact tsum_congr fun m ↦ (hp_ofReal (kSeq m)).symm
  have hμ₀_Sc : μ₀ Sᶜ = ENNReal.ofReal (1 - P) := by
    rw [measure_compl hS_meas (measure_ne_top μ₀ S), measure_univ, hμ₀_S,
      ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (tsum_nonneg fun _ ↦ hp_nonneg _)]
  let ρ : α → ℝ≥0∞ := fun x ↦ Sᶜ.indicator (fun _ ↦ ENNReal.ofReal r₀) x +
    ∑' m : ℕ, (A (kSeq m)).indicator (fun _ ↦ ENNReal.ofReal (w m / p (kSeq m))) x
  have hρ_meas : Measurable ρ := (measurable_const.indicator hS_meas.compl).add
    (Measurable.tsum fun m ↦ measurable_const.indicator (hAk_meas m))
  have hρ_Sc : ∀ x ∈ Sᶜ, ρ x = ENNReal.ofReal r₀ := fun x hx ↦ by
    have hnot : ∀ m, x ∉ A (kSeq m) := fun m hm ↦ hx (Set.mem_iUnion.mpr ⟨m, hm⟩)
    simp [ρ, hx, hnot]
  have hρ_Ak : ∀ m, ∀ x ∈ A (kSeq m), ρ x = ENNReal.ofReal (w m / p (kSeq m)) := fun m x hx ↦ by
    have hnotSc : x ∉ Sᶜ := fun h ↦ h (Set.mem_iUnion.mpr ⟨m, hx⟩)
    have htsum : ∑' j : ℕ, (A (kSeq j)).indicator
        (fun _ ↦ ENNReal.ofReal (w j / p (kSeq j))) x = ENNReal.ofReal (w m / p (kSeq m)) := by
      rw [tsum_eq_single m]
      · simp [hx]
      · intro j hj; simp [Set.disjoint_left.mp (hAk_disj hj.symm) hx]
    simp [ρ, hnotSc, htsum]
  let μ : Measure α := μ₀.withDensity ρ
  have hμ_prob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← lintegral_add_compl _ hS_meas, add_comm, lintegral_iUnion hAk_meas hAk_disj]
    have hSc_int : ∫⁻ x in Sᶜ, ρ x ∂μ₀ = ENNReal.ofReal (1 - W) := by
      rw [setLIntegral_congr_fun hS_meas.compl hρ_Sc, setLIntegral_const, hμ₀_Sc,
        ← ENNReal.ofReal_mul hr₀_pos.le, div_mul_cancel₀ _ h1P_pos.ne']
    have hAk_int : ∀ m, ∫⁻ x in A (kSeq m), ρ x ∂μ₀ = ENNReal.ofReal (w m) := fun m ↦ by
      rw [setLIntegral_congr_fun (hAk_meas m) (hρ_Ak m), setLIntegral_const, ← hp_ofReal (kSeq m),
        ← ENNReal.ofReal_mul (div_nonneg (hw_pos m).le (hp_pos m).le),
        div_mul_cancel₀ _ (hp_pos m).ne']
    simp_rw [hSc_int, hAk_int]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ (hw_pos m).le) hw_sum,
      ← ENNReal.ofReal_add h1W_pos.le (tsum_nonneg fun m ↦ (hw_pos m).le)]
    simp [W]
  have hkl_le : klDiv μ μ₀ ≤ ENNReal.ofReal c := by
    rw [klDiv_eq_lintegral_klFun_of_ac (withDensity_absolutelyContinuous μ₀ ρ)]
    have hcongr : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv μ₀ x).toReal) ∂μ₀ =
        ∫⁻ x, ENNReal.ofReal (klFun (ρ x).toReal) ∂μ₀ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_withDensity μ₀ hρ_meas] with x hx; dsimp only [μ]; rw [hx]
    rw [hcongr, ← lintegral_add_compl _ hS_meas, add_comm, lintegral_iUnion hAk_meas hAk_disj]
    have hSc_term : ∫⁻ x in Sᶜ, ENNReal.ofReal (klFun (ρ x).toReal) ∂μ₀ =
        ENNReal.ofReal (klFun r₀ * (1 - P)) := by
      rw [setLIntegral_congr_fun hS_meas.compl
          (fun x hx ↦ by rw [hρ_Sc x hx, ENNReal.toReal_ofReal hr₀_pos.le]),
        setLIntegral_const, hμ₀_Sc, ← ENNReal.ofReal_mul (klFun_nonneg hr₀_pos.le)]
    have hAk_term : ∀ m, ∫⁻ x in A (kSeq m), ENNReal.ofReal (klFun (ρ x).toReal) ∂μ₀ =
        ENNReal.ofReal (klFun (w m / p (kSeq m)) * p (kSeq m)) := fun m ↦ by
      have hdiv_nn : 0 ≤ w m / p (kSeq m) := div_nonneg (hw_pos m).le (hp_pos m).le
      rw [setLIntegral_congr_fun (hAk_meas m)
          (fun x hx ↦ by rw [hρ_Ak m x hx, ENNReal.toReal_ofReal hdiv_nn]),
        setLIntegral_const, ← hp_ofReal (kSeq m), ← ENNReal.ofReal_mul (klFun_nonneg hdiv_nn)]
    simp_rw [hSc_term, hAk_term]
    have hlog_bound : ∀ m, w m * Real.log (w m / p (kSeq m)) ≤ c / (2 : ℝ) ^ (m + 1) := fun m ↦ by
      have hexp_pos := Real.exp_pos ((c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ))
      have hlt : w m / p (kSeq m) <
          (kSeq m : ℝ) * Real.exp ((c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ)) := by
        rw [div_lt_iff₀ (hp_pos m)]
        calc w m = (kSeq m : ℝ) * Real.exp ((c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ)) *
              (Real.exp (-(c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ)) / ((kSeq m : ℝ) ^ 2)) := by
              simp only [w, neg_mul, Real.exp_neg]; field_simp [hexp_pos.ne', (hk_pos m).ne']
          _ < _ := mul_lt_mul_of_pos_left (hk_spec m).2.2.2 (mul_pos (hk_pos m) hexp_pos)
      have hlog_lt : Real.log (w m / p (kSeq m)) <
          Real.log (kSeq m : ℝ) + (c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ) := by
        calc Real.log (w m / p (kSeq m))
            < Real.log ((kSeq m : ℝ) * Real.exp ((c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ))) :=
              Real.log_lt_log (div_pos (hw_pos m) (hp_pos m)) hlt
          _ = Real.log (kSeq m : ℝ) + (c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ) := by
              rw [Real.log_mul (hk_pos m).ne' hexp_pos.ne', Real.log_exp]
      have hmul := mul_lt_mul_of_pos_left hlog_lt (hw_pos m)
      have hrhs : w m * (Real.log (kSeq m : ℝ) + (c / (2 : ℝ) ^ (m + 2)) * (kSeq m : ℝ)) =
          Real.log (kSeq m : ℝ) / (kSeq m : ℝ) + c / (2 : ℝ) ^ (m + 2) := by
        simp only [w]; field_simp [(hk_pos m).ne']
      have h2eq : c / (2 : ℝ) ^ (m + 2) + c / (2 : ℝ) ^ (m + 2) = c / (2 : ℝ) ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ]; ring
      linarith [(hk_spec m).2.2.1]
    have hkl_eq : ∀ m, klFun (w m / p (kSeq m)) * p (kSeq m) =
        w m * Real.log (w m / p (kSeq m)) + p (kSeq m) - w m := fun m ↦ by
      rw [klFun_apply]; field_simp [(hp_pos m).ne']
    have hkl_nn : ∀ m, 0 ≤ klFun (w m / p (kSeq m)) * p (kSeq m) := fun m ↦
      mul_nonneg (klFun_nonneg (div_nonneg (hw_pos m).le (hp_pos m).le)) (hp_nonneg _)
    have hkl_sum := Summable.of_nonneg_of_le hkl_nn
      (fun m ↦ by rw [hkl_eq m]; linarith [hp_lt_w m, hlog_bound m]) (summable_half_pow_add c 1)
    have hlog_sum := Summable.of_nonneg_of_le
      (fun m ↦ mul_nonneg (hw_pos m).le (Real.log_nonneg ((one_le_div (hp_pos m)).mpr
        (hp_lt_w m).le))) hlog_bound (summable_half_pow_add c 1)
    rw [← ENNReal.ofReal_tsum_of_nonneg hkl_nn hkl_sum,
      ← ENNReal.ofReal_add (mul_nonneg (klFun_nonneg hr₀_pos.le) h1P_pos.le) (tsum_nonneg hkl_nn)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hSc_le : klFun r₀ * (1 - P) ≤ W - P := by
      have heq : klFun r₀ * (1 - P) = (1 - W) * Real.log r₀ + (W - P) := by
        rw [klFun_apply]; simp only [r₀]; field_simp [h1P_pos.ne']; ring
      have hlog_neg := Real.log_nonpos hr₀_pos.le hr₀_lt_one.le
      nlinarith
    have hsum_eq : ∑' m, klFun (w m / p (kSeq m)) * p (kSeq m) =
        (∑' m, w m * Real.log (w m / p (kSeq m))) + P - W := by
      simp_rw [hkl_eq]
      rw [Summable.tsum_sub (hlog_sum.add hp_sum) hw_sum, hlog_sum.tsum_add hp_sum]
    have hlog_tsum_le : ∑' m, w m * Real.log (w m / p (kSeq m)) ≤ c :=
      (hlog_sum.tsum_le_tsum hlog_bound (summable_half_pow_add c 1)).trans
        (by rw [tsum_half_pow_add c 1]; linarith)
    linarith
  have hf_fin := (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nonneg)).mp (hball μ ⟨hμ_prob,
    hkl_le⟩).2
  have htop : (⊤ : ℝ≥0∞) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := by
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)]
    calc ∑' (_ : ℕ), (1 : ℝ≥0∞)
        ≤ ∑' m : ℕ, ∫⁻ x in A (kSeq m), ENNReal.ofReal (f x) ∂μ := by
          refine tsum_le_tsum fun m ↦ ?_
          have hofReal_f : Measurable (fun x ↦ ENNReal.ofReal (f x)) :=
            ENNReal.measurable_ofReal.comp hf_meas
          dsimp only [μ]
          rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hρ_meas hofReal_f (hAk_meas m)]
          calc (1 : ℝ≥0∞) = ENNReal.ofReal (w m / p (kSeq m) * (↑(kSeq m) : ℝ) * p (kSeq m)) := by
                have h1 : w m / p (kSeq m) * (↑(kSeq m) : ℝ) * p (kSeq m) = 1 := by
                  simp only [w]; field_simp [(hk_pos m).ne', (hp_pos m).ne']
                rw [h1, ENNReal.ofReal_one]
            _ = ∫⁻ _ in A (kSeq m),
                  ENNReal.ofReal (w m / p (kSeq m)) * ENNReal.ofReal (↑(kSeq m) : ℝ) ∂μ₀ := by
                rw [setLIntegral_const, ENNReal.ofReal_mul (by positivity),
                  ENNReal.ofReal_mul (div_nonneg (hw_pos m).le (hp_pos m).le), hp_ofReal (kSeq m)]
            _ ≤ ∫⁻ x in A (kSeq m), ρ x * ENNReal.ofReal (f x) ∂μ₀ :=
                setLIntegral_mono_ae' (hAk_meas m) (ae_of_all _ fun x hx ↦ by
                  rw [hρ_Ak m x hx]; exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hx.1) _)
      _ = ∫⁻ x in S, ENNReal.ofReal (f x) ∂μ := (lintegral_iUnion hAk_meas hAk_disj _).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ := setLIntegral_le_lintegral S _
  exact not_lt_of_ge htop hf_fin

/-! ### 3. Gibbs Relative-Entropy Identities and Variational Optimality -/

/-- Relative entropy of a probability measure `μ` with respect to an exponentially tilted measure
`μ₀.tilted (f / lam)` is finite whenever `klDiv μ μ₀ ≠ ⊤` and `f` is `μ`-integrable. -/
theorem klDiv_tilted_right_ne_top {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀) :
    klDiv μ (μ₀.tilted (fun x ↦ f x / lam)) ≠ ⊤ := by
  have ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp h_kl
  exact klDiv_ne_top (h_ac.trans (absolutelyContinuous_tilted h_exp))
    (integrable_llr_tilted_right h_ac (hfμ.div_const lam) h_int h_exp)

/-- Gibbs KL identity for an arbitrary probability measure `μ` against `μ₀.tilted (f / lam)`. -/
theorem toReal_klDiv_tilted_eq {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀) :
    (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal =
      (klDiv μ μ₀).toReal - lam⁻¹ * (∫ x, f x ∂μ) +
        Real.log (∫ x, Real.exp (f x / lam) ∂μ₀) := by
  have ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp h_kl
  have _ : IsProbabilityMeasure (μ₀.tilted (fun x ↦ f x / lam)) := isProbabilityMeasure_tilted h_exp
  rw [toReal_klDiv_of_measure_eq (h_ac.trans (absolutelyContinuous_tilted h_exp)) (by simp),
    toReal_klDiv_of_measure_eq h_ac (by simp),
    integral_llr_tilted_right h_ac (hfμ.div_const lam) h_exp h_int, integral_div, div_eq_inv_mul]

/-- Relative entropy of `μ₀.tilted (f / lam)` with respect to `μ₀` is finite whenever `f` is
integrable under the tilted measure. -/
theorem klDiv_tilted_self_ne_top {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f : α → ℝ} {lam : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀ ≠ ⊤ := by
  have h_ac : μ₀.tilted (fun x ↦ f x / lam) ≪ μ₀ := tilted_absolutelyContinuous μ₀ _
  have _ : IsProbabilityMeasure (μ₀.tilted (fun x ↦ f x / lam)) := isProbabilityMeasure_tilted h_exp
  refine klDiv_ne_top h_ac ?_
  rw [llr_def, integrable_congr (h_ac.ae_le (log_rnDeriv_tilted_left_self h_exp))]
  exact (hf_tilt.div_const lam).sub (integrable_const _)

/-- Exact KL divergence of the exponentially tilted measure `μ₀.tilted (f / lam)` from `μ₀`. -/
theorem toReal_klDiv_tilted_self_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀] {f : α → ℝ} {lam : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal =
      lam⁻¹ * (∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam))) -
        Real.log (∫ x, Real.exp (f x / lam) ∂μ₀) := by
  have h_ac : μ₀.tilted (fun x ↦ f x / lam) ≪ μ₀ := tilted_absolutelyContinuous μ₀ _
  have _ : IsProbabilityMeasure (μ₀.tilted (fun x ↦ f x / lam)) := isProbabilityMeasure_tilted h_exp
  rw [toReal_klDiv_of_measure_eq h_ac (by simp), llr_def,
    integral_congr_ae (h_ac.ae_le (log_rnDeriv_tilted_left_self h_exp)),
    integral_sub (hf_tilt.div_const lam) (integrable_const _), integral_div, div_eq_inv_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Variational Pythagorean identity linking `klDiv μ μ₀`, `klDiv μ_λ μ₀`, `klDiv μ μ_λ`,
and the expectation gap `∫ f dμ_λ - ∫ f dμ`. -/
theorem klDiv_tilted_add_eq {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam : ℝ} (h_kl : klDiv μ μ₀ ≠ ⊤) (hfμ : Integrable f μ)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    lam⁻¹ * (∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) - ∫ x, f x ∂μ) =
      (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal +
        ((klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal - (klDiv μ μ₀).toReal) := by
  rw [toReal_klDiv_tilted_eq h_kl hfμ h_exp, toReal_klDiv_tilted_self_eq h_exp hf_tilt]; ring

private lemma toReal_klDiv_le_of_mem_klBall {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} {c : ℝ} (hc : 0 ≤ c) (hμ : μ ∈ klBall μ₀ c) :
    klDiv μ μ₀ ≠ ⊤ ∧ (klDiv μ μ₀).toReal ≤ c :=
  ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hμ.2,
    (ENNReal.toReal_ofReal hc).symm ▸ ENNReal.toReal_mono ENNReal.ofReal_ne_top hμ.2⟩

/-- Gibbs variational optimality: if `μ_λ = μ₀.tilted (f / lam)` (`lam > 0`) lies on the boundary
`(klDiv μ_λ μ₀).toReal = c`, then `μ_λ ∈ klBall μ₀ c` and `μ_λ` maximizes `∫ f dμ` over all
`μ ∈ klBall μ₀ c` with `Integrable f μ`. -/
theorem tilted_maximizes_of_klDiv_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam c : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam)))
    (h_kl_eq : (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal = c) :
    μ₀.tilted (fun x ↦ f x / lam) ∈ klBall μ₀ c ∧
      ∀ μ ∈ klBall μ₀ c, Integrable f μ →
        ∫ x, f x ∂μ ≤ ∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) := by
  refine ⟨⟨isProbabilityMeasure_tilted h_exp,
    by rw [← h_kl_eq, ENNReal.ofReal_toReal (klDiv_tilted_self_ne_top h_exp hf_tilt)]⟩,
    fun μ hμ hfμ ↦ ?_⟩
  rcases hμ with ⟨hμ_prob, hμ_le⟩
  obtain ⟨hμ_ne, hμ_toReal⟩ := toReal_klDiv_le_of_mem_klBall
    (h_kl_eq ▸ ENNReal.toReal_nonneg) ⟨hμ_prob, hμ_le⟩
  have hid := klDiv_tilted_add_eq hμ_ne hfμ h_exp hf_tilt
  have hnn : 0 ≤ (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal := ENNReal.toReal_nonneg
  have hsub : 0 ≤ ∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) - ∫ x, f x ∂μ :=
    nonneg_of_mul_nonneg_right (by linarith) (inv_pos.mpr hlam)
  linarith

/-- Uniqueness of the Gibbs variational maximizer: if `(klDiv μ_λ μ₀).toReal = c`, then any
`μ ∈ klBall μ₀ c` with `Integrable f μ` achieves `∫ f dμ = ∫ f dμ_λ` if and only if `μ = μ_λ`. -/
theorem eq_tilted_of_maximizes {α : Type*} [MeasurableSpace α]
    {μ μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} {lam c : ℝ}
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam)))
    (h_kl_eq : (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal = c)
    (hμ : μ ∈ klBall μ₀ c) (hfμ : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ x, f x ∂(μ₀.tilted (fun x ↦ f x / lam)) ↔
      μ = μ₀.tilted (fun x ↦ f x / lam) := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases hμ with ⟨hμ_prob, hμ_le⟩
  have _ := isProbabilityMeasure_tilted h_exp
  obtain ⟨hμ_ne, hμ_toReal⟩ := toReal_klDiv_le_of_mem_klBall
    (h_kl_eq ▸ ENNReal.toReal_nonneg) ⟨hμ_prob, hμ_le⟩
  have hid := klDiv_tilted_add_eq hμ_ne hfμ h_exp hf_tilt
  have hzero : (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal = 0 := by
    have hnn : 0 ≤ (klDiv μ (μ₀.tilted (fun x ↦ f x / lam))).toReal := ENNReal.toReal_nonneg
    rw [heq, sub_self, mul_zero] at hid; linarith
  exact klDiv_eq_zero_iff.mp (((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right
    (klDiv_tilted_right_ne_top hμ_ne hfμ h_exp))

/-! ### 4. Inverse-Temperature Calibration `tiltedKl` -/

private lemma exp_div_mul_le_exp_div {y lam₀ a t : ℝ} (hy : 0 ≤ y)
    (hlam₀ : 0 < lam₀) (ha : lam₀ < a) (ht : a ≤ t) :
    Real.exp (y / t) * y ≤ (lam₀⁻¹ - a⁻¹)⁻¹ * Real.exp (y / lam₀) := by
  have ha_pos : 0 < a := lt_trans hlam₀ ha
  set δ : ℝ := lam₀⁻¹ - a⁻¹
  have hδ : 0 < δ := sub_pos.mpr (inv_strictAnti₀ hlam₀ ha)
  have h1 : δ * y ≤ Real.exp (δ * y) := by linarith [Real.add_one_le_exp (δ * y)]
  have h2 : y ≤ δ⁻¹ * Real.exp (δ * y) := by
    simpa [inv_mul_cancel_left₀ hδ.ne'] using mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hδ).le
  calc Real.exp (y / t) * y
      ≤ Real.exp (y / a) * y := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hy ha_pos ht)) hy
    _ ≤ Real.exp (y / a) * (δ⁻¹ * Real.exp (δ * y)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = δ⁻¹ * Real.exp (y / a + δ * y) := by rw [Real.exp_add]; ring
    _ = δ⁻¹ * Real.exp (y / lam₀) := by congr 2; simp only [δ, div_eq_inv_mul]; ring

/-- Monotonicity of exponential integrability in the temperature parameter: if `f ≥ 0` is
measurable and `exp (f / lam₀)` is `μ₀`-integrable for `lam₀ > 0`, then `exp (f / lam)` is
`μ₀`-integrable for every `lam ≥ lam₀`. -/
theorem integrable_exp_div_of_gt {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hgt : lam₀ ≤ lam)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ := by
  refine h_exp₀.mono' (Real.measurable_exp.comp (hf_meas.div_const lam)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (hf_nonneg x) hlam₀ hgt)

private lemma integrable_exp_div_mul_of_gt {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hgt : lam₀ < lam)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Integrable (fun x ↦ Real.exp (f x / lam) * f x) μ₀ := by
  refine (h_exp₀.const_mul (lam₀⁻¹ - lam⁻¹)⁻¹).mono'
    ((Real.measurable_exp.comp (hf_meas.div_const lam)).mul hf_meas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nonneg x))]
  exact exp_div_mul_le_exp_div (hf_nonneg x) hlam₀ hgt le_rfl

/-- Integrability of a nonnegative function `f` under its exponentially tilted measure
`μ₀.tilted (f / lam)` whenever `exp (f / lam₀)` is `μ₀`-integrable for some `0 < lam₀ < lam`. -/
theorem integrable_self_tilted_of_gt {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ lam : ℝ} (hlam₀ : 0 < lam₀) (hgt : lam₀ < lam)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Integrable f (μ₀.tilted (fun x ↦ f x / lam)) := by
  rw [integrable_tilted_iff (integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ hgt.le h_exp₀)]
  simpa [smul_eq_mul] using integrable_exp_div_mul_of_gt hf_meas hf_nonneg hlam₀ hgt h_exp₀

/-- Real-valued relative entropy `D(μ₀.tilted (f / lam) ‖ μ₀)` as a function of the temperature
parameter `lam`. -/
noncomputable def tiltedKl {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (f : α → ℝ)
    (lam : ℝ) : ℝ :=
  (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal

/-- Defining equation for `tiltedKl`. -/
theorem tiltedKl_def {α : Type*} [MeasurableSpace α] (μ₀ : Measure α) (f : α → ℝ) (lam : ℝ) :
    tiltedKl μ₀ f lam = (klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀).toReal := by rfl

private lemma tiltedKl_eq_formula {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ t : ℝ} (hlam₀ : 0 < lam₀) (ht : lam₀ < t)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    tiltedKl μ₀ f t =
      t⁻¹ * ((∫ x, Real.exp (f x / t) * f x ∂μ₀) / (∫ x, Real.exp (f x / t) ∂μ₀)) -
        Real.log (∫ x, Real.exp (f x / t) ∂μ₀) := by
  rw [tiltedKl_def, toReal_klDiv_tilted_self_eq
    (integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ ht.le h_exp₀)
    (integrable_self_tilted_of_gt hf_meas hf_nonneg hlam₀ ht h_exp₀), integral_tilted]
  congr 2; simp_rw [smul_eq_mul, div_mul_eq_mul_div]; exact integral_div _ _

private lemma tilted_ne_self_of_not_ae_const {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a) {lam : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀) :
    μ₀.tilted (fun x ↦ f x / lam) ≠ μ₀ := by
  intro heq; apply hnc
  refine ⟨lam * Real.log (∫ z, Real.exp (f z / lam) ∂μ₀), ?_⟩
  have h1 := log_rnDeriv_tilted_left_self h_exp; rw [heq] at h1
  filter_upwards [h1, llr_self μ₀] with x hx1 hx2
  have hdiv : f x / lam = Real.log (∫ z, Real.exp (f z / lam) ∂μ₀) :=
    sub_eq_zero.mp (hx1.symm.trans hx2)
  rw [div_eq_iff hlam.ne'] at hdiv; linarith

private lemma tilted_ne_tilted_of_not_ae_const {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a)
    {lam₁ lam₂ : ℝ} (hne : lam₁ ≠ lam₂)
    (h_exp₁ : Integrable (fun x ↦ Real.exp (f x / lam₁)) μ₀)
    (h_exp₂ : Integrable (fun x ↦ Real.exp (f x / lam₂)) μ₀) :
    μ₀.tilted (fun x ↦ f x / lam₁) ≠ μ₀.tilted (fun x ↦ f x / lam₂) := by
  intro heq; apply hnc
  set M₁ := Real.log (∫ z, Real.exp (f z / lam₁) ∂μ₀)
  set M₂ := Real.log (∫ z, Real.exp (f z / lam₂) ∂μ₀)
  have hd : lam₁⁻¹ - lam₂⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_injective.ne hne)
  refine ⟨(M₁ - M₂) / (lam₁⁻¹ - lam₂⁻¹), ?_⟩
  have h1 := log_rnDeriv_tilted_left_self h_exp₁; rw [heq] at h1
  filter_upwards [h1, log_rnDeriv_tilted_left_self h_exp₂] with x hx1 hx2
  have heq' : f x / lam₁ - M₁ = f x / lam₂ - M₂ := hx1.symm.trans hx2
  simp only [div_eq_inv_mul] at heq'; exact eq_div_of_mul_eq hd (by linarith)

/-- When `f` is not `μ₀`-a.e. constant, `tiltedKl μ₀ f lam` is strictly positive whenever
well-defined. -/
theorem tiltedKl_pos {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a) {lam : ℝ} (hlam : 0 < lam)
    (h_exp : Integrable (fun x ↦ Real.exp (f x / lam)) μ₀)
    (hf_tilt : Integrable f (μ₀.tilted (fun x ↦ f x / lam))) :
    0 < tiltedKl μ₀ f lam := by
  rw [tiltedKl_def]
  have _ := isProbabilityMeasure_tilted h_exp
  exact ENNReal.toReal_pos (mt klDiv_eq_zero_iff.mp (tilted_ne_self_of_not_ae_const hnc hlam h_exp))
    (klDiv_tilted_self_ne_top h_exp hf_tilt)

/-- Derivative-free strict antitonicity of `tiltedKl`: for `0 < lam₁ < lam₂` with `f` not
`μ₀`-a.e. constant, `tiltedKl μ₀ f lam₂ < tiltedKl μ₀ f lam₁`. -/
theorem tiltedKl_lt_of_lt {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlt : lam₁ < lam₂)
    (h_exp₁ : Integrable (fun x ↦ Real.exp (f x / lam₁)) μ₀)
    (hf_tilt₁ : Integrable f (μ₀.tilted (fun x ↦ f x / lam₁)))
    (h_exp₂ : Integrable (fun x ↦ Real.exp (f x / lam₂)) μ₀)
    (hf_tilt₂ : Integrable f (μ₀.tilted (fun x ↦ f x / lam₂))) :
    tiltedKl μ₀ f lam₂ < tiltedKl μ₀ f lam₁ := by
  have hlam₂ : 0 < lam₂ := lt_trans hlam₁ hlt
  set μ₁ := μ₀.tilted (fun x ↦ f x / lam₁)
  set μ₂ := μ₀.tilted (fun x ↦ f x / lam₂)
  have _ := isProbabilityMeasure_tilted h_exp₁
  have _ := isProbabilityMeasure_tilted h_exp₂
  have hne := tilted_ne_tilted_of_not_ae_const hnc hlt.ne h_exp₁ h_exp₂
  have hkl₁_ne := klDiv_tilted_self_ne_top h_exp₁ hf_tilt₁
  have hkl₂_ne := klDiv_tilted_self_ne_top h_exp₂ hf_tilt₂
  have h12_pos : 0 < (klDiv μ₁ μ₂).toReal := ENNReal.toReal_pos
    (mt klDiv_eq_zero_iff.mp hne) (klDiv_tilted_right_ne_top hkl₁_ne hf_tilt₁ h_exp₂)
  have h21_pos : 0 < (klDiv μ₂ μ₁).toReal := ENNReal.toReal_pos
    (mt klDiv_eq_zero_iff.mp hne.symm) (klDiv_tilted_right_ne_top hkl₂_ne hf_tilt₂ h_exp₁)
  have hid₁ := klDiv_tilted_add_eq hkl₁_ne hf_tilt₁ h_exp₂ hf_tilt₂
  have hid₂ := klDiv_tilted_add_eq hkl₂_ne hf_tilt₂ h_exp₁ hf_tilt₁
  have hinv_pos : 0 < lam₁⁻¹ - lam₂⁻¹ := sub_pos.mpr (inv_strictAnti₀ hlam₁ hlt)
  have hE_pos : 0 < ∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂ := pos_of_mul_pos_right (by linarith) hinv_pos.le
  have hlam₂_inv : 0 < lam₂⁻¹ := inv_pos.mpr hlam₂
  rw [tiltedKl_def, tiltedKl_def]
  have hstep : (klDiv μ₁ μ₀).toReal - (klDiv μ₂ μ₀).toReal =
      (klDiv μ₁ μ₂).toReal + lam₂⁻¹ * (∫ x, f x ∂μ₁ - ∫ x, f x ∂μ₂) := by linarith
  nlinarith

private lemma tendsto_tilted_moments {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} {f g : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ a : ℝ} (hlam₀ : 0 < lam₀) (ha : lam₀ < a)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀)
    {l : Filter ℝ} [l.IsCountablyGenerated] (h_ev : ∀ᶠ t in l, a ≤ t)
    (h_lim : ∀ x, Tendsto (fun t ↦ f x / t) l (𝓝 (g x))) :
    Tendsto (fun t ↦ ∫ x, Real.exp (f x / t) ∂μ₀) l (𝓝 (∫ x, Real.exp (g x) ∂μ₀)) ∧
      Tendsto (fun t ↦ ∫ x, Real.exp (f x / t) * f x ∂μ₀) l
        (𝓝 (∫ x, Real.exp (g x) * f x ∂μ₀)) := by
  refine ⟨tendsto_integral_filter_of_dominated_convergence (fun x ↦ Real.exp (f x / lam₀))
    (Filter.Eventually.of_forall fun t ↦
      (Real.measurable_exp.comp (hf_meas.div_const t)).aestronglyMeasurable)
    ?_ h_exp₀ (Filter.Eventually.of_forall fun x ↦ (h_lim x).rexp),
    tendsto_integral_filter_of_dominated_convergence
    (fun x ↦ (lam₀⁻¹ - a⁻¹)⁻¹ * Real.exp (f x / lam₀))
    (Filter.Eventually.of_forall fun t ↦
      ((Real.measurable_exp.comp (hf_meas.div_const t)).mul hf_meas).aestronglyMeasurable)
    ?_ (h_exp₀.const_mul (lam₀⁻¹ - a⁻¹)⁻¹)
    (Filter.Eventually.of_forall fun x ↦ (h_lim x).rexp.mul tendsto_const_nhds)⟩
  · filter_upwards [h_ev] with t ht; refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (hf_nonneg x) hlam₀ (le_trans ha.le ht))
  · filter_upwards [h_ev] with t ht; refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nonneg x))]
    exact exp_div_mul_le_exp_div (hf_nonneg x) hlam₀ ha ht

/-- Continuity of `tiltedKl μ₀ f` on `Set.Ioi lam₀` whenever `exp (f / lam₀)` is `μ₀`-integrable.
-/
theorem continuousOn_tiltedKl {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    ContinuousOn (tiltedKl μ₀ f) (Set.Ioi lam₀) := by
  intro lam hlam
  have hlam_gt : lam₀ < lam := hlam
  have hlam_pos : 0 < lam := lt_trans hlam₀ hlam_gt
  set a : ℝ := (lam₀ + lam) / 2
  have ha_gt : lam₀ < a := by simp only [a]; linarith
  have ha_lt : a < lam := by simp only [a]; linarith
  obtain ⟨hM_tend, hN_tend⟩ := tendsto_tilted_moments hf_meas hf_nonneg hlam₀ ha_gt h_exp₀
    (Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds ha_lt)) fun _ ht ↦ le_of_lt ht)
    (fun _ ↦ (continuousAt_const.div continuousAt_id hlam_pos.ne').tendsto.mono_left
      nhdsWithin_le_nhds)
  have hM_pos : 0 < ∫ x, Real.exp (f x / lam) ∂μ₀ :=
    integral_exp_pos (integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ hlam_gt.le h_exp₀)
  have hinv : Tendsto (fun t : ℝ ↦ t⁻¹) (𝓝[Set.Ioi lam₀] lam) (𝓝 lam⁻¹) :=
    (continuousAt_inv₀ hlam_pos.ne').tendsto.mono_left nhdsWithin_le_nhds
  rw [ContinuousWithinAt, tiltedKl_eq_formula hf_meas hf_nonneg hlam₀ hlam_gt h_exp₀]
  refine ((hinv.mul (hN_tend.div hM_tend hM_pos.ne')).sub (hM_tend.log hM_pos.ne')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (tiltedKl_eq_formula hf_meas hf_nonneg hlam₀ ht h_exp₀).symm

/-- `tiltedKl μ₀ f lam → 0` as `lam → ∞` whenever `exp (f / lam₀)` is `μ₀`-integrable. -/
theorem tendsto_tiltedKl_atTop {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀) :
    Tendsto (tiltedKl μ₀ f) atTop (𝓝 0) := by
  have h_ev : ∀ᶠ t : ℝ in atTop, 2 * lam₀ ≤ t := eventually_ge_atTop (2 * lam₀)
  obtain ⟨hM_tend, hN_tend⟩ := tendsto_tilted_moments hf_meas hf_nonneg hlam₀ (by linarith) h_exp₀
    h_ev (fun _ ↦ tendsto_const_nhds.div_atTop tendsto_id)
  simp only [Real.exp_zero, integral_const, probReal_univ, smul_eq_mul, one_mul] at hM_tend hN_tend
  rw [show (0 : ℝ) = 0 * ((∫ x, f x ∂μ₀) / 1) - Real.log 1 by simp]
  refine ((tendsto_inv_atTop_zero.mul (hN_tend.div hM_tend one_ne_zero)).sub
    (hM_tend.log one_ne_zero)).congr' ?_
  filter_upwards [h_ev] with t ht
  exact (tiltedKl_eq_formula hf_meas hf_nonneg hlam₀ (by linarith) h_exp₀).symm

/-- Existence and global uniqueness of the Lagrange multiplier `lam > 0` solving
`klDiv (μ₀.tilted (f / lam)) μ₀ = ENNReal.ofReal c` for every `c ∈ (0, tiltedKl μ₀ f (2 * lam₀))`.
-/
theorem existsUnique_tiltedKl_eq {α : Type*} [MeasurableSpace α]
    {μ₀ : Measure α} [IsProbabilityMeasure μ₀]
    {f : α → ℝ} (hf_meas : Measurable f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a)
    {lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    (h_exp₀ : Integrable (fun x ↦ Real.exp (f x / lam₀)) μ₀)
    {c : ℝ} (hc : c ∈ Set.Ioo 0 (tiltedKl μ₀ f (2 * lam₀))) :
    ∃! lam : ℝ, 0 < lam ∧
      Integrable (fun x ↦ Real.exp (f x / lam)) μ₀ ∧
      Integrable f (μ₀.tilted (fun x ↦ f x / lam)) ∧
      klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀ = ENNReal.ofReal c := by
  have htend := tendsto_tiltedKl_atTop hf_meas hf_nonneg hlam₀ h_exp₀
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 c hc.1) with ⟨M, hM⟩
  set R : ℝ := max (2 * lam₀) M
  have hcont : ContinuousOn (tiltedKl μ₀ f) (Set.Icc (2 * lam₀) R) :=
    (continuousOn_tiltedKl hf_meas hf_nonneg hlam₀ h_exp₀).mono
      fun _ ht ↦ lt_of_lt_of_le (by linarith) ht.1
  rcases intermediate_value_Icc' (le_max_left (2 * lam₀) M) hcont
    ⟨(hM R (le_max_right _ _)).le, hc.2.le⟩ with ⟨lam, hlam_Icc, hlam_eq⟩
  have hlam_gt : lam₀ < lam := lt_of_lt_of_le (by linarith) hlam_Icc.1
  have hlam_pos : 0 < lam := lt_trans hlam₀ hlam_gt
  have h_exp := integrable_exp_div_of_gt hf_meas hf_nonneg hlam₀ hlam_gt.le h_exp₀
  have hf_tilt := integrable_self_tilted_of_gt hf_meas hf_nonneg hlam₀ hlam_gt h_exp₀
  have hkl_eq : klDiv (μ₀.tilted (fun x ↦ f x / lam)) μ₀ = ENNReal.ofReal c := by
    rw [← hlam_eq, tiltedKl_def, ENNReal.ofReal_toReal (klDiv_tilted_self_ne_top h_exp hf_tilt)]
  refine ⟨lam, ⟨hlam_pos, h_exp, hf_tilt, hkl_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, h_exp', hf_tilt', hkl'_eq⟩
  have heq_kl : tiltedKl μ₀ f lam' = tiltedKl μ₀ f lam := by
    rw [tiltedKl_def, tiltedKl_def, hkl'_eq, hkl_eq]
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · exact absurd heq_kl
      (ne_of_gt (tiltedKl_lt_of_lt hnc hlam'_pos hlt h_exp' hf_tilt' h_exp hf_tilt))
  · rfl
  · exact absurd heq_kl
      (ne_of_lt (tiltedKl_lt_of_lt hnc hlam_pos hgt h_exp hf_tilt h_exp' hf_tilt'))

/-! ### 5. Non-Degenerate Concrete Witnesses -/

/-- Non-degenerate concrete witness on `Bool`: the uniform distribution `μ₀` and indicator
observable `f b = if b then 1 else 0` admit a unique positive-temperature exponential tilt
maximizing `∫ b, f b ∂μ` over a positive-radius KL ball `klBall μ₀ c`. -/
theorem exists_klBall_tilted_maximizer_witness :
    ∃ (μ₀ : Measure Bool) (f : Bool → ℝ) (c : ℝ),
      IsProbabilityMeasure μ₀ ∧ 0 < c ∧ Measurable f ∧ (∀ b, 0 ≤ f b) ∧
        (¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a) ∧
        ∃! lam : ℝ, 0 < lam ∧
          Integrable (fun b ↦ Real.exp (f b / lam)) μ₀ ∧
          Integrable f (μ₀.tilted (fun b ↦ f b / lam)) ∧
          klDiv (μ₀.tilted (fun b ↦ f b / lam)) μ₀ = ENNReal.ofReal c ∧
          μ₀.tilted (fun b ↦ f b / lam) ∈ klBall μ₀ c ∧
          ∀ μ ∈ klBall μ₀ c, Integrable f μ →
            ∫ b, f b ∂μ ≤ ∫ b, f b ∂(μ₀.tilted (fun b ↦ f b / lam)) := by
  let μ₀ : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    simp only [μ₀, smul_apply, smul_eq_mul, Measure.count_univ]
    simp [ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  let f : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_nn : ∀ b, 0 ≤ f b := fun b ↦ by cases b <;> norm_num [f]
  have hnc : ¬ ∃ a : ℝ, f =ᵐ[μ₀] fun _ ↦ a := by
    rintro ⟨a, ha⟩
    have hpt : ∀ b : Bool, f b = a := fun b ↦ by
      by_contra hne
      have hle : μ₀ {b} ≤ μ₀ {x | f x ≠ a} := measure_mono (Set.singleton_subset_iff.mpr hne)
      rw [ae_iff.mp ha, nonpos_iff_eq_zero] at hle; simp [μ₀] at hle
    have h1 := hpt true; have h0 := hpt false; simp [f] at h1 h0; linarith
  have h_exp₁ : Integrable (fun b ↦ Real.exp (f b / 1)) μ₀ := Integrable.of_finite
  have h_exp₂ : Integrable (fun b ↦ Real.exp (f b / 2)) μ₀ := Integrable.of_finite
  have hf_tilt₂ : Integrable f (μ₀.tilted (fun b ↦ f b / 2)) := by
    have _ := isProbabilityMeasure_tilted h_exp₂; exact Integrable.of_finite
  have hkl2_pos := tiltedKl_pos hnc zero_lt_two h_exp₂ hf_tilt₂
  set c : ℝ := tiltedKl μ₀ f 2 / 2
  have hc_Ioo : c ∈ Set.Ioo 0 (tiltedKl μ₀ f (2 * 1)) := by
    rw [mul_one]; exact ⟨half_pos hkl2_pos, half_lt_self hkl2_pos⟩
  rcases existsUnique_tiltedKl_eq hf_meas hf_nn hnc zero_lt_one h_exp₁ hc_Ioo with
    ⟨lam, ⟨hlam_pos, h_exp, hf_tilt, hkl_eq⟩, huniq⟩
  rcases tilted_maximizes_of_klDiv_eq hlam_pos h_exp hf_tilt
    (by rw [hkl_eq, ENNReal.toReal_ofReal hc_Ioo.1.le]) with ⟨hmem, hmax⟩
  refine ⟨μ₀, f, c, hμ₀, hc_Ioo.1, hf_meas, hf_nn, hnc,
    ⟨lam, ⟨hlam_pos, h_exp, hf_tilt, hkl_eq, hmem, hmax⟩,
      fun lam' ⟨h1, h2, h3, h4, _, _⟩ ↦ huniq lam' ⟨h1, h2, h3, h4⟩⟩⟩

private lemma two_pow_succ_not_le_const_mul_cube (C : ℝ) (N : ℕ) :
    ∃ n ≥ N, C * ((n : ℝ) + 1) ^ 3 < (2 : ℝ) ^ (n + 1) := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt 3 one_lt_two
  have hpos : (0 : ℝ) < (max C 1 * 16)⁻¹ := inv_pos.mpr (by positivity)
  rcases Filter.eventually_atTop.mp ((tendsto_order.mp htend).2 _ hpos) with ⟨N₀, hN₀⟩
  refine ⟨max N N₀ + 1, le_trans (le_max_left N N₀) (Nat.le_succ _), ?_⟩
  set n : ℕ := max N N₀ + 1
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlt1 : (n : ℝ) ^ 3 < (max C 1 * 16)⁻¹ * (2 : ℝ) ^ n :=
    (div_lt_iff₀ (by positivity)).mp (hN₀ n (le_trans (le_max_right N N₀) (Nat.le_succ _)))
  have hbound : (max C 1 * 16) * (n : ℝ) ^ 3 < (2 : ℝ) ^ n := by
    have := mul_lt_mul_of_pos_left hlt1 (by positivity : (0 : ℝ) < max C 1 * 16)
    rwa [mul_inv_cancel_left₀ (by positivity)] at this
  have hcube : ((n : ℝ) + 1) ^ 3 ≤ 8 * (n : ℝ) ^ 3 := by
    have h2n : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    calc ((n : ℝ) + 1) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) h2n 3
      _ = 8 * (n : ℝ) ^ 3 := by ring
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc C * ((n : ℝ) + 1) ^ 3 ≤ max C 1 * (8 * (n : ℝ) ^ 3) :=
        mul_le_mul (le_max_left C 1) hcube (by positivity) (by positivity)
    _ < 2 * (2 : ℝ) ^ n := by linarith
    _ = (2 : ℝ) ^ (n + 1) := by ring

/-- Concrete sharpness witness on `ℕ`: there exist a probability measure `μ₀` and a measurable
nonnegative `μ₀`-integrable function `f` whose exponential moments `∫ n, exp (f n / lam) ∂μ₀`
diverge for every `lam > 0`, and which consequently fails integrability on every positive-radius
KL ball `klBall μ₀ c`. -/
theorem exists_not_integrable_exp_klBall_witness :
    ∃ (μ₀ : Measure ℕ) (f : ℕ → ℝ),
      IsProbabilityMeasure μ₀ ∧ Measurable f ∧ (∀ n, 0 ≤ f n) ∧ Integrable f μ₀ ∧
        (∀ lam > 0, ¬ Integrable (fun n ↦ Real.exp (f n / lam)) μ₀) ∧
        (∀ c > 0, ¬ ∀ μ ∈ klBall μ₀ c, Integrable f μ) := by
  let w : ℕ → ℝ := fun n ↦ 1 / (2 : ℝ) ^ (n + 1)
  have hw_nn : ∀ n, 0 ≤ w n := fun _ ↦ by positivity
  let μ₀ : Measure ℕ := Measure.count.withDensity fun n ↦ ENNReal.ofReal (w n)
  have hμ₀ : IsProbabilityMeasure μ₀ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg hw_nn (summable_half_pow_add 1 1), tsum_half_pow_add 1 1]
    norm_num⟩
  let f : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  have hf_meas : Measurable f := Measurable.of_discrete
  have hf_nn : ∀ n, 0 ≤ f n := fun _ ↦ by positivity
  have hf_int : Integrable f μ₀ := by
    rw [integrable_withDensity_iff Measurable.of_discrete
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff]
    have hprod : (fun n : ℕ ↦ ‖f n * (ENNReal.ofReal (w n)).toReal‖) =
        fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2 := by
      ext n
      rw [Real.norm_of_nonneg (mul_nonneg (hf_nn n) ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (hw_nn n)]
      simp only [w, f]; field_simp [(by positivity : (2 : ℝ) ^ (n + 1) ≠ 0),
        (by positivity : ((n : ℝ) + 1) ^ 2 ≠ 0)]
    rw [hprod]
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  have hno_exp : ∀ lam > 0, ¬ Integrable (fun n ↦ Real.exp (f n / lam)) μ₀ := by
    intro lam hlam hint
    rw [integrable_withDensity_iff Measurable.of_discrete
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), integrable_count_iff] at hint
    have hsum : Summable fun n : ℕ ↦ w n * Real.exp (f n / lam) := by
      convert hint using 1; ext n
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le ENNReal.toReal_nonneg),
        ENNReal.toReal_ofReal (hw_nn n), mul_comm]
    rcases Filter.eventually_atTop.mp
        ((tendsto_order.mp hsum.tendsto_atTop_zero).2 1 zero_lt_one) with ⟨N, hN⟩
    rcases two_pow_succ_not_le_const_mul_cube (lam * Real.log 2) N with ⟨n, hnN, hcontra⟩
    have hexp_le : Real.exp (f n / lam) ≤ (2 : ℝ) ^ (n + 1) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
      have hmul : ((2 : ℝ) ^ (n + 1) * w n) * Real.exp (f n / lam) ≤ (2 : ℝ) ^ (n + 1) * 1 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hN n hnN).le hpos.le
      have hw_cancel : (2 : ℝ) ^ (n + 1) * w n = 1 := by simp only [w]; field_simp [hpos.ne']
      rwa [hw_cancel, one_mul, mul_one] at hmul
    have hlog_le : f n / lam ≤ ((n : ℝ) + 1) * Real.log 2 := by
      calc f n / lam = Real.log (Real.exp (f n / lam)) := (Real.log_exp _).symm
        _ ≤ Real.log ((2 : ℝ) ^ (n + 1)) := Real.log_le_log (Real.exp_pos _) hexp_le
        _ = ((n : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
    have hpoly : (2 : ℝ) ^ (n + 1) ≤ (lam * Real.log 2) * ((n : ℝ) + 1) ^ 3 := by
      have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < ((n : ℝ) + 1) ^ 2)).mp
        ((div_le_iff₀ hlam).mp hlog_le)
      calc (2 : ℝ) ^ (n + 1) ≤ ((n : ℝ) + 1) * Real.log 2 * lam * ((n : ℝ) + 1) ^ 2 := h1
        _ = (lam * Real.log 2) * ((n : ℝ) + 1) ^ 3 := by ring
    linarith
  refine ⟨μ₀, f, hμ₀, hf_meas, hf_nn, hf_int, hno_exp, fun c hc hball ↦ ?_⟩
  rcases exists_integrable_exp_div_of_forall_klBall_integrable hf_meas hf_nn hc hball with
    ⟨lam, hlam, hexp⟩
  exact hno_exp lam hlam hexp

end InformationTheory
