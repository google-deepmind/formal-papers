module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.LiminfLimsup

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Stein's Lemma Converse Bounds for Deterministic and Randomized Hypothesis Testing

Non-asymptotic and asymptotic converse bounds for simple binary hypothesis testing on general
measurable spaces and discrete randomized channels:

1. **Non-asymptotic Stein converse** (`stein_converse_nonasymptotic`,
   `stein_converse_nonasymptotic_div`, `_ereal`, `_ennreal`): via `binaryKL_measureReal_le_klDiv`.
2. **Asymptotic Stein converse** (`stein_converse`, `stein_converse_exponent`): via the strong
   law for `llr P Q` and Radon–Nikodym transport on `Fin n → α`.
3. **Randomized Stein converse** (`Statistics.klDiv_channelJointPMF_same_kernel`,
   `Statistics.stein_randomized_converse*`): same-kernel KL invariance for `DiscreteChannel`.
4. **Non-vacuity and sharpness witnesses on `Bool`**
   (`Statistics.exists_stein_converse_sharp_bool_witness`,
   `Statistics.exists_stein_randomized_converse_bool_witness`).

## References

* Abdelaziz Bounhar, Mireille Sarkiss, Michèle Wigger, *Distributed Detection under Stringent
  Resource Constraints*, arXiv:2601.07989 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Statistics

/-! ### 1. Non-asymptotic Stein converse via binary KL contraction -/

section Nonasymptotic

variable {α : Type*} [MeasurableSpace α]

private lemma mul_log_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0; · simp [hx]
  · rw [Real.log_div hx hy]; ring

private lemma binaryKL_real_identity {p q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) =
      -Real.binEntropy p + p * (-Real.log q) + (1 - p) * (-Real.log (1 - q)) := by
  rw [mul_log_div_eq_sub hq0, mul_log_div_eq_sub (sub_ne_zero.mpr (Ne.symm hq1)),
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]; ring

private lemma measureReal_pos_of_klDiv_ne_top {μ ν : Measure α} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) (hfin : klDiv μ ν ≠ ∞)
    (hμ : 0 < μ.real A) : 0 < ν.real A := by
  refine lt_of_le_of_ne measureReal_nonneg fun h0 ↦ ?_
  have hbin := binaryKL_measureReal_le_klDiv μ ν hA
  have hp0 : (⟨μ.real A, by simp⟩ : unitInterval) ≠ 0 := fun h ↦ hμ.ne' (congrArg Subtype.val h)
  have hq0 : (⟨ν.real A, by simp⟩ : unitInterval) = 0 := Subtype.ext h0.symm
  rw [hq0, binaryKL_zero_right, ite_eq_right hp0] at hbin; exact hfin (top_le_iff.mp hbin)

/-- **Non-asymptotic Stein converse (`ℝ` form)**: for probability measures `μ, ν` with
`klDiv μ ν ≠ ∞` and measurable `A` with `0 < μ.real A`, `0 < ν.real A` and
`μ.real A * (-Real.log (ν.real A)) ≤ (klDiv μ ν).toReal + Real.log 2`. -/
theorem stein_converse_nonasymptotic (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) (hfin : klDiv μ ν ≠ ∞)
    (hμ : 0 < μ.real A) :
    0 < ν.real A ∧ μ.real A * (-Real.log (ν.real A)) ≤ (klDiv μ ν).toReal + Real.log 2 := by
  have hν_pos : 0 < ν.real A := measureReal_pos_of_klDiv_ne_top hA hfin hμ
  refine ⟨hν_pos, ?_⟩
  rcases (measureReal_le_one (μ := ν) (s := A)).eq_or_lt with hν1 | hν1
  · rw [hν1, Real.log_one, neg_zero, mul_zero]
    exact add_nonneg ENNReal.toReal_nonneg (Real.log_pos (by norm_num)).le
  · let p : unitInterval := ⟨μ.real A, by simp⟩
    let q : unitInterval := ⟨ν.real A, by simp⟩
    have hbin_le := ENNReal.toReal_mono hfin (binaryKL_measureReal_le_klDiv μ ν hA)
    rw [binaryKL_of_pos_of_lt_one p hν_pos hν1] at hbin_le
    have hexpr_le : (p : ℝ) * Real.log ((p : ℝ) / q) +
        (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) ≤ (klDiv μ ν).toReal :=
      (le_max_left _ 0).trans (ENNReal.toReal_ofReal'.symm.trans_le hbin_le)
    rw [binaryKL_real_identity hν_pos.ne' hν1.ne] at hexpr_le
    have hp1 : (p : ℝ) ≤ 1 := measureReal_le_one
    have hrem_nn : 0 ≤ (1 - (p : ℝ)) * (-Real.log (1 - (q : ℝ))) :=
      mul_nonneg (by linarith) (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith)))
    have hbin_ent : Real.binEntropy (p : ℝ) ≤ Real.log 2 := Real.binEntropy_le_log_two
    change (p : ℝ) * (-Real.log (q : ℝ)) ≤ (klDiv μ ν).toReal + Real.log 2; linarith

/-- **Non-asymptotic Stein converse (divided `ℝ` form)**: under `klDiv μ ν ≠ ∞` and
`0 < μ.real A`, `-Real.log (ν.real A) ≤ ((klDiv μ ν).toReal + Real.log 2) / μ.real A`. -/
theorem stein_converse_nonasymptotic_div (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) (hfin : klDiv μ ν ≠ ∞)
    (hμ : 0 < μ.real A) :
    -Real.log (ν.real A) ≤ ((klDiv μ ν).toReal + Real.log 2) / μ.real A := by
  rw [le_div_iff₀ hμ, mul_comm]; exact (stein_converse_nonasymptotic μ ν hA hfin hμ).2

/-- **Non-asymptotic Stein converse (`EReal` form)**: for probability measures `μ, ν` and
measurable `A` with `0 < μ.real A`,
`((μ.real A : ℝ) : EReal) * (-ENNReal.log (ν A)) ≤ (klDiv μ ν : EReal) + (Real.log 2 : EReal)`. -/
theorem stein_converse_nonasymptotic_ereal (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) (hμ : 0 < μ.real A) :
    ((μ.real A : ℝ) : EReal) * (-ENNReal.log (ν A)) ≤
      (klDiv μ ν : EReal) + (Real.log 2 : EReal) := by
  by_cases hfin : klDiv μ ν = ∞
  · rw [hfin]; simp
  · obtain ⟨hν_pos, hle⟩ := stein_converse_nonasymptotic μ ν hA hfin hμ
    have hν_ne0 : ν A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hν_pos
    rw [ENNReal.log_pos_real hν_ne0 (measure_ne_top ν A), ← EReal.coe_neg, ← EReal.coe_mul,
      ← EReal.coe_ennreal_toReal hfin, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hle

/-- **Non-asymptotic Stein converse (`ℝ≥0∞` form)**: for probability measures `μ, ν` and
measurable `A` with `0 < μ.real A`, `ENNReal.ofReal (μ.real A) * (-ENNReal.log (ν A)).toENNReal ≤
klDiv μ ν + ENNReal.ofReal (Real.log 2)`. -/
theorem stein_converse_nonasymptotic_ennreal (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {A : Set α} (hA : MeasurableSet A) (hμ : 0 < μ.real A) :
    ENNReal.ofReal (μ.real A) * (-ENNReal.log (ν A)).toENNReal ≤
      klDiv μ ν + ENNReal.ofReal (Real.log 2) := by
  have hlog2_nn : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  have hnonneg : (0 : EReal) ≤ -ENNReal.log (ν A) := by
    simpa only [neg_zero] using EReal.neg_le_neg_iff.mpr (ENNReal.log_le_zero_iff.mpr prob_le_one)
  refine EReal.coe_ennreal_le_coe_ennreal_iff.mp ?_
  rw [EReal.coe_ennreal_mul, EReal.coe_ennreal_ofReal, max_eq_left hμ.le, EReal.coe_ennreal_add,
    EReal.coe_ennreal_ofReal, max_eq_left hlog2_nn, EReal.coe_toENNReal hnonneg]
  exact stein_converse_nonasymptotic_ereal μ ν hA hμ

end Nonasymptotic

/-! ### 2. Asymptotic Stein converse via LLR strong law and product Radon–Nikodym transport -/

section Asymptotic

private lemma map_eval_fin_infinitePi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (n : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ P).map (fun (ω : ℕ → α) (i : Fin n) ↦ ω (i : ℕ)) =
      Measure.pi fun _ : Fin n ↦ P := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  have hmeas : Measurable (fun (ω : ℕ → α) (i : Fin n) ↦ ω (i : ℕ)) :=
    measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  rw [show (fun (ω : ℕ → α) (i : Fin n) ↦ ω (i : ℕ)) ⁻¹' (Set.univ.pi s) =
      Set.pi (Finset.range n : Set ℕ) (fun k ↦ if hk : k < n then s ⟨k, hk⟩ else Set.univ) by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Finset.mem_coe,
        Finset.mem_range]
      exact ⟨fun h k hk ↦ by simpa [hk] using h ⟨k, hk⟩,
        fun h i ↦ by simpa [i.isLt] using h i.val i.isLt⟩, Measure.infinitePi_pi]
  · exact Finset.prod_bij (fun k hk ↦ ⟨k, Finset.mem_range.mp hk⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Fin.val h)
      (fun i _ ↦ ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩)
      (fun k hk ↦ by simp [Finset.mem_range.mp hk])
  · intro k _; split_ifs with hk; exacts [hs ⟨k, hk⟩, MeasurableSet.univ]

private lemma tendsto_measureReal_avg_llr_gt_zero {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | (n : ℝ) * ((klDiv P Q).toReal + δ) < ∑ i : Fin n, llr P Q (x i)})
      atTop (𝓝 0) := by
  obtain ⟨hPQ, hllr⟩ := klDiv_ne_top_iff.mp hfin
  set D : ℝ := (klDiv P Q).toReal
  let μ_inf : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ P
  let X : ℕ → (ℕ → α) → ℝ := fun i ω ↦ llr P Q (ω i)
  have hmeas_llr : Measurable (llr P Q) := measurable_llr P Q
  have hX_id (i : ℕ) : IdentDistrib (X i) (llr P Q) μ_inf P :=
    ⟨(hmeas_llr.comp (measurable_pi_apply i)).aemeasurable, hmeas_llr.aemeasurable, by
      rw [show X i = llr P Q ∘ Function.eval i from rfl,
        ← Measure.map_map hmeas_llr (measurable_pi_apply i), Measure.infinitePi_map_eval]⟩
  have hslln := strong_law_ae_real X ((hX_id 0).integrable_iff.mpr hllr)
    (fun i j hij ↦ (iIndepFun_infinitePi (X := fun _ a ↦ llr P Q a)
      (fun _ ↦ hmeas_llr)).indepFun hij) fun i ↦ (hX_id i).trans (hX_id 0).symm
  rw [(hX_id 0).integral_eq.trans (toReal_klDiv_of_measure_eq hPQ (by simp)).symm] at hslln
  let F : ℕ → Set (ℕ → α) := fun n ↦
    {ω : ℕ → α | 1 ≤ n ∧ (n : ℝ) * (D + δ) < ∑ i ∈ Finset.range n, X i ω}
  have hF_meas : ∀ n, MeasurableSet (F n) := fun n ↦ by
    by_cases hn : 1 ≤ n
    · simpa [F, hn] using measurableSet_lt measurable_const
        (Finset.measurable_sum _ fun i _ ↦ hmeas_llr.comp (measurable_pi_apply i))
    · simp [F, hn]
  have hF_ind_tendsto : ∀ᵐ ω ∂μ_inf,
      Tendsto (fun n ↦ (F n).indicator (fun _ ↦ (1 : ℝ)) ω) atTop (𝓝 0) := by
    filter_upwards [hslln] with ω hω
    obtain ⟨N, hN⟩ :=
      eventually_atTop.mp (hω.eventually (gt_mem_nhds (lt_add_of_pos_right D hδ)))
    refine tendsto_atTop_of_eventually_const (i₀ := max N 1) fun n hn ↦ ?_
    have hmul : ∑ i ∈ Finset.range n, X i ω < (n : ℝ) * (D + δ) := by
      rw [mul_comm (n : ℝ)]
      exact (div_lt_iff₀ (Nat.cast_pos.mpr ((le_max_right N 1).trans hn))).mp
        (hN n ((le_max_left N 1).trans hn))
    have hnot : ω ∉ F n := fun hmem ↦ (not_lt_of_ge hmul.le) hmem.2
    exact Set.indicator_of_notMem hnot _
  have hF_tendsto : Tendsto (fun n ↦ μ_inf.real (F n)) atTop (𝓝 0) := by
    have hdom := tendsto_integral_of_dominated_convergence
      (F := fun n ↦ (F n).indicator (fun _ ↦ (1 : ℝ))) (f := fun _ ↦ (0 : ℝ)) (fun _ ↦ (1 : ℝ))
      (fun n ↦ aestronglyMeasurable_const.indicator (hF_meas n)) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by by_cases h : ω ∈ F n <;> simp [h]) hF_ind_tendsto
    rw [integral_zero _ ℝ] at hdom
    exact hdom.congr fun n ↦ by
      rw [integral_indicator (hF_meas n), setIntegral_const, smul_eq_mul, mul_one]
  refine hF_tendsto.congr' (Filter.EventuallyEq.symm (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩))
  let proj : (ℕ → α) → (Fin n → α) := fun ω i ↦ ω (i : ℕ)
  have hproj_meas : Measurable proj :=
    measurable_pi_iff.mpr fun i : Fin n ↦ measurable_pi_apply (i : ℕ)
  have hset_meas : MeasurableSet
      {x : Fin n → α | (n : ℝ) * (D + δ) < ∑ i : Fin n, llr P Q (x i)} :=
    measurableSet_lt measurable_const (Finset.measurable_sum (Finset.univ : Finset (Fin n))
      fun i _ ↦ hmeas_llr.comp (measurable_pi_apply i))
  dsimp only
  rw [measureReal_def, ← map_eval_fin_infinitePi P n, Measure.map_apply hproj_meas hset_meas,
    ← show F n = proj ⁻¹' {x : Fin n → α | (n : ℝ) * (D + δ) < ∑ i : Fin n, llr P Q (x i)} by
      ext ω; simp only [F, Set.mem_ofPred_eq, hn, true_and, Set.mem_preimage, proj]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ llr P Q (ω k)) n]]; rfl

private lemma ereal_le_of_forall_pos_le_add {L : EReal} {D : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → L ≤ ((D + δ : ℝ) : EReal)) : L ≤ (D : EReal) := by
  induction L with
  | bot => exact bot_le
  | top => exact False.elim ((EReal.coe_lt_top (D + 1)).not_ge (h 1 zero_lt_one))
  | coe r => exact EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun δ hδ ↦
      EReal.coe_le_coe_iff.mp (h δ hδ))

private lemma stein_converse_of_withDensity {α : Type*} [MeasurableSpace α]
    (P Q : Measure α) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] (μ ν : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)]
    (proj : ∀ n, Ω n → (Fin n → α)) (hproj_meas : ∀ n, Measurable (proj n))
    (hproj_map : ∀ n, (μ n).map (proj n) = Measure.pi fun _ : Fin n ↦ P)
    (hμ_wd : ∀ n, μ n = (ν n).withDensity fun ω ↦ ∏ i : Fin n, P.rnDeriv Q (proj n ω i))
    (A : ∀ n : ℕ, Set (Ω n)) (hA : ∀ n : ℕ, MeasurableSet (A n)) {ε : ℝ} (hε : ε < 1)
    (hlevel : Filter.limsup (fun n : ℕ ↦ (μ n).real (A n)ᶜ) Filter.atTop ≤ ε) :
    Filter.limsup (fun n : ℕ ↦ (-ENNReal.log (ν n (A n))) / (n : EReal)) Filter.atTop ≤
      (klDiv P Q : EReal) := by
  have hPQ : P ≪ Q := (klDiv_ne_top_iff.mp hfin).1
  set D : ℝ := (klDiv P Q).toReal; rw [(EReal.coe_ennreal_toReal hfin).symm]
  refine ereal_le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set δ' : ℝ := δ / 2; have hδ' : 0 < δ' := half_pos hδ
  let η : ℝ := (ε + 1) / 2; let c : ℝ := (1 - η) / 2
  have hc_pos : 0 < c := by dsimp [c, η]; linarith
  have hev_compl : ∀ᶠ n : ℕ in atTop, (μ n).real (A n)ᶜ < η :=
    eventually_lt_of_limsup_lt (hlevel.trans_lt (by dsimp [η]; linarith))
      (isBoundedUnder_of ⟨1, fun _ ↦ measureReal_le_one⟩)
  have hev_A : ∀ᶠ n : ℕ in atTop, 2 * c < (μ n).real (A n) := hev_compl.mono fun n hn ↦ by
    rw [measureReal_compl (hA n), measureReal_def, measure_univ, ENNReal.toReal_one] at hn
    dsimp [c]; linarith
  let B : ∀ n : ℕ, Set (Fin n → α) := fun n ↦
    {x : Fin n → α | ∑ i : Fin n, llr P Q (x i) ≤ (n : ℝ) * (D + δ')}
  let G₀ : Set α := {a : α | 0 < P.rnDeriv Q a ∧ P.rnDeriv Q a < ⊤}
  let G : ∀ n : ℕ, Set (Fin n → α) := fun n ↦ {x : Fin n → α | ∀ i : Fin n, x i ∈ G₀}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦ measurableSet_le
    (Finset.measurable_sum _ fun i _ ↦ (measurable_llr P Q).comp (measurable_pi_apply i))
    measurable_const
  have hG₀_meas : MeasurableSet G₀ := (measurableSet_lt measurable_const
    (P.measurable_rnDeriv Q)).inter (measurableSet_lt (P.measurable_rnDeriv Q) measurable_const)
  have hG_meas : ∀ n, MeasurableSet (G n) := fun n ↦ by
    rw [show G n = ⋂ i : Fin n, (fun x : Fin n → α ↦ x i) ⁻¹' G₀ by ext x; simp [G]]
    exact MeasurableSet.iInter fun i ↦ hG₀_meas.preimage (measurable_pi_apply i)
  have hG_null : ∀ n, (Measure.pi fun _ : Fin n ↦ P) (G n)ᶜ = 0 := fun n ↦ by
    have hN : P G₀ᶜ = 0 := ae_iff.mp (by
      filter_upwards [Measure.rnDeriv_pos hPQ, hPQ.ae_le (P.rnDeriv_lt_top Q)] with a h0 h1
      exact ⟨h0, h1⟩)
    rw [show (G n)ᶜ = ⋃ i : Fin n, (fun x : Fin n → α ↦ x i) ⁻¹' G₀ᶜ by ext x; simp [G]]
    exact measure_iUnion_null fun i ↦ by
      rw [← Measure.map_apply (measurable_pi_apply i) hG₀_meas.compl,
        (measurePreserving_eval (fun _ : Fin n ↦ P) i).map_eq, hN]
  have hev_B : ∀ᶠ n : ℕ in atTop, (Measure.pi fun _ : Fin n ↦ P).real (B n)ᶜ < c :=
    ((tendsto_measureReal_avg_llr_gt_zero P Q hfin hδ').congr fun n ↦ by
      congr 1; ext x; simp [B, D]).eventually (gt_mem_nhds hc_pos)
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (-Real.log c) / (n : ℝ) ≤ δ' :=
    (eventually_ge_atTop 1).and (((tendsto_const_nhds (x := -Real.log c)).div_atTop
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hδ'))
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev_A, hev_B, hev_n] with n hnA hnB ⟨hn1, hn_log⟩
  have hBn_real : (μ n).real (proj n ⁻¹' (B n)ᶜ) < c := by
    rwa [← map_measureReal_apply (hproj_meas n) (hB_meas n).compl, hproj_map n]
  have hGn_real : (μ n).real (proj n ⁻¹' (G n)ᶜ) = 0 := by
    rw [← map_measureReal_apply (hproj_meas n) (hG_meas n).compl, hproj_map n,
      measureReal_def, hG_null n, ENNReal.toReal_zero]
  let E : Set (Ω n) := A n ∩ (proj n ⁻¹' (B n ∩ G n))
  have hE_meas : MeasurableSet E :=
    (hA n).inter (((hB_meas n).inter (hG_meas n)).preimage (hproj_meas n))
  have hA_sub : A n ⊆ E ∪ (proj n ⁻¹' (B n)ᶜ ∪ proj n ⁻¹' (G n)ᶜ) := fun ω hωA ↦ by
    by_cases hωB : proj n ω ∈ B n
    · exact if hωG : proj n ω ∈ G n then Or.inl ⟨hωA, hωB, hωG⟩ else Or.inr (Or.inr hωG)
    · exact Or.inr (Or.inl hωB)
  have hc_le_mu : ENNReal.ofReal c ≤ μ n E := by
    have := measureReal_mono hA_sub (μ := μ n)
    have := measureReal_union_le (μ := μ n) E (proj n ⁻¹' (B n)ᶜ ∪ proj n ⁻¹' (G n)ᶜ)
    have := measureReal_union_le (μ := μ n) (proj n ⁻¹' (B n)ᶜ) (proj n ⁻¹' (G n)ᶜ)
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
      (by rw [← measureReal_def]; linarith)
  have hmu_le_nu : μ n E ≤ ENNReal.ofReal (Real.exp ((n : ℝ) * (D + δ'))) * ν n (A n) := by
    rw [hμ_wd n, withDensity_apply _ hE_meas]
    have hbd : ∫⁻ ω in E, (∏ i : Fin n, P.rnDeriv Q (proj n ω i)) ∂ν n ≤
        ∫⁻ _ in E, ENNReal.ofReal (Real.exp ((n : ℝ) * (D + δ'))) ∂ν n := by
      refine setLIntegral_mono' hE_meas fun ω hω ↦ ?_
      have hfac : ∀ i : Fin n, P.rnDeriv Q (proj n ω i) =
          ENNReal.ofReal (Real.exp (llr P Q (proj n ω i))) := fun i ↦ by
        have hi := hω.2.2 i
        rw [llr_def, Real.exp_log (ENNReal.toReal_pos hi.1.ne' hi.2.ne),
          ENNReal.ofReal_toReal hi.2.ne]
      rw [show (∏ i : Fin n, P.rnDeriv Q (proj n ω i)) =
          ENNReal.ofReal (Real.exp (∑ i : Fin n, llr P Q (proj n ω i))) by
        simp_rw [hfac, Real.exp_sum]
        exact (ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le).symm]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hω.2.1)
    refine hbd.trans ?_
    rw [setLIntegral_const]
    exact mul_le_mul_of_nonneg_left (measure_mono Set.inter_subset_left) zero_le
  have hcexp_le : ENNReal.ofReal (c * Real.exp (-((n : ℝ) * (D + δ')))) ≤ ν n (A n) := by
    have hmul := mul_le_mul_of_nonneg_right (hc_le_mu.trans hmu_le_nu)
      (zero_le (a := ENNReal.ofReal (Real.exp (-((n : ℝ) * (D + δ'))))))
    rwa [← ENNReal.ofReal_mul hc_pos.le, mul_right_comm,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      ENNReal.ofReal_one, one_mul] at hmul
  have hlog_le := ENNReal.log_monotone hcexp_le
  rw [ENNReal.log_ofReal_of_pos (mul_pos hc_pos (Real.exp_pos _)),
    Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog_le
  have hneg_le : -ENNReal.log (ν n (A n)) ≤ (((n : ℝ) * (D + δ') - Real.log c : ℝ) : EReal) :=
    (EReal.neg_le_neg_iff.mpr hlog_le).trans_eq (by rw [← EReal.coe_neg]; congr 1; ring)
  have hlogc_mul : -Real.log c ≤ (n : ℝ) * δ' := by
    rw [mul_comm]; exact (div_le_iff₀ (Nat.cast_pos.mpr hn1)).mp hn_log
  refine (EReal.div_le_iff_le_mul (by exact_mod_cast hn1) (EReal.natCast_ne_top n)).mpr ?_
  refine hneg_le.trans ?_
  rw [← EReal.coe_coe_eq_natCast n, ← EReal.coe_mul, EReal.coe_le_coe_iff,
    show δ = δ' + δ' by dsimp [δ']; ring]; linarith

/-- **Asymptotic Stein converse (`EReal.limsup` form)**: for probability measures `P, Q` on `α`
and measurable tests `A n ⊆ Fin n → α` with `limsup_{n → ∞} P^n((A n)ᶜ) ≤ ε < 1`,
`limsup_{n → ∞} -(ENNReal.log (Q^n (A n))) / n ≤ (klDiv P Q : EReal)`. -/
theorem stein_converse {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (A : ∀ n : ℕ, Set (Fin n → α))
    (hA : ∀ n : ℕ, MeasurableSet (A n)) {ε : ℝ} (hε : ε < 1)
    (hlevel : Filter.limsup (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real (A n)ᶜ)
      Filter.atTop ≤ ε) :
    Filter.limsup (fun n : ℕ ↦
        (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ Q) (A n))) / (n : EReal))
      Filter.atTop ≤ (klDiv P Q : EReal) := by
  by_cases hfin : klDiv P Q = ∞
  · rw [hfin]; exact le_top
  · have hPQ : P ≪ Q := (klDiv_ne_top_iff.mp hfin).1
    have hwd : ∀ n : ℕ, (Measure.pi fun _ : Fin n ↦ P) =
        (Measure.pi fun _ : Fin n ↦ Q).withDensity
          (fun x : Fin n → α ↦ ∏ i : Fin n, P.rnDeriv Q (x i)) := fun n ↦ by
      have hsf : SigmaFinite (Q.withDensity (P.rnDeriv Q)) := by
        rw [Measure.withDensity_rnDeriv_eq P Q hPQ]; infer_instance
      simpa only [Measure.withDensity_rnDeriv_eq P Q hPQ] using
        TauCeti.pi_withDensity (fun _ : Fin n ↦ Q) (fun _ ↦ P.measurable_rnDeriv Q)
    exact stein_converse_of_withDensity P Q hfin (fun n ↦ Fin n → α)
      (fun n ↦ Measure.pi fun _ : Fin n ↦ P) (fun n ↦ Measure.pi fun _ : Fin n ↦ Q)
      (fun _ ↦ id) (fun _ ↦ measurable_id) (fun _ ↦ Measure.map_id) hwd A hA hε hlevel

private lemma exponent_le_of_limsup_neg_log_div_le {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (ν : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (ν n)] (A : ∀ n : ℕ, Set (Ω n)) {L : ℝ}
    (hlim : Filter.limsup (fun n : ℕ ↦ (-ENNReal.log (ν n (A n))) / (n : EReal))
      Filter.atTop ≤ (L : EReal))
    {θ : ℝ} (hθ : ∀ᶠ n : ℕ in Filter.atTop, (ν n).real (A n) ≤ Real.exp (-(n : ℝ) * θ)) :
    θ ≤ L := by
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      (θ : EReal) ≤ (-ENNReal.log (ν n (A n))) / (n : EReal) := by
    filter_upwards [eventually_ge_atTop 1, hθ] with n hn1 hn
    rw [measureReal_def] at hn
    have hlog_le := ENNReal.log_monotone
      ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.exp_pos _).le).mpr hn)
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog_le
    have hneg : (((n : ℝ) * θ : ℝ) : EReal) ≤ -ENNReal.log (ν n (A n)) :=
      (by rw [← EReal.coe_neg, neg_neg] :
        (((n : ℝ) * θ : ℝ) : EReal) = -((-((n : ℝ) * θ) : ℝ) : EReal)).trans_le
        (EReal.neg_le_neg_iff.mpr (by simpa [neg_mul] using hlog_le))
    refine (EReal.le_div_iff_mul_le (by exact_mod_cast hn1) (EReal.natCast_ne_top n)).mpr ?_
    rwa [← EReal.coe_coe_eq_natCast n, ← EReal.coe_mul, mul_comm θ (n : ℝ)]
  exact EReal.coe_le_coe_iff.mp
    (((limsup_const (θ : EReal)).symm.trans_le (limsup_le_limsup hev)).trans hlim)

/-- **Asymptotic Stein converse (real exponent-witness form)**: when `klDiv P Q ≠ ∞`, any test
sequence `A n` with `limsup P^n((A n)ᶜ) ≤ ε < 1` and `(Q^n).real (A n) ≤ Real.exp (-n * θ)`
eventually satisfies `θ ≤ (klDiv P Q).toReal`. -/
theorem stein_converse_exponent {α : Type*} [MeasurableSpace α] (P Q : Measure α)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hfin : klDiv P Q ≠ ∞)
    (A : ∀ n : ℕ, Set (Fin n → α)) (hA : ∀ n : ℕ, MeasurableSet (A n)) {ε : ℝ} (hε : ε < 1)
    (hlevel : Filter.limsup (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real (A n)ᶜ)
      Filter.atTop ≤ ε)
    {θ : ℝ} (hθ : ∀ᶠ n : ℕ in Filter.atTop,
      (Measure.pi fun _ : Fin n ↦ Q).real (A n) ≤ Real.exp (-(n : ℝ) * θ)) :
    θ ≤ (klDiv P Q).toReal :=
  exponent_le_of_limsup_neg_log_div_le (fun n ↦ Measure.pi fun _ : Fin n ↦ Q) A
    ((stein_converse P Q A hA hε hlevel).trans_eq (EReal.coe_ennreal_toReal hfin).symm) hθ

end Asymptotic

/-! ### 3. Same-kernel channel KL invariance and randomized Stein converses -/

section Randomized

private lemma tsum_prod_fin {n : ℕ} {β : Fin n → Type*} (g : ∀ i, β i → ℝ≥0∞) :
    ∑' f : ∀ i, β i, ∏ i, g i (f i) = ∏ i, ∑' x, g i x := by
  induction n with
  | zero =>
    rw [tsum_eq_single (fun i ↦ i.elim0) fun f hf ↦ False.elim (hf (funext fun i ↦ i.elim0))]
    simp
  | succ n ih =>
    rw [← (Fin.consEquiv β).tsum_eq, _root_.tsum_prod']
    have hprod (x : β 0) (rest : ∀ j : Fin n, β j.succ) :
        (∏ i : Fin (n + 1), g i (Fin.consEquiv β (x, rest) i)) =
          g 0 x * ∏ j : Fin n, g j.succ (rest j) := Fin.prod_univ_succ _
    simp_rw [hprod, ENNReal.tsum_mul_left, ih (fun j ↦ g j.succ), ENNReal.tsum_mul_right,
      Fin.prod_univ_succ]

private lemma toMeasure_pmf_pi {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (p : ∀ i, PMF (α i)) :
    (PMF.pi p).toMeasure = Measure.pi fun i ↦ (p i).toMeasure := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [PMF.toMeasure_apply _ (MeasurableSet.univ_pi hs)]
  have hind (f : ∀ i, α i) :
      (Set.univ.pi s).indicator (PMF.pi p) f = ∏ i, (s i).indicator (p i) (f i) := by
    by_cases hf : f ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hf, PMF.pi_apply]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hf i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hf]
      simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hf
      obtain ⟨i₀, hi₀⟩ := hf
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  simp_rw [hind]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ev : (∀ j : Fin (Fintype.card ι), α (e j)) ≃ ∀ i : ι, α i := Equiv.piCongrLeft α e
  rw [← ev.tsum_eq]
  have hcongr : ∀ g : ∀ j, α (e j),
      (∏ i, (s i).indicator (p i) (ev g i)) = ∏ j, (s (e j)).indicator (p (e j)) (g j) :=
    fun g ↦ (e.prod_comp _).symm.trans (Finset.prod_congr rfl fun j _ ↦ by simp [ev])
  simp_rw [hcongr, tsum_prod_fin, e.prod_comp (fun i ↦ ∑' x, (s i).indicator (p i) x)]
  exact Finset.prod_congr rfl fun i _ ↦ (PMF.toMeasure_apply (p i) (hs i)).symm

private noncomputable def channelKernelOnSupports {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (S : Set X) (hS : S.Countable)
    (x₀ : X) (K : DiscreteChannel X Y) : Kernel X Y where
  toFun := by classical exact fun x ↦ if x ∈ S then (K x).toMeasure else (K x₀).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun t _ U _ ↦ ?_
    let f : X → Measure Y := fun x ↦ if x ∈ S then (K x).toMeasure else (K x₀).toMeasure
    rw [show (fun x ↦ f x t) ⁻¹' U =
        (S ∩ (fun x ↦ f x t) ⁻¹' U) ∪ (Sᶜ ∩ (fun x ↦ f x t) ⁻¹' U) by
      ext x; by_cases hx : x ∈ S <;> simp [hx]]
    refine MeasurableSet.union (hS.mono Set.inter_subset_left).measurableSet ?_
    by_cases h0 : (K x₀).toMeasure t ∈ U
    · rw [show Sᶜ ∩ (fun x ↦ f x t) ⁻¹' U = Sᶜ by
        ext x; simp (config := { contextual := true }) [f, h0]]; exact hS.measurableSet.compl
    · rw [show Sᶜ ∩ (fun x ↦ f x t) ⁻¹' U = ∅ by
        ext x; simp (config := { contextual := true }) [f, h0]]; exact MeasurableSet.empty

private instance instIsMarkovKernelChannelKernelOnSupports {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (S : Set X) (hS : S.Countable) (x₀ : X)
    (K : DiscreteChannel X Y) : IsMarkovKernel (channelKernelOnSupports S hS x₀ K) := by
  classical
  refine ⟨fun x ↦ ?_⟩
  change IsProbabilityMeasure (if x ∈ S then (K x).toMeasure else (K x₀).toMeasure)
  split_ifs <;> infer_instance

private lemma toMeasure_channelJointPMF_eq_compProd {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (p : PMF X) (S : Set X)
    (hS : S.Countable) (x₀ : X) (hpS : p.support ⊆ S) (K : DiscreteChannel X Y) :
    (channelJointPMF p K).toMeasure = p.toMeasure ⊗ₘ channelKernelOnSupports S hS x₀ K := by
  classical
  ext s hs
  rw [channelJointPMF_def, PMF.toMeasure_bind_apply _ _ _ hs, Measure.compProd_apply hs,
    ← PMF.restrict_toMeasure_support p,
    lintegral_countable (μ := p.toMeasure) _ p.support_countable]
  have hterm : ∀ x : X, ((K x).map (Prod.mk x)).toMeasure s =
      (K x).toMeasure (Prod.mk x ⁻¹' s) := fun x ↦ by
    rw [← PMF.toMeasure_map _ _ measurable_prodMk_left,
      Measure.map_apply measurable_prodMk_left hs]
  simp_rw [hterm]
  have hsub : (fun x : X ↦ p x * (K x).toMeasure (Prod.mk x ⁻¹' s)).support ⊆ p.support := by
    intro x hx; rw [Function.mem_support] at hx
    by_contra hx0; rw [PMF.mem_support_iff, not_not] at hx0; exact hx (by simp [hx0])
  rw [← tsum_subtype_eq_of_support_subset hsub]
  refine tsum_congr fun x ↦ ?_
  rw [PMF.toMeasure_apply_singleton p x.val (measurableSet_singleton x.val), mul_comm]; congr 1
  change (K x.val).toMeasure (Prod.mk x.val ⁻¹' s) =
    (if x.val ∈ S then (K x.val).toMeasure else (K x₀).toMeasure) (Prod.mk x.val ⁻¹' s)
  rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hpS x.property))]

private lemma klDiv_channelJointPMF_same_channel {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (p q : PMF X) (K : DiscreteChannel X Y) :
    klDiv (channelJointPMF p K).toMeasure (channelJointPMF q K).toMeasure =
      klDiv p.toMeasure q.toMeasure := by
  let S : Set X := p.support ∪ q.support
  rw [toMeasure_channelJointPMF_eq_compProd p S (p.support_countable.union q.support_countable)
      p.support_nonempty.choose Set.subset_union_left K,
    toMeasure_channelJointPMF_eq_compProd q S (p.support_countable.union q.support_countable)
      p.support_nonempty.choose Set.subset_union_right K, klDiv_compProd_left]

private lemma toMeasure_channelOutputPMF_apply {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (p : PMF X) (K : DiscreteChannel X Y) {E : Set Y} (hE : MeasurableSet E) :
    (channelOutputPMF p K).toMeasure E = (channelJointPMF p K).toMeasure (Prod.snd ⁻¹' E) := by
  rw [← map_snd_channelJointPMF, ← PMF.toMeasure_map _ _ measurable_snd,
    Measure.map_apply measurable_snd hE]

/-- **Same-kernel channel KL invariance**: passing `n`-fold i.i.d. input laws `P^n` and `Q^n`
through a common discrete channel `K : DiscreteChannel (Fin n → V) Z` preserves relative entropy:
`klDiv (channelJointPMF P^n K).toMeasure (channelJointPMF Q^n K).toMeasure =
n * klDiv P.toMeasure Q.toMeasure`. -/
theorem klDiv_channelJointPMF_same_kernel
    {V Z : Type*} [MeasurableSpace V] [MeasurableSingletonClass V] [MeasurableSpace Z]
    (n : ℕ) (P Q : PMF V) (K : DiscreteChannel (Fin n → V) Z) :
    klDiv (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure =
      (n : ℝ≥0∞) * klDiv P.toMeasure Q.toMeasure := by
  rw [klDiv_channelJointPMF_same_channel, toMeasure_pmf_pi, toMeasure_pmf_pi, klDiv_pi_const]
  simp

/-- **Non-asymptotic randomized Stein converse (joint law, `ℝ` form)**. -/
theorem stein_randomized_converse_nonasymptotic {V Z : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Z] (n : ℕ) (P Q : PMF V)
    (K : DiscreteChannel (Fin n → V) Z) (hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞)
    {A : Set ((Fin n → V) × Z)} (hA : MeasurableSet A)
    (hP : 0 < (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real A) :
    0 < (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure.real A ∧
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real A *
        (-Real.log ((channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure.real A)) ≤
        (n : ℝ) * (klDiv P.toMeasure Q.toMeasure).toReal + Real.log 2 := by
  have hkl := klDiv_channelJointPMF_same_kernel n P Q K
  have hres := stein_converse_nonasymptotic
    (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure
    (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure hA
    (hkl ▸ ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hfin) hP
  rwa [hkl, ENNReal.toReal_mul, ENNReal.toReal_natCast] at hres

/-- **Non-asymptotic randomized Stein converse (joint law, `EReal` form)**. -/
theorem stein_randomized_converse_nonasymptotic_ereal {V Z : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Z] (n : ℕ) (P Q : PMF V)
    (K : DiscreteChannel (Fin n → V) Z) {A : Set ((Fin n → V) × Z)} (hA : MeasurableSet A)
    (hP : 0 < (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real A) :
    (((channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real A : ℝ) : EReal) *
        (-ENNReal.log ((channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure A)) ≤
      (n : EReal) * (klDiv P.toMeasure Q.toMeasure : EReal) + (Real.log 2 : EReal) := by
  have hres := stein_converse_nonasymptotic_ereal
    (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure
    (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure hA hP
  rwa [klDiv_channelJointPMF_same_kernel, EReal.coe_ennreal_mul, ENNReal.toEReal_natCast] at hres

/-- **Non-asymptotic randomized Stein converse (channel output law, `ℝ` form)**. -/
theorem stein_randomized_converse_output_nonasymptotic {V Z : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Z] (n : ℕ) (P Q : PMF V)
    (K : DiscreteChannel (Fin n → V) Z) (hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞)
    {E : Set Z} (hE : MeasurableSet E)
    (hP : 0 < (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real E) :
    0 < (channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure.real E ∧
      (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real E *
        (-Real.log ((channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure.real E)) ≤
        (n : ℝ) * (klDiv P.toMeasure Q.toMeasure).toReal + Real.log 2 := by
  simp only [measureReal_def, toMeasure_channelOutputPMF_apply _ _ hE] at hP ⊢
  exact stein_randomized_converse_nonasymptotic n P Q K hfin (hE.preimage measurable_snd) hP

/-- **Non-asymptotic randomized Stein converse (channel output law, `EReal` form)**. -/
theorem stein_randomized_converse_output_nonasymptotic_ereal {V Z : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] [MeasurableSpace Z] (n : ℕ) (P Q : PMF V)
    (K : DiscreteChannel (Fin n → V) Z) {E : Set Z} (hE : MeasurableSet E)
    (hP : 0 < (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real E) :
    (((channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) K).toMeasure.real E : ℝ) : EReal) *
        (-ENNReal.log ((channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) K).toMeasure E)) ≤
      (n : EReal) * (klDiv P.toMeasure Q.toMeasure : EReal) + (Real.log 2 : EReal) := by
  simp only [measureReal_def, toMeasure_channelOutputPMF_apply _ _ hE] at hP ⊢
  exact stein_randomized_converse_nonasymptotic_ereal n P Q K (hE.preimage measurable_snd) hP

/-- **Asymptotic randomized Stein converse (joint law, `EReal.limsup` form)**: for shared discrete
channels `K n : DiscreteChannel (Fin n → V) (Z n)` and measurable events `A n` with
`limsup P_joint^n((A n)ᶜ) ≤ ε < 1`, the asymptotic Type-II error exponent under `Q_joint^n` is at
most `(klDiv P.toMeasure Q.toMeasure : EReal)`. -/
theorem stein_randomized_converse {V : Type*} [MeasurableSpace V] [MeasurableSingletonClass V]
    {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (P Q : PMF V) (K : ∀ n : ℕ, DiscreteChannel (Fin n → V) (Z n))
    (A : ∀ n : ℕ, Set ((Fin n → V) × Z n)) (hA : ∀ n : ℕ, MeasurableSet (A n))
    {ε : ℝ} (hε : ε < 1) (hlevel : Filter.limsup (fun n : ℕ ↦
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) (K n)).toMeasure.real (A n)ᶜ)
      Filter.atTop ≤ ε) :
    Filter.limsup (fun n : ℕ ↦
        (-ENNReal.log ((channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure (A n))) /
          (n : EReal)) Filter.atTop ≤ (klDiv P.toMeasure Q.toMeasure : EReal) := by
  by_cases hfin : klDiv P.toMeasure Q.toMeasure = ∞
  · rw [hfin]; exact le_top
  · have hPQ : P.toMeasure ≪ Q.toMeasure := (klDiv_ne_top_iff.mp hfin).1
    let Pn (n : ℕ) : PMF (Fin n → V) := PMF.pi fun _ : Fin n ↦ P
    let Qn (n : ℕ) : PMF (Fin n → V) := PMF.pi fun _ : Fin n ↦ Q
    have hwd (n : ℕ) : (channelJointPMF (Pn n) (K n)).toMeasure =
        (channelJointPMF (Qn n) (K n)).toMeasure.withDensity
          (fun ω ↦ ∏ i : Fin n, P.toMeasure.rnDeriv Q.toMeasure (ω.1 i)) := by
      have hmeas := P.toMeasure.measurable_rnDeriv Q.toMeasure
      have : SigmaFinite (Q.toMeasure.withDensity (P.toMeasure.rnDeriv Q.toMeasure)) := by
        rw [Measure.withDensity_rnDeriv_eq P.toMeasure Q.toMeasure hPQ]; infer_instance
      have hpi : (Pn n).toMeasure = (Qn n).toMeasure.withDensity
          (fun x : Fin n → V ↦ ∏ i : Fin n, P.toMeasure.rnDeriv Q.toMeasure (x i)) := by
        rw [toMeasure_pmf_pi, toMeasure_pmf_pi,
          ← TauCeti.pi_withDensity (fun _ : Fin n ↦ Q.toMeasure) (fun _ ↦ hmeas)]
        congr 1; funext _; exact (Measure.withDensity_rnDeriv_eq P.toMeasure Q.toMeasure hPQ).symm
      let S : Set (Fin n → V) := (Pn n).support ∪ (Qn n).support
      have hS := (Pn n).support_countable.union (Qn n).support_countable
      let x₀ : Fin n → V := (Pn n).support_nonempty.choose
      have hprod_meas : Measurable (fun x : Fin n → V ↦
          ∏ i : Fin n, P.toMeasure.rnDeriv Q.toMeasure (x i)) :=
        Finset.measurable_prod _ fun i _ ↦ hmeas.comp (measurable_pi_apply i)
      rw [toMeasure_channelJointPMF_eq_compProd (Pn n) S hS x₀ Set.subset_union_left (K n),
        toMeasure_channelJointPMF_eq_compProd (Qn n) S hS x₀ Set.subset_union_right (K n), hpi,
        Measure.withDensity_compProd hprod_meas]
    exact stein_converse_of_withDensity P.toMeasure Q.toMeasure hfin
      (fun n ↦ (Fin n → V) × Z n) (fun n ↦ (channelJointPMF (Pn n) (K n)).toMeasure)
      (fun n ↦ (channelJointPMF (Qn n) (K n)).toMeasure) (fun _ ↦ Prod.fst)
      (fun _ ↦ measurable_fst) (fun n ↦ by rw [PMF.toMeasure_map _ _ measurable_fst,
        map_fst_channelJointPMF, toMeasure_pmf_pi]) hwd A hA hε hlevel

/-- **Asymptotic randomized Stein converse (joint law, real exponent form)**. -/
theorem stein_randomized_converse_exponent {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (P Q : PMF V) (K : ∀ n : ℕ, DiscreteChannel (Fin n → V) (Z n))
    (hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞)
    (A : ∀ n : ℕ, Set ((Fin n → V) × Z n)) (hA : ∀ n : ℕ, MeasurableSet (A n))
    {ε : ℝ} (hε : ε < 1) (hlevel : Filter.limsup (fun n : ℕ ↦
        (channelJointPMF (PMF.pi fun _ : Fin n ↦ P) (K n)).toMeasure.real (A n)ᶜ)
      Filter.atTop ≤ ε)
    {θ : ℝ} (hθ : ∀ᶠ n : ℕ in Filter.atTop,
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure.real (A n) ≤
        Real.exp (-(n : ℝ) * θ)) :
    θ ≤ (klDiv P.toMeasure Q.toMeasure).toReal :=
  exponent_le_of_limsup_neg_log_div_le
    (fun n ↦ (channelJointPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure) A
    ((stein_randomized_converse P Q K A hA hε hlevel).trans_eq
      (EReal.coe_ennreal_toReal hfin).symm) hθ

/-- **Asymptotic randomized Stein converse (channel output law, `EReal.limsup` form)**. -/
theorem stein_randomized_converse_output {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (P Q : PMF V) (K : ∀ n : ℕ, DiscreteChannel (Fin n → V) (Z n))
    (E : ∀ n : ℕ, Set (Z n)) (hE : ∀ n : ℕ, MeasurableSet (E n)) {ε : ℝ} (hε : ε < 1)
    (hlevel : Filter.limsup (fun n : ℕ ↦
        (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) (K n)).toMeasure.real (E n)ᶜ)
      Filter.atTop ≤ ε) :
    Filter.limsup (fun n : ℕ ↦
        (-ENNReal.log ((channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure (E n))) /
          (n : EReal)) Filter.atTop ≤ (klDiv P.toMeasure Q.toMeasure : EReal) := by
  have hmap (n) (p : PMF _) : (channelOutputPMF p (K n)).toMeasure (E n) =
      (channelJointPMF p (K n)).toMeasure (Prod.snd ⁻¹' E n) :=
    toMeasure_channelOutputPMF_apply p (K n) (hE n)
  have hmap_compl (n) (p : PMF _) : (channelOutputPMF p (K n)).toMeasure.real (E n)ᶜ =
      (channelJointPMF p (K n)).toMeasure.real (Prod.snd ⁻¹' E n)ᶜ := by
    rw [measureReal_def, toMeasure_channelOutputPMF_apply p (K n) (hE n).compl,
      Set.preimage_compl, ← measureReal_def]
  simp_rw [hmap]; simp_rw [hmap_compl] at hlevel
  exact stein_randomized_converse P Q K (fun n ↦ Prod.snd ⁻¹' E n)
    (fun n ↦ (hE n).preimage measurable_snd) hε hlevel

/-- **Asymptotic randomized Stein converse (channel output law, real exponent form)**. -/
theorem stein_randomized_converse_output_exponent {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {Z : ℕ → Type*} [∀ n, MeasurableSpace (Z n)]
    (P Q : PMF V) (K : ∀ n : ℕ, DiscreteChannel (Fin n → V) (Z n))
    (hfin : klDiv P.toMeasure Q.toMeasure ≠ ∞)
    (E : ∀ n : ℕ, Set (Z n)) (hE : ∀ n : ℕ, MeasurableSet (E n)) {ε : ℝ} (hε : ε < 1)
    (hlevel : Filter.limsup (fun n : ℕ ↦
        (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P) (K n)).toMeasure.real (E n)ᶜ)
      Filter.atTop ≤ ε)
    {θ : ℝ} (hθ : ∀ᶠ n : ℕ in Filter.atTop,
      (channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure.real (E n) ≤
        Real.exp (-(n : ℝ) * θ)) :
    θ ≤ (klDiv P.toMeasure Q.toMeasure).toReal :=
  exponent_le_of_limsup_neg_log_div_le
    (fun n ↦ (channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q) (K n)).toMeasure) E
    ((stein_randomized_converse_output P Q K E hE hε hlevel).trans_eq
      (EReal.coe_ennreal_toReal hfin).symm) hθ

end Randomized

/-! ### 4. Non-vacuity and sharpness witnesses on `Bool` -/

section Witnesses

private noncomputable def threeQuarterBoolPMF : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ ENNReal.ofReal (if b then 3 / 4 else 1 / 4)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private lemma threeQuarterBoolPMF_apply (b : Bool) :
    threeQuarterBoolPMF b = ENNReal.ofReal (if b then 3 / 4 else 1 / 4) := by
  simp [threeQuarterBoolPMF]

private lemma uniformBool_apply (b : Bool) : PMF.uniformFintype Bool b = (2 : ℝ≥0∞)⁻¹ := by
  rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]

private lemma bool_pmf_toMeasure_eq_bernoulli (p : PMF Bool) (r : unitInterval)
    (ht : p true = ENNReal.ofReal (r : ℝ)) (hf : p false = ENNReal.ofReal (1 - (r : ℝ))) :
    p.toMeasure = bernoulliMeasure true false r := by
  refine Measure.ext_iff_singleton.mpr ?_; rintro (_ | _)
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), hf,
      bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl,
      ENNReal.coe_nnreal_eq]; rfl
  · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), ht,
      bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp),
      ENNReal.coe_nnreal_eq]; rfl

private lemma uniformBool_toMeasure_eq_bernoulli :
    (PMF.uniformFintype Bool).toMeasure =
      bernoulliMeasure true false ⟨(2⁻¹ : ℝ), by norm_num, by norm_num⟩ := by
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  exact bool_pmf_toMeasure_eq_bernoulli _ _ (uniformBool_apply true ▸ hhalf)
    (by rw [uniformBool_apply, hhalf]; norm_num)

private lemma klDiv_pure_true_uniformBool :
    klDiv (PMF.pure true).toMeasure (PMF.uniformFintype Bool).toMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [PMF.toMeasure_pure, uniformBool_toMeasure_eq_bernoulli, ← bernoulliMeasure_one true false]
  simpa [binaryKL_def, Real.log_inv] using
    binaryKL_one_left (q := (⟨(2⁻¹ : ℝ), by norm_num, by norm_num⟩ : unitInterval)) (by norm_num)

private lemma pmf_pi_pure {n : ℕ} {α : Type*} (a : α) :
    (PMF.pi fun _ : Fin n ↦ PMF.pure a) = PMF.pure (fun _ ↦ a) := by
  classical ext x; rw [PMF.pi_apply, PMF.pure_apply]; split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [PMF.pure_apply, hi])

private lemma sum_fin_two_bool (f : (Fin 2 → Bool) → ℝ) :
    ∑ x : Fin 2 → Bool, f x = ∑ a : Bool, ∑ b : Bool, f (fun i ↦ if i = 0 then a else b) :=
  (Fintype.sum_equiv ⟨fun x ↦ (x 0, x 1), fun ab i ↦ if i = 0 then ab.1 else ab.2,
    fun x ↦ by funext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    f (fun ab ↦ f (fun i ↦ if i = 0 then ab.1 else ab.2))
    fun x ↦ by congr 1; funext i; fin_cases i <;> rfl).trans (Fintype.sum_prod_type _)

/-- **Deterministic `Bool` sharpness and non-vacuity witness**: for `P = Dirac true` and
`Q = Uniform Bool`, `0 < klDiv P Q < ∞` with `(klDiv P Q).toReal = Real.log 2`, and
`A n = {fun _ ↦ true}` attains the exact Stein exponent `Real.log 2`. -/
theorem exists_stein_converse_sharp_bool_witness :
    ∃ (P Q : Measure Bool) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (A : ∀ n : ℕ, Set (Fin n → Bool)),
      (∀ n, MeasurableSet (A n)) ∧ 0 < klDiv P Q ∧ klDiv P Q ≠ ∞ ∧
        (klDiv P Q).toReal = Real.log 2 ∧
        Filter.limsup (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ P).real (A n)ᶜ)
          Filter.atTop = 0 ∧
        Filter.limsup
          (fun n : ℕ ↦ (-ENNReal.log ((Measure.pi fun _ : Fin n ↦ Q) (A n))) / (n : EReal))
          Filter.atTop = (klDiv P Q : EReal) ∧
        (∀ n : ℕ, (Measure.pi fun _ : Fin n ↦ Q).real (A n) =
          Real.exp (-(n : ℝ) * Real.log 2)) := by
  let P : Measure Bool := (PMF.pure true).toMeasure
  let Q : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let A : ∀ n : ℕ, Set (Fin n → Bool) := fun n ↦ {fun _ ↦ true}
  have hkl : klDiv P Q = ENNReal.ofReal (Real.log 2) := klDiv_pure_true_uniformBool
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP_compl (n : ℕ) : (Measure.pi fun _ : Fin n ↦ P).real (A n)ᶜ = 0 := by
    rw [show (Measure.pi fun _ : Fin n ↦ P) = Measure.dirac (fun _ ↦ true) by
        dsimp [P]; rw [← toMeasure_pmf_pi, pmf_pi_pure, PMF.toMeasure_pure],
      measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp
  have hQ_sing (n : ℕ) : (Measure.pi fun _ : Fin n ↦ Q) (A n) = (2⁻¹ : ℝ≥0∞) ^ n := by
    dsimp [A, Q]; rw [Measure.pi_singleton,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true), uniformBool_apply]; simp
  have hQ_real (n : ℕ) :
      (Measure.pi fun _ : Fin n ↦ Q).real (A n) = Real.exp (-(n : ℝ) * Real.log 2) := by
    rw [measureReal_def, hQ_sing n, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.log_inv]; congr 1; ring
  refine ⟨P, Q, inferInstance, inferInstance, A, fun _ ↦ measurableSet_singleton _,
    hkl ▸ ENNReal.ofReal_pos.mpr hlog2_pos, hkl ▸ ENNReal.ofReal_ne_top,
    by rw [hkl, ENNReal.toReal_ofReal hlog2_pos.le], by simp [hP_compl], ?_, hQ_real⟩
  rw [hkl, EReal.coe_ennreal_ofReal, max_eq_left hlog2_pos.le,
    ← limsup_const (f := (Filter.atTop : Filter ℕ)) (Real.log 2 : EReal)]
  refine limsup_congr (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
  rw [hQ_sing n, ENNReal.log_pow, ENNReal.log_inv, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_coe_eq_natCast n, ← EReal.coe_neg,
    ← EReal.coe_mul, ← EReal.coe_neg, ← EReal.coe_div, EReal.coe_eq_coe_iff]
  field_simp [((Nat.cast_pos (α := ℝ)).mpr hn1).ne']

/-- **Randomized `Bool` sharpness and non-vacuity witness**: (1) output-exponent tightness at
`Real.log 2` with Type-I error `1/4 < 1`, and (2) strictly interior 2-letter channel witness
verifying `klDiv_channelJointPMF_same_kernel` and `stein_randomized_converse_nonasymptotic`. -/
theorem exists_stein_randomized_converse_bool_witness :
    (∃ (P₀ Q₀ : PMF Bool) (K : ∀ n : ℕ, DiscreteChannel (Fin n → Bool) Bool)
      (E : ∀ _ : ℕ, Set Bool),
      (∀ n, MeasurableSet (E n)) ∧ 0 < klDiv P₀.toMeasure Q₀.toMeasure ∧
        klDiv P₀.toMeasure Q₀.toMeasure ≠ ∞ ∧
        (∀ n, (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P₀) (K n)).toMeasure.real (E n)ᶜ =
          1 / 4) ∧
        Filter.limsup (fun n : ℕ ↦ (-ENNReal.log
            ((channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q₀) (K n)).toMeasure (E n))) /
            (n : EReal)) Filter.atTop = (klDiv P₀.toMeasure Q₀.toMeasure : EReal)) ∧
    (∃ (P₁ Q₁ : PMF Bool) (K₂ : DiscreteChannel (Fin 2 → Bool) Bool)
      (A : Set ((Fin 2 → Bool) × Bool)),
      MeasurableSet A ∧ (∀ b : Bool, 0 < (P₁ b).toReal ∧ (P₁ b).toReal < 1) ∧
        (∀ b : Bool, 0 < (Q₁ b).toReal ∧ (Q₁ b).toReal < 1) ∧
        0 < klDiv P₁.toMeasure Q₁.toMeasure ∧ klDiv P₁.toMeasure Q₁.toMeasure ≠ ∞ ∧
        klDiv (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure
            (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ Q₁) K₂).toMeasure =
          2 * klDiv P₁.toMeasure Q₁.toMeasure ∧
        0 < (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure.real A ∧
        (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure.real A < 1 ∧
        0 < (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ Q₁) K₂).toMeasure.real A ∧
        (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure.real A *
          (-Real.log ((channelJointPMF (PMF.pi fun _ : Fin 2 ↦ Q₁) K₂).toMeasure.real A)) ≤
          2 * (klDiv P₁.toMeasure Q₁.toMeasure).toReal + Real.log 2) := by
  classical
  refine ⟨?_, ?_⟩
  · let P₀ : PMF Bool := PMF.pure true; let Q₀ : PMF Bool := PMF.uniformFintype Bool
    let K : ∀ n : ℕ, DiscreteChannel (Fin n → Bool) Bool := fun n x ↦
      if x = (fun _ ↦ true) then threeQuarterBoolPMF else PMF.pure false
    let E : ∀ _ : ℕ, Set Bool := fun _ ↦ {true}
    have hkl : klDiv P₀.toMeasure Q₀.toMeasure = ENNReal.ofReal (Real.log 2) :=
      klDiv_pure_true_uniformBool
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hP_compl (n : ℕ) :
        (channelOutputPMF (PMF.pi fun _ : Fin n ↦ P₀) (K n)).toMeasure.real (E n)ᶜ = 1 / 4 := by
      rw [show channelOutputPMF (PMF.pi fun _ : Fin n ↦ P₀) (K n) = threeQuarterBoolPMF by
          rw [pmf_pi_pure, channelOutputPMF_pure]; simp [K],
        measureReal_def, show (E n)ᶜ = {false} by ext b; cases b <;> simp [E],
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false),
        threeQuarterBoolPMF_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (Bool.false_ne_true h),
        ENNReal.toReal_ofReal (by norm_num)]
    have hQ_out (n : ℕ) : (channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q₀) (K n)).toMeasure (E n) =
        (2⁻¹ : ℝ≥0∞) ^ n * ENNReal.ofReal (3 / 4) := by
      rw [show E n = {true} from rfl,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
        channelOutputPMF_apply_fintype, Finset.sum_eq_single (fun _ : Fin n ↦ true)]
      · rw [PMF.pi_apply]; simp only [Q₀, uniformBool_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, K, ↓reduceIte, threeQuarterBoolPMF_apply]
      · intro x _ hx; simp [K, hx, PMF.pure_apply]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hereal : Tendsto (fun n : ℕ ↦ (-ENNReal.log
          ((channelOutputPMF (PMF.pi fun _ : Fin n ↦ Q₀) (K n)).toMeasure (E n))) / (n : EReal))
        atTop (𝓝 (klDiv P₀.toMeasure Q₀.toMeasure : EReal)) := by
      rw [hkl, EReal.coe_ennreal_ofReal, max_eq_left hlog2_pos.le]
      have hreal_tendsto : Tendsto (fun n : ℕ ↦ Real.log 2 - Real.log (3 / 4) / (n : ℝ))
          atTop (𝓝 (Real.log 2)) := by
        simpa using (tendsto_const_nhds (x := Real.log 2)).sub
          ((tendsto_const_nhds (x := Real.log (3 / 4))).div_atTop tendsto_natCast_atTop_atTop)
      refine (EReal.tendsto_coe.mpr hreal_tendsto).congr'
        (eventually_atTop.mpr ⟨1, fun n hn1 ↦ ?_⟩)
      dsimp only; rw [hQ_out n, ENNReal.log_mul_add, ENNReal.log_pow, ENNReal.log_inv,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.log_ofReal_of_pos (by norm_num),
        ENNReal.log_ofReal_of_pos (by norm_num), ← EReal.coe_coe_eq_natCast n, ← EReal.coe_neg,
        ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_neg, ← EReal.coe_div, EReal.coe_eq_coe_iff]
      field_simp [((Nat.cast_pos (α := ℝ)).mpr hn1).ne']; ring
    exact ⟨P₀, Q₀, K, E, fun _ ↦ measurableSet_singleton _,
      hkl ▸ ENNReal.ofReal_pos.mpr hlog2_pos, hkl ▸ ENNReal.ofReal_ne_top, hP_compl,
      hereal.limsup_eq⟩
  · let P₁ : PMF Bool := threeQuarterBoolPMF; let Q₁ : PMF Bool := PMF.uniformFintype Bool
    let K₂ : DiscreteChannel (Fin 2 → Bool) Bool := fun x ↦ if x 0 = true then P₁ else Q₁
    let A : Set ((Fin 2 → Bool) × Bool) := {p | p.2 = true}
    have hA : MeasurableSet A := measurable_snd (measurableSet_singleton true)
    let p₁ : unitInterval := ⟨(3 / 4 : ℝ), by norm_num, by norm_num⟩
    let q₁ : unitInterval := ⟨(2⁻¹ : ℝ), by norm_num, by norm_num⟩
    have hkl_eq : klDiv P₁.toMeasure Q₁.toMeasure = binaryKL p₁ q₁ := by
      rw [binaryKL_def, uniformBool_toMeasure_eq_bernoulli,
        bool_pmf_toMeasure_eq_bernoulli P₁ p₁ (by simp [P₁, threeQuarterBoolPMF_apply, p₁])
          (by dsimp [P₁]; rw [threeQuarterBoolPMF_apply]; congr 1; norm_num [p₁])]
    have hkl_fin : klDiv P₁.toMeasure Q₁.toMeasure ≠ ∞ :=
      hkl_eq ▸ binaryKL_ne_top_of_pos_of_lt_one p₁ (by norm_num [q₁]) (by norm_num [q₁])
    have hP_eval :
        (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure.real A = 11 / 16 := by
      rw [show A = Prod.snd ⁻¹' {true} from rfl, measureReal_def,
        ← toMeasure_channelOutputPMF_apply _ _ (measurableSet_singleton true),
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
        toReal_channelOutputPMF_apply, sum_fin_two_bool]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h034 : (0 : ℝ) ≤ 3 / 4 := (by norm_num); have h014 : (0 : ℝ) ≤ 1 / 4 := by norm_num
      simp only [PMF.pi_apply, Fin.prod_univ_two, ENNReal.toReal_mul, Fintype.sum_bool,
        ↓reduceIte, h10, K₂, Bool.false_eq_true, P₁, Q₁, threeQuarterBoolPMF_apply,
        uniformBool_apply, ENNReal.toReal_ofReal h034, ENNReal.toReal_ofReal h014,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    have hP_pos : 0 < (channelJointPMF (PMF.pi fun _ : Fin 2 ↦ P₁) K₂).toMeasure.real A :=
      hP_eval.symm ▸ by norm_num
    have hbound := stein_randomized_converse_nonasymptotic 2 P₁ Q₁ K₂ hkl_fin hA hP_pos
    exact ⟨P₁, Q₁, K₂, A, hA,
      by rintro (_ | _) <;> simp [P₁, threeQuarterBoolPMF_apply] <;> norm_num,
      fun _ ↦ by simp [Q₁]; norm_num,
      by rw [hkl_eq, pos_iff_ne_zero, ne_eq, binaryKL_eq_zero_iff]
         intro h; have hv := congrArg Subtype.val h; norm_num [p₁, q₁] at hv,
      hkl_fin, by simpa using klDiv_channelJointPMF_same_kernel 2 P₁ Q₁ K₂,
      hP_pos, hP_eval.symm ▸ by norm_num, hbound.1, by simpa using hbound.2⟩

end Witnesses

end Statistics
