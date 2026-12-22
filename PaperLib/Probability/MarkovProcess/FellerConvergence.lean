module

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.Semigroups.Defs

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import PaperLib.Analysis.OperatorSemigroup.CoreChernoff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Semigroups.Identity
import TauCeti.Topology.Algebra.Module.LinearPMap.GraphCore

/-!
# Ethier–Kurtz Feller Semigroup Generator-to-Finite-Dimensional Convergence

This module develops, under standard Lean axioms, the reusable Ethier–Kurtz semigroup
generator-to-finite-dimensional-distribution convergence criterion for approximating processes
taking values in general state spaces `E_N` mapped measurably to a compact metric Borel state
space `E`:

1. **Uniqueness of the real Laplace transform on bounded continuous functions**
   (`eq_of_laplace_eq_of_continuous_bounded`): equality of Laplace transforms at all `r > 0`
   implies equality of bounded continuous functions on `ℝ≥0`.
2. **Asymptotic equicontinuity compactness on `[0, ∞)`**
   (`exists_subseq_tendstoUniformlyOn_of_asympEquicontinuous`): a uniformly bounded sequence
   `φ : ℕ → ℝ≥0 → ℝ` that is asymptotically Lipschitz-equicontinuous on every `[0, T]` admits a
   subsequence converging uniformly on every `[0, T]` to a continuous bounded `ψ : ℝ≥0 → ℝ`.
3. **Semigroup chain and finite-dimensional expectation operators**
   (`semigroupChain`, `semigroupFidiExpect`): iterated action of a contraction semigroup `S` on
   `C(E, ℝ)` interleaved with pointwise multiplication by observables `h_i ∈ C(E, ℝ)`, and its
   expectation against an initial probability measure `ν₀`.
4. **Ethier–Kurtz generator-to-fidi convergence theorems**
   (`tendsto_fidi_of_dynkin_L1_approx`, `tendsto_fidi_of_dynkin_L1_approx_nonmonotone`,
   `tendsto_fidi_of_dynkin_L1_approx_process`, `tendsto_fidi_of_dynkin_pointwise_approx`):
   from initial-law convergence and core Dynkin martingale approximation (in integrated `L¹` or
   bounded pointwise `L¹`), all finite-dimensional expectations converge to
   `semigroupFidiExpect`.
5. **Positive and hypothesis-sharpness witnesses on `unitInterval`**
   (`exists_fellerConvergence_unitInterval_witness`,
   `exists_fellerConvergence_unitInterval_sharpness_witness`).

## Main declarations

* `ProbabilityTheory.eq_of_laplace_eq_of_continuous_bounded`
* `ProbabilityTheory.exists_subseq_tendstoUniformlyOn_of_asympEquicontinuous`
* `ProbabilityTheory.semigroupChain`, `ProbabilityTheory.semigroupChain_def`,
  `ProbabilityTheory.semigroupChain_nil`, `ProbabilityTheory.semigroupChain_cons`
* `ProbabilityTheory.semigroupFidiExpect`, `ProbabilityTheory.semigroupFidiExpect_def`,
  `ProbabilityTheory.semigroupFidiExpect_zero`, `ProbabilityTheory.semigroupFidiExpect_succ`
* `ProbabilityTheory.tendsto_fidi_of_dynkin_L1_approx`,
  `ProbabilityTheory.tendsto_fidi_of_dynkin_L1_approx_nonmonotone`,
  `ProbabilityTheory.tendsto_fidi_of_dynkin_L1_approx_process`,
  `ProbabilityTheory.tendsto_fidi_of_dynkin_pointwise_approx`
* `ProbabilityTheory.exists_fellerConvergence_unitInterval_witness`,
  `ProbabilityTheory.exists_fellerConvergence_unitInterval_sharpness_witness`

## References

* Siva Athreya, Frank den Hollander, Adrian Röllin, *The Moran model with random resampling
  rates*, arXiv:2402.01333 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set TopologicalSpace Topology TauCeti.Semigroups
open scoped BigOperators ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Real Laplace transform uniqueness on bounded continuous functions -/

section LaplaceUniqueness

/-- **Uniqueness of the real Laplace transform on bounded continuous functions**: if
`φ₁ φ₂ : ℝ≥0 → ℝ` are continuous and bounded and have equal Laplace transforms on `(0, ∞)` for
every `r > 0`, then `φ₁ = φ₂`. -/
theorem eq_of_laplace_eq_of_continuous_bounded {φ₁ φ₂ : ℝ≥0 → ℝ}
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    {B₁ B₂ : ℝ} (hφ₁_bdd : ∀ t, |φ₁ t| ≤ B₁) (hφ₂_bdd : ∀ t, |φ₂ t| ≤ B₂)
    (hlap : ∀ r : ℝ, 0 < r →
      (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * φ₁ t.toNNReal) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * φ₂ t.toNNReal) :
    φ₁ = φ₂ := by
  let f : ℝ → ℝ := fun t ↦ φ₁ t.toNNReal
  let g : ℝ → ℝ := fun t ↦ φ₂ t.toNNReal
  have hint : ∀ {φ : ℝ≥0 → ℝ} {B : ℝ}, Continuous φ → (∀ t, |φ t| ≤ B) →
      IntegrableOn (fun t ↦ Real.exp (-((1 : ℝ) * t)) * φ t.toNNReal) (Ioi 0) :=
    fun {φ B} hc hb ↦ by
      refine ((exp_neg_integrableOn_Ioi (0 : ℝ) one_pos).integrable.const_mul (max B 0)).mono'
        (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
          (hc.comp continuous_real_toNNReal)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul,
        mul_comm (Real.exp (-t)) _]
      exact mul_le_mul_of_nonneg_right ((hb _).trans (le_max_left B 0)) (Real.exp_pos (-t)).le
  have hEqOn : EqOn f g (Ioi 0) :=
    eq_of_laplace_eq_of_continuousOn (hφ₁_cont.comp continuous_real_toNNReal).continuousOn
      (hφ₂_cont.comp continuous_real_toNNReal).continuousOn (hint hφ₁_cont hφ₁_bdd)
      (hint hφ₂_cont hφ₂_bdd) fun s hs ↦ by
        simpa only [neg_mul] using hlap s (lt_of_lt_of_le one_pos hs)
  ext t
  rcases eq_or_ne t 0 with rfl | ht0
  · have hlim : ∀ {φ : ℝ≥0 → ℝ}, Continuous φ →
        Tendsto (fun s : ℝ ↦ φ s.toNNReal) (𝓝[>] 0) (𝓝 (φ 0)) := fun hc ↦ by
      simpa only [Function.comp_def, Real.toNNReal_zero] using
        ((hc.comp continuous_real_toNNReal).tendsto 0).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique (hlim hφ₁_cont) ((hlim hφ₂_cont).congr' ?_)
    exact Filter.mem_of_superset self_mem_nhdsWithin fun _ hs ↦ (hEqOn hs).symm
  · simpa only [f, g, Real.toNNReal_coe] using hEqOn (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht0))

end LaplaceUniqueness

/-! ### 2. Asymptotic equicontinuity compactness on `[0, ∞)` -/

section AsympEquicontinuity

private lemma exists_subseq_tendsto_rat_of_bdd {φ : ℕ → ℝ≥0 → ℝ} {B : ℝ}
    (hbdd : ∀ n t, |φ n t| ≤ B) :
    ∃ (θ : ℕ → ℕ) (L : ℚ → ℝ), StrictMono θ ∧
      ∀ q : ℚ, Tendsto (fun k ↦ φ (θ k) (q : ℝ).toNNReal) atTop (𝓝 (L q)) := by
  let hpi_cpt : IsCompact (Set.pi Set.univ fun _ : ℚ ↦ Icc (-B) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨L, -, θ, hθ_mono, hθ_tend⟩ := hpi_cpt.isSeqCompact
    (x := fun n (q : ℚ) ↦ φ n (q : ℝ).toNNReal)
    (fun n q _ ↦ abs_le.mp (hbdd n (q : ℝ).toNNReal))
  exact ⟨θ, L, hθ_mono, fun q ↦ (tendsto_pi_nhds.mp hθ_tend) q⟩

/-- **Asymptotic equicontinuity compactness on `[0, ∞)`**: if `φ : ℕ → ℝ≥0 → ℝ` is uniformly
bounded and asymptotically Lipschitz-equicontinuous on every compact interval `[0, T]`, then there
exist a strictly increasing subsequence `θ : ℕ → ℕ` and a continuous bounded function
`ψ : ℝ≥0 → ℝ` such that `φ (θ k) → ψ` uniformly on `[0, T]` for every `T : ℝ≥0`. -/
theorem exists_subseq_tendstoUniformlyOn_of_asympEquicontinuous
    {φ : ℕ → ℝ≥0 → ℝ} {B : ℝ} (hbdd : ∀ n t, |φ n t| ≤ B)
    (hequi : ∀ T : ℝ≥0, ∃ C ≥ 0, ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n, ∀ s ∈ Icc (0 : ℝ≥0) T, ∀ t ∈ Icc (0 : ℝ≥0) T,
        |φ n t - φ n s| ≤ C * |(t : ℝ) - s| + ε n) :
    ∃ (θ : ℕ → ℕ) (ψ : ℝ≥0 → ℝ),
      StrictMono θ ∧ Continuous ψ ∧ (∀ t, |ψ t| ≤ B) ∧
      ∀ T : ℝ≥0, TendstoUniformlyOn (fun k ↦ φ (θ k)) ψ atTop (Icc 0 T) := by
  obtain ⟨θ, L, hθ_mono, hL_tend⟩ := exists_subseq_tendsto_rat_of_bdd hbdd
  have hcauchy : ∀ T : ℝ≥0, ∀ δ > 0, ∃ K : ℕ, ∀ k₁ ≥ K, ∀ k₂ ≥ K,
      ∀ t ∈ Icc (0 : ℝ≥0) T, |φ (θ k₁) t - φ (θ k₂) t| < δ := by
    intro T δ hδ
    obtain ⟨C, hC0, ε, hε_tend, hε_lip⟩ := hequi (T + 1)
    let C₁ : ℝ := C + 1
    have hC₁ : 0 < C₁ := by linarith
    let m : ℕ := Nat.ceil (5 * C₁ * ((T : ℝ) + 1) / δ) + 1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hstep_lt : C * (1 / (m : ℝ)) < δ / 5 := by
      have hm_gt : 5 * C₁ * ((T : ℝ) + 1) / δ < (m : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by dsimp only [m]; push_cast; linarith)
      have h1 : 5 * C₁ * ((T : ℝ) + 1) < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm_gt
      have hC_le : C ≤ C₁ * ((T : ℝ) + 1) := by dsimp only [C₁]; nlinarith [T.coe_nonneg, hC0]
      rw [mul_one_div, div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 5)]; nlinarith
    let N_grid : ℕ := Nat.ceil ((T : ℝ) * (m : ℝ)) + 1
    have hgrid : ∀ t ∈ Icc (0 : ℝ≥0) T, ∃ j ∈ Finset.range N_grid,
        |(t : ℝ) - (((j : ℚ) / (m : ℚ) : ℚ) : ℝ)| ≤ 1 / (m : ℝ) ∧
        (((j : ℚ) / (m : ℚ) : ℚ) : ℝ).toNNReal ∈ Icc (0 : ℝ≥0) (T + 1) := by
      intro t ht
      let j : ℕ := Nat.floor ((t : ℝ) * (m : ℝ))
      have hj_le : (j : ℝ) ≤ (t : ℝ) * (m : ℝ) := Nat.floor_le (by positivity)
      have hlt_succ : (t : ℝ) * (m : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hj_lt : j < N_grid := (Nat.cast_lt (α := ℝ)).mp <| by
        have hTm := mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr ht.2) hm_pos.le
        have hceil : (T : ℝ) * (m : ℝ) ≤ Nat.ceil ((T : ℝ) * (m : ℝ)) := Nat.le_ceil _
        dsimp only [N_grid]; push_cast; linarith
      let q : ℚ := (j : ℚ) / (m : ℚ)
      have hq_nonneg : (0 : ℚ) ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hqR : (q : ℝ) = (j : ℝ) / (m : ℝ) := by push_cast [q]; rfl
      have hdiff : |(t : ℝ) - (q : ℝ)| ≤ 1 / (m : ℝ) := by
        calc |(t : ℝ) - (q : ℝ)|
            = |((t : ℝ) * (m : ℝ) - (j : ℝ)) / (m : ℝ)| := by
              rw [hqR, sub_div, mul_div_cancel_right₀ _ hm_pos.ne']
          _ = |(t : ℝ) * (m : ℝ) - (j : ℝ)| / (m : ℝ) := by rw [abs_div, abs_of_pos hm_pos]
          _ ≤ 1 / (m : ℝ) :=
              div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hm_pos.le
      refine ⟨j, Finset.mem_range.mpr hj_lt, by simpa [q] using hdiff, zero_le, ?_⟩
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal (q : ℝ) (by exact_mod_cast hq_nonneg), hqR,
        NNReal.coe_add, NNReal.coe_one]
      have hjt := (div_le_div_of_nonneg_right hj_le hm_pos.le).trans_eq
        (mul_div_cancel_right₀ (t : ℝ) hm_pos.ne')
      linarith [NNReal.coe_le_coe.mpr ht.2]
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp <|
      (hε_tend.comp hθ_mono.tendsto_atTop).eventually (gt_mem_nhds (by positivity : 0 < δ / 5))
    have hgrid_cauchy : ∀ j ∈ Finset.range N_grid, ∃ K_j : ℕ,
        ∀ k₁ ≥ K_j, ∀ k₂ ≥ K_j,
          |φ (θ k₁) (((j : ℚ) / (m : ℚ) : ℚ) : ℝ).toNNReal -
            φ (θ k₂) (((j : ℚ) / (m : ℚ) : ℚ) : ℝ).toNNReal| < δ / 5 := fun j _ ↦ by
      obtain ⟨K_j, hK_j⟩ := Metric.cauchySeq_iff.mp (hL_tend ((j : ℚ) / (m : ℚ))).cauchySeq
        (δ / 5) (by positivity)
      exact ⟨K_j, fun k₁ hk₁ k₂ hk₂ ↦ by simpa only [Real.dist_eq] using hK_j k₁ hk₁ k₂ hk₂⟩
    classical
    choose K_fn hK_fn using hgrid_cauchy
    let K : ℕ := max K₀ ((Finset.range N_grid).sup fun j ↦
      if hj : j ∈ Finset.range N_grid then K_fn j hj else 0)
    refine ⟨K, fun k₁ hk₁ k₂ hk₂ t ht ↦ ?_⟩
    obtain ⟨j, hj_mem, hj_diff, hj_icc⟩ := hgrid t ht
    let q : ℚ := (j : ℚ) / (m : ℚ)
    have hq_nonneg : (0 : ℚ) ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hqR : (((q : ℝ).toNNReal : ℝ)) = (q : ℝ) :=
      Real.coe_toNNReal _ (by exact_mod_cast hq_nonneg)
    have ht_icc : t ∈ Icc (0 : ℝ≥0) (T + 1) :=
      ⟨ht.1, ht.2.trans (le_add_of_nonneg_right zero_le_one)⟩
    have h1 : |φ (θ k₁) t - φ (θ k₁) (q : ℝ).toNNReal| ≤ C * |(t : ℝ) - (q : ℝ)| + ε (θ k₁) := by
      simpa only [hqR] using hε_lip (θ k₁) (q : ℝ).toNNReal hj_icc t ht_icc
    have h2 : |φ (θ k₂) (q : ℝ).toNNReal - φ (θ k₂) t| ≤ C * |(t : ℝ) - (q : ℝ)| + ε (θ k₂) := by
      rw [abs_sub_comm]; simpa only [hqR] using hε_lip (θ k₂) (q : ℝ).toNNReal hj_icc t ht_icc
    have hK_j_le : K_fn j hj_mem ≤ K := le_trans (by
      simpa only [hj_mem, dite_true] using Finset.le_sup
        (f := fun i ↦ if hi : i ∈ Finset.range N_grid then K_fn i hi else 0) hj_mem)
      (le_max_right _ _)
    have h3 : |φ (θ k₁) (q : ℝ).toNNReal - φ (θ k₂) (q : ℝ).toNNReal| < δ / 5 :=
      hK_fn j hj_mem k₁ (hK_j_le.trans hk₁) k₂ (hK_j_le.trans hk₂)
    have hε₁ : ε (θ k₁) < δ / 5 := hK₀ k₁ ((le_max_left _ _).trans hk₁)
    have hε₂ : ε (θ k₂) < δ / 5 := hK₀ k₂ ((le_max_left _ _).trans hk₂)
    have hC_step : C * |(t : ℝ) - (q : ℝ)| ≤ C * (1 / (m : ℝ)) :=
      mul_le_mul_of_nonneg_left (by simpa [q] using hj_diff) hC0
    linarith [abs_sub_le (φ (θ k₁) t) (φ (θ k₁) (q : ℝ).toNNReal) (φ (θ k₂) t),
      abs_sub_le (φ (θ k₁) (q : ℝ).toNNReal) (φ (θ k₂) (q : ℝ).toNNReal) (φ (θ k₂) t)]
  let ψ : ℝ≥0 → ℝ := fun t ↦ limUnder atTop (fun k ↦ φ (θ k) t)
  have hψ_pt : ∀ t : ℝ≥0, Tendsto (fun k ↦ φ (θ k) t) atTop (𝓝 (ψ t)) := fun t ↦ by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr ?_)
    intro δ hδ; obtain ⟨K, hK⟩ := hcauchy t δ hδ
    exact ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ by
      simpa only [Real.dist_eq] using hK k₁ hk₁ k₂ hk₂ t ⟨zero_le, le_rfl⟩⟩
  have hψ_unif : ∀ T : ℝ≥0, TendstoUniformlyOn (fun k ↦ φ (θ k)) ψ atTop (Icc 0 T) := fun T ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨K, hK⟩ := hcauchy T (δ / 2) (half_pos hδ)
    filter_upwards [eventually_ge_atTop K] with k hk t ht
    rw [Real.dist_eq, abs_sub_comm]
    refine (le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub (hψ_pt t))) ?_).trans_lt (half_lt_self hδ)
    filter_upwards [eventually_ge_atTop K] with k₂ hk₂; exact (hK k hk k₂ hk₂ t ht).le
  have hψ_cont : Continuous ψ := by
    rw [Metric.continuous_iff]; intro t₀ δ hδ
    obtain ⟨C, hC0, ε, hε_tend, hε_lip⟩ := hequi (t₀ + 1)
    let η : ℝ := min 1 ((δ / 3) / (C + 1))
    refine ⟨η, lt_min one_pos (div_pos (by positivity) (by linarith)), fun t ht ↦ ?_⟩
    have hdist : |(t : ℝ) - (t₀ : ℝ)| < η := by simpa only [NNReal.dist_eq, Real.dist_eq] using ht
    have ht_icc : t ∈ Icc (0 : ℝ≥0) (t₀ + 1) := ⟨zero_le, by
      rw [← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_one]
      linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).2]⟩
    have ht₀_icc : t₀ ∈ Icc (0 : ℝ≥0) (t₀ + 1) := ⟨zero_le, le_add_of_nonneg_right zero_le_one⟩
    have hψ_lip : |ψ t - ψ t₀| ≤ C * |(t : ℝ) - (t₀ : ℝ)| := by
      simpa only [add_zero] using le_of_tendsto_of_tendsto
        (continuous_abs.continuousAt.tendsto.comp ((hψ_pt t).sub (hψ_pt t₀)))
        (tendsto_const_nhds.add (hε_tend.comp hθ_mono.tendsto_atTop))
        (Eventually.of_forall fun k ↦ hε_lip (θ k) t₀ ht₀_icc t ht_icc)
    have hC_lt : C * |(t : ℝ) - (t₀ : ℝ)| < δ := calc
      C * |(t : ℝ) - (t₀ : ℝ)| ≤ (C + 1) * |(t : ℝ) - (t₀ : ℝ)| :=
        mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (C + 1) * ((δ / 3) / (C + 1)) :=
        mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) (by linarith)
      _ = δ / 3 := mul_div_cancel₀ _ (by linarith)
      _ < δ := by linarith
    simpa only [Real.dist_eq] using hψ_lip.trans_lt hC_lt
  have hψ_bdd : ∀ t, |ψ t| ≤ B := fun t ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hψ_pt t))
      (Eventually.of_forall fun k ↦ hbdd (θ k) t)
  exact ⟨θ, ψ, hθ_mono, hψ_cont, hψ_bdd, hψ_unif⟩

end AsympEquicontinuity

/-! ### 3. Semigroup chain and finite-dimensional expectation operators -/

section SemigroupFidi

variable {E : Type*} [TopologicalSpace E] [CompactSpace E]

/-- **Iterated contraction-semigroup chain** on `C(E, ℝ)`: given a list of pairs `(δ_k, f_k)` in
`ℝ≥0 × C(E, ℝ)`, `semigroupChain S` folds right from the constant observable `1 : C(E, ℝ)` by
alternating multiplication by `f_k` with action of `S δ_k`. -/
noncomputable def semigroupChain (S : ContractionSemigroup C(E, ℝ)) :
    List (ℝ≥0 × C(E, ℝ)) → C(E, ℝ)
  | [] => 1
  | (δ, f) :: xs => S δ (f * semigroupChain S xs)

theorem semigroupChain_def (S : ContractionSemigroup C(E, ℝ)) :
    semigroupChain S = fun xs ↦ List.foldr (fun p acc ↦ S p.1 (p.2 * acc)) 1 xs := by
  funext xs; induction xs with
  | nil => rfl
  | cons p xs ih => exact congrArg (fun g ↦ S p.1 (p.2 * g)) ih

@[simp]
theorem semigroupChain_nil (S : ContractionSemigroup C(E, ℝ)) : semigroupChain S [] = 1 := by rfl

@[simp]
theorem semigroupChain_cons (S : ContractionSemigroup C(E, ℝ)) (δ : ℝ≥0) (f : C(E, ℝ))
    (xs : List (ℝ≥0 × C(E, ℝ))) :
    semigroupChain S ((δ, f) :: xs) = S δ (f * semigroupChain S xs) := by rfl

private lemma semigroupChain_append_pair (S : ContractionSemigroup C(E, ℝ))
    (init : List (ℝ≥0 × C(E, ℝ))) (δ₁ δ₂ : ℝ≥0) (f₁ f₂ : C(E, ℝ)) :
    semigroupChain S (init ++ [(δ₁, f₁), (δ₂, f₂)]) =
      semigroupChain S (init ++ [(δ₁, f₁ * S δ₂ f₂)]) := by
  induction init with
  | nil => simp
  | cons p rest ih => rcases p with ⟨a, g⟩; simp [ih]

end SemigroupFidi

section SemigroupFidiMeasure

variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E]

/-- **Semigroup finite-dimensional expectation**: for an `m`-tuple of times `t : Fin m → ℝ≥0` and
observables `h : Fin m → C(E, ℝ)`, `semigroupFidiExpect S ν₀ m t h` evaluates the initial-law
expectation under `ν₀` of the iterated contraction-semigroup chain along the time increments
`t 0, t 1 - t 0, ..., t (m - 1) - t (m - 2)`. -/
noncomputable def semigroupFidiExpect (S : ContractionSemigroup C(E, ℝ))
    (ν₀ : ProbabilityMeasure E) : (m : ℕ) → (Fin m → ℝ≥0) → (Fin m → C(E, ℝ)) → ℝ
  | 0, _, _ => 1
  | m + 1, t, h =>
    ∫ x, semigroupChain S ((t 0, h 0) ::
      List.ofFn fun i : Fin m ↦ (t i.succ - t i.castSucc, h i.succ)) x ∂(ν₀ : Measure E)

theorem semigroupFidiExpect_def (S : ContractionSemigroup C(E, ℝ))
    (ν₀ : ProbabilityMeasure E) (m : ℕ) (t : Fin m → ℝ≥0) (h : Fin m → C(E, ℝ)) :
    semigroupFidiExpect S ν₀ m t h =
      ∫ x, semigroupChain S (match m, t, h with
        | 0, _, _ => []
        | m + 1, t, h => (t 0, h 0) ::
            List.ofFn fun i : Fin m ↦ (t i.succ - t i.castSucc, h i.succ)) x
        ∂(ν₀ : Measure E) := by
  cases m with
  | zero => simp [semigroupFidiExpect]
  | succ m => rfl

@[simp]
theorem semigroupFidiExpect_zero (S : ContractionSemigroup C(E, ℝ))
    (ν₀ : ProbabilityMeasure E) (t : Fin 0 → ℝ≥0) (h : Fin 0 → C(E, ℝ)) :
    semigroupFidiExpect S ν₀ 0 t h = 1 := by rfl

@[simp]
theorem semigroupFidiExpect_succ (S : ContractionSemigroup C(E, ℝ))
    (ν₀ : ProbabilityMeasure E) (m : ℕ) (t : Fin (m + 1) → ℝ≥0) (h : Fin (m + 1) → C(E, ℝ)) :
    semigroupFidiExpect S ν₀ (m + 1) t h =
      ∫ x, S (t 0) (h 0 * semigroupChain S
        (List.ofFn fun i : Fin m ↦ (t i.succ - t i.castSucc, h i.succ))) x ∂(ν₀ : Measure E) := by
  rfl

end SemigroupFidiMeasure

/-! ### 4. Ethier–Kurtz generator-to-fidi convergence theorems -/

section EthierKurtzHelpers

private lemma exists_countable_core_seq {E : Type*} [MetricSpace E] [CompactSpace E]
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D) :
    ∃ (ψ : ℕ → C(E, ℝ)) (hψ : ∀ l, ψ l ∈ D),
      Dense (Set.range ψ) ∧
      ∀ x : S.toStronglyContinuousSemigroup.generator.domain, ∃ idx : ℕ → ℕ,
        Tendsto (fun n ↦ ψ (idx n)) atTop (𝓝 (x : C(E, ℝ))) ∧
        Tendsto (fun n ↦ S.toStronglyContinuousSemigroup.generator
          ⟨ψ (idx n), hcore.le_domain (hψ (idx n))⟩) atTop
          (𝓝 (S.toStronglyContinuousSemigroup.generator x)) := by
  let A := S.toStronglyContinuousSemigroup.generator
  let q : ℕ → (A.domRestrict D).graph := denseSeq (A.domRestrict D).graph
  let p : ℕ → C(E, ℝ) × C(E, ℝ) := fun l ↦ (q l : C(E, ℝ) × C(E, ℝ))
  have hp_pair : ∀ l, ∃ hl : (p l).1 ∈ D,
      (p l).2 = A ⟨(p l).1, hcore.le_domain hl⟩ := fun l ↦ by
    obtain ⟨u, hu⟩ := (A.domRestrict D).mem_graph_iff'.mp (q l).property
    have h1 : (p l).1 = (u : C(E, ℝ)) := congrArg Prod.fst hu.symm
    have h2 : (p l).2 = A.domRestrict D u := congrArg Prod.snd hu.symm
    refine ⟨h1 ▸ u.property.1, ?_⟩
    rw [h2, LinearPMap.domRestrict_apply (x := u) (y := ⟨u, u.property.2⟩) rfl]
    exact congrArg A (Subtype.ext h1.symm)
  choose hψ hp_snd using hp_pair
  have hG₀_sub_p : ((A.domRestrict D).graph : Set (C(E, ℝ) × C(E, ℝ))) ⊆
      closure (Set.range p) := fun y hy ↦ by
    have hcl : (⟨y, hy⟩ : (A.domRestrict D).graph) ∈ closure (Set.range q) :=
      denseRange_denseSeq (A.domRestrict D).graph ⟨y, hy⟩
    have himg := image_closure_subset_closure_image continuous_subtypeVal
      (mem_image_of_mem Subtype.val hcl)
    rwa [← Set.range_comp] at himg
  have hA_sub_p : (A.graph : Set (C(E, ℝ) × C(E, ℝ))) ⊆ closure (Set.range p) :=
    hcore.graph_subset_of_isClosed isClosed_closure hG₀_sub_p
  refine ⟨fun l ↦ (p l).1, hψ, ?_, fun x ↦ ?_⟩
  · have hdom_sub : (S.toStronglyContinuousSemigroup.domain : Set C(E, ℝ)) ⊆
        closure (Set.range fun l ↦ (p l).1) := fun v hv ↦ by
      have hv_A : v ∈ A.domain := by rwa [S.toStronglyContinuousSemigroup.generator_domain]
      have hmem : (v, A ⟨v, hv_A⟩) ∈ closure (Set.range p) := hA_sub_p (A.mem_graph ⟨v, hv_A⟩)
      have hfst : v ∈ closure (Prod.fst '' Set.range p) :=
        image_closure_subset_closure_image continuous_fst
          (mem_image_of_mem Prod.fst hmem)
      rwa [← Set.range_comp] at hfst
    exact fun F ↦ closure_minimal hdom_sub isClosed_closure
      (S.toStronglyContinuousSemigroup.dense_domain F)
  · obtain ⟨q_seq, hq_mem, hq_lim⟩ := mem_closure_iff_seq_limit.mp (hA_sub_p (A.mem_graph x))
    choose idx hidx using fun n ↦ hq_mem n
    refine ⟨idx, (continuous_fst.continuousAt.tendsto.comp hq_lim).congr
      (fun n ↦ congrArg Prod.fst (hidx n).symm), ?_⟩
    refine (continuous_snd.continuousAt.tendsto.comp hq_lim).congr fun n ↦ ?_
    change (q_seq n).2 = _; rw [← hidx n, hp_snd (idx n)]

private lemma exists_diag_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (hhered : ∀ α (θ τ : ℕ → ℕ), StrictMono τ → P α θ → P α (θ ∘ τ))
    (hshift : ∀ α d (θ : ℕ → ℕ), P α (fun k ↦ θ (k + d)) → P α θ)
    (hextract : ∀ α (θ : ℕ → ℕ), StrictMono θ → ∃ τ : ℕ → ℕ, StrictMono τ ∧ P α (θ ∘ τ))
    {ns₀ : ℕ → ℕ} (hns₀ : StrictMono ns₀) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∀ α, P α (ns₀ ∘ θ) := by
  have hstep : ∀ (α : ℕ) (f : {g : ℕ → ℕ // StrictMono g}),
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P α (ns₀ ∘ f.val ∘ τ) := fun α f ↦
    hextract α (ns₀ ∘ f.val) (hns₀.comp f.property)
  classical
  choose τ_fn hτ_mono hτ_P using hstep
  let chain : ℕ → {g : ℕ → ℕ // StrictMono g} :=
    Nat.rec ⟨id, strictMono_id⟩ fun α f ↦ ⟨f.val ∘ τ_fn α f, f.property.comp (hτ_mono α f)⟩
  let suffix : ℕ → ℕ → ℕ → ℕ := fun α ↦
    Nat.rec id fun d s ↦ s ∘ τ_fn (α + 1 + d) (chain (α + 1 + d))
  have hsuffix_mono : ∀ α d, StrictMono (suffix α d) := fun α d ↦ by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hτ_mono _ _)
  have hchain_eq : ∀ α d, (chain (α + 1 + d)).val = (chain (α + 1)).val ∘ suffix α d := fun α d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      change (chain (α + 1 + d)).val ∘ τ_fn (α + 1 + d) (chain (α + 1 + d)) = _; rw [ih]; rfl
  let θ : ℕ → ℕ := fun k ↦ (chain (k + 1)).val k
  have hθ_mono : StrictMono θ := strictMono_nat_of_lt_succ fun k ↦
    (chain (k + 1)).property (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((hτ_mono (k + 1) (chain (k + 1))).id_le (k + 1)))
  refine ⟨θ, hθ_mono, fun α ↦ ?_⟩
  let tail : ℕ → ℕ := fun k ↦ suffix α k (k + α)
  have htail_mono : StrictMono tail := strictMono_nat_of_lt_succ fun k ↦
    hsuffix_mono α k (lt_of_lt_of_le (by omega : k + α < k + 1 + α)
      ((hτ_mono (α + 1 + k) (chain (α + 1 + k))).id_le (k + 1 + α)))
  have hP_tail : P α ((ns₀ ∘ (chain (α + 1)).val) ∘ tail) :=
    hhered α _ tail htail_mono (hτ_P α (chain α))
  have htail_eq : ((ns₀ ∘ (chain (α + 1)).val) ∘ tail) = fun k ↦ (ns₀ ∘ θ) (k + α) := by
    funext k; dsimp only [Function.comp_apply, tail, θ]
    have hch := congrFun (hchain_eq α k) (k + α)
    rw [← show k + α + 1 = α + 1 + k by omega] at hch
    exact congrArg ns₀ hch.symm
  rw [htail_eq] at hP_tail
  exact hshift α α (ns₀ ∘ θ) hP_tail

private lemma laplace_eq_of_integral_ode {E : Type*} [TopologicalSpace E] [CompactSpace E]
    (S : ContractionSemigroup C(E, ℝ)) (L₀ : C(E, ℝ) →L[ℝ] ℝ)
    (Φ : C(E, ℝ) → ℝ≥0 → ℝ) {B : ℝ}
    (hΦ_cont : ∀ F, Continuous (Φ F))
    (hΦ_bdd : ∀ F u, |Φ F u| ≤ B * ‖F‖)
    (hΦ_add : ∀ F₁ F₂ u, Φ (F₁ + F₂) u = Φ F₁ u + Φ F₂ u)
    (hΦ_smul : ∀ (c : ℝ) F u, Φ (c • F) u = c * Φ F u)
    (hode : ∀ x : S.toStronglyContinuousSemigroup.generator.domain, ∀ u : ℝ≥0,
      Φ (x : C(E, ℝ)) u - L₀ (x : C(E, ℝ)) =
        ∫ v in (0 : ℝ)..(u : ℝ),
          Φ (S.toStronglyContinuousSemigroup.generator x) v.toNNReal) :
    ∀ (F : C(E, ℝ)) (u : ℝ≥0), Φ F u = L₀ (S u F) := by
  intro F
  let φ₁ : ℝ≥0 → ℝ := Φ F
  let φ₂ : ℝ≥0 → ℝ := fun u ↦ L₀ (S u F)
  have hφ₂_cont : Continuous φ₂ := by
    have hreal := S.toStronglyContinuousSemigroup.continuous_realOperator_apply F
    refine L₀.continuous.comp ?_
    simpa only [Function.comp_def, StronglyContinuousSemigroup.realOperator_coe,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply] using
      hreal.comp NNReal.continuous_coe
  have hφ₂_bdd : ∀ u, |φ₂ u| ≤ ‖L₀‖ * ‖F‖ := fun u ↦ calc
    |L₀ (S u F)| = ‖L₀ (S u F)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L₀‖ * (‖S u‖ * ‖F‖) :=
        (L₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((S u).le_opNorm F) (norm_nonneg L₀))
    _ ≤ ‖L₀‖ * (1 * ‖F‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (S.contracting u) (norm_nonneg F)) (norm_nonneg L₀)
    _ = ‖L₀‖ * ‖F‖ := by ring
  suffices φ₁ = φ₂ from fun u ↦ congrFun this u
  refine eq_of_laplace_eq_of_continuous_bounded (hΦ_cont F) hφ₂_cont
    (hΦ_bdd F) hφ₂_bdd fun r hr ↦ ?_
  let x : C(E, ℝ) := S.resolvent r hr F
  have hx_dom : x ∈ S.toStronglyContinuousSemigroup.generator.domain := by
    rw [S.toStronglyContinuousSemigroup.generator_domain]; exact S.resolvent_mem_domain r hr F
  let Ax : C(E, ℝ) := S.toStronglyContinuousSemigroup.generator ⟨x, hx_dom⟩
  have hΦ_decomp : ∀ u : ℝ≥0, Φ F u = r * Φ x u - Φ Ax u := fun u ↦ by
    have hF_eq : F = r • x + (-1 : ℝ) • Ax := by
      rw [← S.resolventRightInv r hr F, sub_eq_add_neg, neg_one_smul]
    rw [hF_eq, hΦ_add, hΦ_smul, hΦ_smul]; ring
  let gAx : ℝ → ℝ := fun v ↦ Φ Ax v.toNNReal
  have hgAx_cont : Continuous gAx := (hΦ_cont Ax).comp continuous_real_toNNReal
  let G : ℝ → ℝ := fun t ↦ L₀ x + ∫ v in (0 : ℝ)..t, gAx v
  have hG_eq : ∀ t : ℝ, 0 ≤ t → G t = Φ x t.toNNReal := fun t ht ↦ by
    have h1 := hode ⟨x, hx_dom⟩ t.toNNReal
    rw [Real.coe_toNNReal t ht] at h1; dsimp only [G, gAx]; linarith
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (gAx t) t := fun t ↦
    ((intervalIntegral.integral_hasStrictDerivAt_right (hgAx_cont.intervalIntegrable 0 t)
      hgAx_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hgAx_cont.continuousAt).hasDerivAt).const_add (L₀ x)
  let H : ℝ → ℝ := fun t ↦ Real.exp (-r * t) * G t
  have hH_cont : Continuous H :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_const.add (intervalIntegral.continuous_primitive
        (fun a b ↦ hgAx_cont.intervalIntegrable a b) 0))
  have hH_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt H (-(Real.exp (-r * t) * Φ F t.toNNReal)) t := fun t ht ↦ by
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-r * s)) (Real.exp (-r * t) * (-r)) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-r)).exp
    refine (hexp_d.mul (hG_deriv t)).congr_deriv ?_
    rw [hG_eq t (le_of_lt ht), hΦ_decomp t.toNNReal]; dsimp only [gAx]; ring
  have hf'_int : IntegrableOn (fun t ↦ -(Real.exp (-r * t) * Φ F t.toNNReal)) (Ioi 0) := by
    refine Integrable.neg (((exp_neg_integrableOn_Ioi (0 : ℝ) hr).integrable.const_mul
      (B * ‖F‖)).mono' (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        ((hΦ_cont F).comp continuous_real_toNNReal)).aestronglyMeasurable) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (-r * t)) _]
    exact mul_le_mul_of_nonneg_right (hΦ_bdd F t.toNNReal) (Real.exp_pos _).le
  have hH_tend : Tendsto H atTop (𝓝 0) := by
    have hexp_tend : Tendsto (fun t : ℝ ↦ (B * ‖x‖) * Real.exp (-r * t)) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def, neg_mul, id_eq] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (Tendsto.const_mul_atTop hr tendsto_id)).const_mul (B * ‖x‖)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp_tend)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), hG_eq t ht,
      mul_comm (Real.exp (-r * t)) _]
    exact mul_le_mul_of_nonneg_right (hΦ_bdd x t.toNNReal) (Real.exp_pos _).le
  have hLHS : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * φ₁ t.toNNReal) = L₀ x := by
    have hint := integral_Ioi_of_hasDerivAt_of_tendsto
      hH_cont.continuousAt.continuousWithinAt hH_deriv hf'_int hH_tend
    rw [integral_neg, show H 0 = L₀ x by simp [H, G], zero_sub, neg_inj] at hint; exact hint
  have hRHS : (∫ t in Ioi (0 : ℝ), Real.exp (-r * t) * φ₂ t.toNNReal) = L₀ x := by
    have hcomm := (L₀.integral_comp_comm <|
      S.toStronglyContinuousSemigroup.integrableOn_resolvent_integrand
        S.hasGrowthBound r (by simpa using hr) F).symm
    rw [← S.resolvent_apply r hr F] at hcomm
    refine (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_).trans hcomm.symm
    simp only [φ₂, map_smul, smul_eq_mul, neg_mul, StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
  exact hLHS.trans hRHS.symm

private lemma intervalIntegrable_of_bdd_uIoc {f : ℝ → ℝ} {a b : ℝ} (C : ℝ)
    (hm : StronglyMeasurable f) (hb : ∀ v ∈ uIoc a b, |f v| ≤ C) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  refine (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  simpa only [Real.norm_eq_abs] using hb v hv

private lemma integrable_mul_of_bdd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z G : Ω → ℝ} {B_Z : ℝ} (hZ_m : Measurable Z) (hZ_b : ∀ ω, |Z ω| ≤ B_Z)
    (hG : Integrable G P) : Integrable (fun ω ↦ Z ω * G ω) P :=
  hG.bdd_mul hZ_m.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_b ω)

private lemma abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z G : Ω → ℝ} {B_Z M : ℝ} (hB_Z : 0 ≤ B_Z) (hZ_m : Measurable Z) (hZ_b : ∀ ω, |Z ω| ≤ B_Z)
    (hG : Integrable G P) (hGM : (∫ ω, |G ω| ∂P) ≤ M) :
    |∫ ω, Z ω * G ω ∂P| ≤ B_Z * M := by
  have hint := integrable_mul_of_bdd hZ_m hZ_b hG
  calc |∫ ω, Z ω * G ω ∂P|
      ≤ ∫ ω, ‖Z ω * G ω‖ ∂P := (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)
    _ ≤ ∫ ω, B_Z * |G ω| ∂P := integral_mono hint.norm (hG.norm.const_mul B_Z) fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hZ_b ω) (abs_nonneg _)
    _ = B_Z * ∫ ω, |G ω| ∂P := integral_const_mul B_Z _
    _ ≤ B_Z * M := mul_le_mul_of_nonneg_left hGM hB_Z

private lemma fubini_interval_dynkin_approx {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {B_Z : ℝ} (hB_Z : 0 ≤ B_Z)
    (hZ_m : Measurable Z) (hZ_b : ∀ ω, |Z ω| ≤ B_Z) {T : ℝ≥0} {G : ℝ≥0 → Ω → ℝ} {M_g : ℝ}
    (hG_m : Measurable (fun p : ℝ≥0 × Ω ↦ G p.1 p.2))
    (hG_int : ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (G u) P)
    (hG_bdd : ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |G u ω| ∂P) ≤ M_g)
    {s₁ s₂ : ℝ≥0} (hs₁₂ : s₁ ≤ s₂) (hs₂T : s₂ ≤ T) :
    Integrable (fun ω ↦ Z ω * ∫ v in (s₁ : ℝ)..(s₂ : ℝ), G v.toNNReal ω) P ∧
      (∫ ω, Z ω * (∫ v in (s₁ : ℝ)..(s₂ : ℝ), G v.toNNReal ω) ∂P) =
        ∫ v in (s₁ : ℝ)..(s₂ : ℝ), (∫ ω, Z ω * G v.toNNReal ω ∂P) := by
  let μ₁ := volume.restrict (Ioc (s₁ : ℝ) (s₂ : ℝ))
  let K : ℝ × Ω → ℝ := fun p ↦ Z p.2 * G p.1.toNNReal p.2
  have hK_m : Measurable K := (hZ_m.comp measurable_snd).mul
    (hG_m.comp ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have hv_icc : ∀ v ∈ Ioc (s₁ : ℝ) (s₂ : ℝ), v.toNNReal ∈ Icc (0 : ℝ≥0) T := fun v hv ↦
    ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans (NNReal.coe_le_coe.mpr hs₂T))⟩
  have hK_int : Integrable K (μ₁.prod P) := by
    rw [integrable_prod_iff hK_m.aestronglyMeasurable]
    refine ⟨?_, (integrableOn_const (C := B_Z * max M_g 0) (hs := measure_Ioc_lt_top.ne)).mono'
      hK_m.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact integrable_mul_of_bdd hZ_m hZ_b (hG_int v.toNNReal (hv_icc v hv))
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have hint_v := (integrable_mul_of_bdd hZ_m hZ_b (hG_int v.toNNReal (hv_icc v hv))).norm
      calc (∫ ω, ‖K (v, ω)‖ ∂P)
          ≤ ∫ ω, B_Z * |G v.toNNReal ω| ∂P :=
            integral_mono hint_v ((hG_int v.toNNReal (hv_icc v hv)).norm.const_mul B_Z) fun ω ↦ by
              dsimp only [K]; rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hZ_b ω) (abs_nonneg _)
        _ = B_Z * ∫ ω, |G v.toNNReal ω| ∂P := integral_const_mul B_Z _
        _ ≤ B_Z * max M_g 0 := mul_le_mul_of_nonneg_left
            ((hG_bdd v.toNNReal (hv_icc v hv)).trans (le_max_left _ _)) hB_Z
  have hK_swap : Integrable (K ∘ Prod.swap) (P.prod μ₁) := hK_int.swap
  have hω_eq : ∀ ω, Z ω * (∫ v in (s₁ : ℝ)..(s₂ : ℝ), G v.toNNReal ω) = ∫ v, K (v, ω) ∂μ₁ :=
    fun ω ↦ by rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs₁₂)]
  refine ⟨hK_swap.integral_prod_left.congr (Eventually.of_forall fun ω ↦ (hω_eq ω).symm), ?_⟩
  calc (∫ ω, Z ω * (∫ v in (s₁ : ℝ)..(s₂ : ℝ), G v.toNNReal ω) ∂P)
      = ∫ ω, (∫ v, K (v, ω) ∂μ₁) ∂P := integral_congr_ae (Eventually.of_forall hω_eq)
    _ = ∫ z, (K ∘ Prod.swap) z ∂(P.prod μ₁) := (integral_prod _ hK_swap).symm
    _ = ∫ z, K z ∂(μ₁.prod P) := integral_prod_swap K
    _ = ∫ v, (∫ ω, K (v, ω) ∂P) ∂μ₁ := integral_prod K hK_int
    _ = ∫ v in (s₁ : ℝ)..(s₂ : ℝ), (∫ ω, Z ω * G v.toNNReal ω ∂P) :=
        (intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hs₁₂)).symm

private lemma integral_abs_sub_le_max_add_norm {Ω E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : Ω → ℝ} {ηX : Ω → E} {g : C(E, ℝ)} {M_g : ℝ}
    (hη : Measurable ηX) (hG_int : Integrable G P) (hG_bdd : (∫ ω, |G ω| ∂P) ≤ M_g) :
    (∫ ω, |G ω - g (ηX ω)| ∂P) ≤ max M_g 0 + ‖g‖ := by
  have hint_g : Integrable (fun ω ↦ g (ηX ω)) P :=
    Integrable.of_bound (g.continuous.measurable.comp hη).aestronglyMeasurable ‖g‖
      (Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
  have hnorm_G : Integrable (fun ω ↦ |G ω|) P := by simpa only [Real.norm_eq_abs] using hG_int.norm
  calc (∫ ω, |G ω - g (ηX ω)| ∂P)
      ≤ ∫ ω, (|G ω| + ‖g‖) ∂P := integral_mono (hG_int.sub hint_g).norm
        (hnorm_G.add (integrable_const ‖g‖)) fun ω ↦ (abs_sub _ _).trans
          (add_le_add_right ((Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)) _)
    _ = (∫ ω, |G ω| ∂P) + ‖g‖ := by rw [integral_add hnorm_G (integrable_const ‖g‖)]; simp
    _ ≤ max M_g 0 + ‖g‖ := add_le_add_left (hG_bdd.trans (le_max_left _ _)) _

private lemma tendsto_step_of_dynkin_L1_approx
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → E)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (hdynkin : ∀ (ψ : C(E, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |g_N N (Y N u.toNNReal ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u.toNNReal ω))| ∂P N) atTop (𝓝 0) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    {k_Z : ℕ} {r_Z : Fin k_Z → ℝ≥0} {f_Z : Fin k_Z → C(E, ℝ)} {s : ℝ≥0}
    (hr_le : ∀ i, r_Z i ≤ s) {I₀ : C(E, ℝ) → ℝ}
    (hI₀ : ∀ F : C(E, ℝ), Tendsto
      (fun N ↦ ∫ ω, (∏ i, f_Z i (η N (Y N (r_Z i) ω))) * F (η N (Y N s ω)) ∂P N)
      atTop (𝓝 (I₀ F)))
    (u₀ : ℝ≥0) (F₀ : C(E, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, f_Z i (η N (Y N (r_Z i) ω))) *
      F₀ (η N (Y N (s + u₀) ω)) ∂P N) atTop (𝓝 (I₀ (S u₀ F₀))) := by
  let Z : ∀ N, Ω N → ℝ := fun N ω ↦ ∏ i, f_Z i (η N (Y N (r_Z i) ω))
  let B_Z : ℝ := ∏ i, ‖f_Z i‖
  have hB_Z : 0 ≤ B_Z := Finset.prod_nonneg fun i _ ↦ norm_nonneg _
  have hη_t : ∀ N t, Measurable (fun ω ↦ η N (Y N t ω)) := fun N t ↦
    (hη_meas N).comp (measurable_const.prodMk measurable_id)
  have hZ_m : ∀ N, Measurable (Z N) := fun N ↦
    Finset.measurable_prod _ fun i _ ↦ (f_Z i).continuous.measurable.comp (hη_t N (r_Z i))
  have hZ_b : ∀ N ω, |Z N ω| ≤ B_Z := fun N ω ↦ by
    dsimp only [Z, B_Z]; rw [Finset.abs_prod]
    gcongr with i; exact (Real.norm_eq_abs _).symm.trans_le ((f_Z i).norm_coe_le_norm _)
  let φ : ℕ → C(E, ℝ) → ℝ≥0 → ℝ := fun N F u ↦ ∫ ω, Z N ω * F (η N (Y N (s + u) ω)) ∂P N
  have hF_int : ∀ N (F : C(E, ℝ)) u, Integrable (fun ω ↦ F (η N (Y N u ω))) (P N) := fun N F u ↦
    Integrable.of_bound (F.continuous.measurable.comp (hη_t N u)).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun _ ↦ F.norm_coe_le_norm _)
  have hφ_int : ∀ N (F : C(E, ℝ)) u, Integrable (fun ω ↦ Z N ω * F (η N (Y N u ω))) (P N) :=
    fun N F u ↦ integrable_mul_of_bdd (hZ_m N) (hZ_b N) (hF_int N F u)
  have hφ_bdd : ∀ N F u, |φ N F u| ≤ B_Z * ‖F‖ := fun N F u ↦
    abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N) (hF_int N F (s + u)) <|
      (integral_mono (hF_int N F (s + u)).norm (integrable_const ‖F‖) fun _ ↦
        (Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _)).trans_eq (by simp)
  have hφ_add : ∀ N F₁ F₂ u, φ N (F₁ + F₂) u = φ N F₁ u + φ N F₂ u := fun N F₁ F₂ u ↦ by
    dsimp only [φ]; rw [← integral_add (hφ_int N F₁ (s + u)) (hφ_int N F₂ (s + u))]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_add])
  have hφ_smul : ∀ N (c : ℝ) F u, φ N (c • F) u = c * φ N F u := fun N c F u ↦ by
    dsimp only [φ]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [mul_left_comm])
  have hφ_sub : ∀ N F₁ F₂ u, |φ N F₁ u - φ N F₂ u| ≤ B_Z * ‖F₁ - F₂‖ := fun N F₁ F₂ u ↦ by
    have hsub : φ N (F₁ - F₂) u = φ N F₁ u - φ N F₂ u := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ F₂, hφ_add, hφ_smul]; ring
    rw [← hsub]; exact hφ_bdd N (F₁ - F₂) u
  have hI₀_0 : ∀ F, Tendsto (fun N ↦ φ N F 0) atTop (𝓝 (I₀ F)) := fun F ↦ by
    simpa only [φ, Z, add_zero] using hI₀ F
  let L₀ : C(E, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := I₀
      map_add' := fun F₁ F₂ ↦ tendsto_nhds_unique
        ((hI₀_0 (F₁ + F₂)).congr fun N ↦ hφ_add N F₁ F₂ 0) ((hI₀_0 F₁).add (hI₀_0 F₂))
      map_smul' := fun c F ↦ tendsto_nhds_unique
        ((hI₀_0 (c • F)).congr fun N ↦ hφ_smul N c F 0) ((hI₀_0 F).const_mul c) }
    B_Z fun F ↦ by
      rw [Real.norm_eq_abs]
      exact le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hI₀_0 F))
        (Eventually.of_forall fun N ↦ hφ_bdd N F 0)
  have hdyn_diff : ∀ (ψ : C(E, ℝ)) (T : ℝ≥0) (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
      (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) →
      (∀ u ∈ Icc (0 : ℝ≥0) T,
        Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) →
      (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) →
      (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) →
      (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) →
      (∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
        (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
          Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
            (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
              ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0)) →
      ∀ u : ℝ≥0, s + u ≤ T →
        Tendsto (fun N ↦ (φ N ψ u - φ N ψ 0) - ∫ v in (s : ℝ)..((s + u : ℝ≥0) : ℝ),
          (∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N)) atTop (𝓝 0) := by
    intro ψ T ψ_N g_N M_g hψ_int hψ_L1 hg_m hg_int hg_bdd hmart u hsuT
    have hterm_err : ∀ w ∈ Icc (0 : ℝ≥0) T,
        Tendsto (fun N ↦ ∫ ω, Z N ω * (ψ (η N (Y N w ω)) - ψ_N N (Y N w ω)) ∂P N)
          atTop (𝓝 0) := fun w hw ↦ by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun N ↦ ?_) (by simpa only [mul_zero] using (hψ_L1 w hw).const_mul B_Z))
      rw [Real.norm_eq_abs]
      exact abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N) ((hF_int N ψ w).sub (hψ_int N w hw))
        (le_of_eq (integral_congr_ae (Eventually.of_forall fun _ ↦ abs_sub_comm _ _)))
    have hsum := ((hterm_err (s + u) ⟨zero_le, hsuT⟩).sub
      (hterm_err s ⟨zero_le, le_self_add.trans hsuT⟩)).add
      (hmart k_Z r_Z s (s + u) hr_le le_self_add hsuT f_Z)
    rw [sub_zero, add_zero] at hsum
    refine hsum.congr fun N ↦ ?_
    obtain ⟨hfub_int, hfub_eq⟩ := fubini_interval_dynkin_approx hB_Z (hZ_m N) (hZ_b N)
      (hg_m N) (hg_int N) (hg_bdd N) (s₁ := s) (s₂ := s + u) le_self_add hsuT
    have h_su := integrable_mul_of_bdd (hZ_m N) (hZ_b N) (hψ_int N (s + u) ⟨zero_le, hsuT⟩)
    have h_s :=
      integrable_mul_of_bdd (hZ_m N) (hZ_b N) (hψ_int N s ⟨zero_le, le_self_add.trans hsuT⟩)
    have heq₁ : (∫ ω, Z N ω * (ψ (η N (Y N (s + u) ω)) - ψ_N N (Y N (s + u) ω)) ∂P N) =
        φ N ψ u - ∫ ω, Z N ω * ψ_N N (Y N (s + u) ω) ∂P N := by
      dsimp only [φ]; rw [← integral_sub (hφ_int N ψ (s + u)) h_su]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have heq₂ : (∫ ω, Z N ω * (ψ (η N (Y N s ω)) - ψ_N N (Y N s ω)) ∂P N) =
        φ N ψ 0 - ∫ ω, Z N ω * ψ_N N (Y N s ω) ∂P N := by
      dsimp only [φ]; rw [add_zero, ← integral_sub (hφ_int N ψ s) h_s]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    have h_diff : Integrable (fun ω ↦
        Z N ω * ψ_N N (Y N (s + u) ω) - Z N ω * ψ_N N (Y N s ω)) (P N) := h_su.sub h_s
    have heq₃ : (∫ ω, Z N ω * (ψ_N N (Y N (s + u) ω) - ψ_N N (Y N s ω) -
          ∫ v in (s : ℝ)..((s + u : ℝ≥0) : ℝ), g_N N (Y N v.toNNReal ω)) ∂P N) =
        (∫ ω, Z N ω * ψ_N N (Y N (s + u) ω) ∂P N) - (∫ ω, Z N ω * ψ_N N (Y N s ω) ∂P N) -
          ∫ v in (s : ℝ)..((s + u : ℝ≥0) : ℝ), (∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N) := by
      rw [← hfub_eq, ← integral_sub h_su h_s, ← integral_sub h_diff hfub_int]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    change _ + _ = _; dsimp only [Z] at heq₃; rw [heq₁, heq₂, heq₃]; ring
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ_sub, _, hns₀_mono⟩ := strictMono_subseq_of_tendsto_atTop hns
  let ns₀ : ℕ → ℕ := ns ∘ φ_sub
  obtain ⟨ψ_seq, hψ_D, hψ_dense, hψ_graph⟩ := exists_countable_core_seq S hcore
  let P_diag : ℕ → (ℕ → ℕ) → Prop := fun α σ ↦
    ∃ Ψ : ℝ≥0 → ℝ, Continuous Ψ ∧ ∀ u ∈ Icc (0 : ℝ≥0) (α.unpair.2 : ℝ≥0),
      Tendsto (fun k ↦ φ (σ k) (ψ_seq α.unpair.1) u) atTop (𝓝 (Ψ u))
  have hextract : ∀ α (σ : ℕ → ℕ), StrictMono σ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ P_diag α (σ ∘ τ) := fun α σ hσ ↦ by
    let l := α.unpair.1; let M := α.unpair.2; let ψ := ψ_seq l; let T : ℝ≥0 := s + (M : ℝ≥0)
    obtain ⟨ψ_N, g_N, M_g, hψ_int, hψ_L1, hg_m, hg_int, hg_bdd, -, hmart⟩ :=
      hdynkin ψ (hψ_D l) T
    let C_lip : ℝ := B_Z * max M_g 0
    have hC_lip : 0 ≤ C_lip := mul_nonneg hB_Z (le_max_right _ _)
    let h_in : ℕ → ℝ → ℝ := fun N v ↦ ∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N
    have hh_m : ∀ N, StronglyMeasurable (h_in N) := fun N ↦
      ((hZ_m N).comp measurable_snd |>.mul ((hg_m N).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_snd))).stronglyMeasurable.integral_prod_right'
    have hh_b : ∀ N v, v.toNNReal ∈ Icc (0 : ℝ≥0) T → |h_in N v| ≤ C_lip := fun N v hv ↦
      abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N) (hg_int N v.toNNReal hv)
        ((hg_bdd N v.toNNReal hv).trans (le_max_left _ _))
    have hh_ii : ∀ N (a b : ℝ≥0), a ≤ T → b ≤ T → IntervalIntegrable (h_in N) volume a b :=
      fun N a b ha hb ↦ intervalIntegrable_of_bdd_uIoc C_lip (hh_m N) fun v hv ↦
        hh_b N v ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr
          (hv.2.trans (max_le (NNReal.coe_le_coe.mpr ha) (NNReal.coe_le_coe.mpr hb)))⟩
    let Φ_aux : ℕ → ℝ≥0 → ℝ := fun n u ↦ φ (σ n) ψ 0 +
      ∫ v in (s : ℝ)..((s + min u (M : ℝ≥0) : ℝ≥0) : ℝ), h_in (σ n) v
    have hΦ_bdd : ∀ n u, |Φ_aux n u| ≤ B_Z * ‖ψ‖ + C_lip * (M : ℝ) := fun n u ↦ by
      let w : ℝ≥0 := min u (M : ℝ≥0)
      have hwM : w ≤ (M : ℝ≥0) := min_le_right _ _
      have hint_le : |∫ v in (s : ℝ)..((s + w : ℝ≥0) : ℝ), h_in (σ n) v| ≤ C_lip * (w : ℝ) := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := C_lip)
          (f := h_in (σ n)) (a := (s : ℝ)) (b := ((s + w : ℝ≥0) : ℝ)) fun v hv ↦ by
            rw [uIoc_of_le (NNReal.coe_le_coe.mpr le_self_add)] at hv
            simpa only [Real.norm_eq_abs] using hh_b (σ n) v ⟨zero_le,
              Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans (NNReal.coe_le_coe.mpr
                (add_le_add_right hwM s)))⟩
        rwa [Real.norm_eq_abs, NNReal.coe_add, add_sub_cancel_left, abs_of_nonneg w.coe_nonneg] at h
      exact (abs_add_le _ _).trans (add_le_add (hφ_bdd (σ n) ψ 0)
        (hint_le.trans (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hwM) hC_lip)))
    have hΦ_lip : ∀ n (u₁ u₂ : ℝ≥0), |Φ_aux n u₂ - Φ_aux n u₁| ≤
        C_lip * |(u₂ : ℝ) - (u₁ : ℝ)| + 0 := fun n u₁ u₂ ↦ by
      let w₁ : ℝ≥0 := min u₁ (M : ℝ≥0); let w₂ : ℝ≥0 := min u₂ (M : ℝ≥0)
      have hw₁T : s + w₁ ≤ T := add_le_add_right (min_le_right _ _) s
      have hw₂T : s + w₂ ≤ T := add_le_add_right (min_le_right _ _) s
      have hdiff_eq : Φ_aux n u₂ - Φ_aux n u₁ =
          ∫ v in ((s + w₁ : ℝ≥0) : ℝ)..((s + w₂ : ℝ≥0) : ℝ), h_in (σ n) v := by
        dsimp only [Φ_aux, w₁, w₂]
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hh_ii (σ n) s (s + w₁) le_self_add hw₁T)
          (hh_ii (σ n) (s + w₁) (s + w₂) hw₁T hw₂T)]
      rw [hdiff_eq, add_zero, ← Real.norm_eq_abs]
      calc ‖∫ v in ((s + w₁ : ℝ≥0) : ℝ)..((s + w₂ : ℝ≥0) : ℝ), h_in (σ n) v‖
          ≤ C_lip * |(((s + w₂ : ℝ≥0) : ℝ)) - ((s + w₁ : ℝ≥0) : ℝ)| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun v hv ↦ by
              simpa only [Real.norm_eq_abs] using hh_b (σ n) v ⟨zero_le,
                Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans
                  (max_le (NNReal.coe_le_coe.mpr hw₁T) (NNReal.coe_le_coe.mpr hw₂T)))⟩
        _ = C_lip * |(w₂ : ℝ) - (w₁ : ℝ)| := by rw [NNReal.coe_add, NNReal.coe_add]; ring_nf
        _ ≤ C_lip * |(u₂ : ℝ) - (u₁ : ℝ)| := mul_le_mul_of_nonneg_left (by
            dsimp only [w₁, w₂]; push_cast
            exact (abs_min_sub_min_le_max (u₂ : ℝ) (M : ℝ) (u₁ : ℝ) (M : ℝ)).trans
              (by simp [abs_nonneg])) hC_lip
    obtain ⟨τ, Ψ, hτ_mono, hΨ_cont, -, hΨ_unif⟩ :=
      exists_subseq_tendstoUniformlyOn_of_asympEquicontinuous hΦ_bdd
        (fun _ ↦ ⟨C_lip, hC_lip, fun _ ↦ 0, tendsto_const_nhds, fun n a _ b _ ↦ hΦ_lip n a b⟩)
    refine ⟨τ, hτ_mono, Ψ, hΨ_cont, fun u hu ↦ ?_⟩
    have hsum := ((hdyn_diff ψ T ψ_N g_N M_g hψ_int hψ_L1 hg_m hg_int hg_bdd hmart
      u (add_le_add_right hu.2 s)).comp (hσ.comp hτ_mono).tendsto_atTop).add
      ((hΨ_unif (M : ℝ≥0)).tendsto_at hu)
    rw [zero_add] at hsum
    exact hsum.congr fun k ↦ by
      dsimp only [Function.comp_apply, Φ_aux, h_in]; rw [min_eq_left hu.2]; ring
  obtain ⟨θ, hθ_mono, hP_θ⟩ := exists_diag_subseq (P := P_diag)
    (fun _ _ _ hτ h ↦ h.elim fun Ψ hΨ ↦ ⟨Ψ, hΨ.1, fun u hu ↦ (hΨ.2 u hu).comp hτ.tendsto_atTop⟩)
    (fun _ d _ h ↦ h.elim fun Ψ hΨ ↦
      ⟨Ψ, hΨ.1, fun u hu ↦ (tendsto_add_atTop_iff_nat d).mp (hΨ.2 u hu)⟩)
    hextract hns₀_mono
  let ρ : ℕ → ℕ := ns₀ ∘ θ; have hρ_mono : StrictMono ρ := hns₀_mono.comp hθ_mono
  let Φ : C(E, ℝ) → ℝ≥0 → ℝ := fun F u ↦ limUnder atTop (fun k ↦ φ (ρ k) F u)
  have happrox : ∀ (F : C(E, ℝ)) {ε : ℝ}, 0 < ε → ∃ l, B_Z * ‖F - ψ_seq l‖ < ε / 3 :=
    fun F {ε} hε ↦ by
      obtain ⟨_, ⟨l, rfl⟩, hyl⟩ := Metric.mem_closure_iff.mp (hψ_dense F)
        (ε / (3 * (B_Z + 1))) (div_pos hε (by positivity))
      rw [dist_eq_norm] at hyl
      refine ⟨l, ?_⟩
      calc B_Z * ‖F - ψ_seq l‖ ≤ (B_Z + 1) * ‖F - ψ_seq l‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (B_Z + 1) * (ε / (3 * (B_Z + 1))) := mul_lt_mul_of_pos_left hyl (by linarith)
        _ = ε / 3 := by field_simp [show B_Z + 1 ≠ 0 by linarith]
  have hΦ_pt : ∀ (F : C(E, ℝ)) u, Tendsto (fun k ↦ φ (ρ k) F u) atTop (𝓝 (Φ F u)) := fun F u ↦ by
    refine tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr ?_)
    intro ε hε; obtain ⟨l, hBZ_lt⟩ := happrox F hε
    obtain ⟨Ψ_l, -, hΨ_l⟩ := hP_θ (Nat.pair l (Nat.ceil (u : ℝ)))
    have huM : u ∈ Icc (0 : ℝ≥0) ((Nat.pair l (Nat.ceil (u : ℝ))).unpair.2 : ℝ≥0) := by
      rw [Nat.unpair_pair]; exact ⟨zero_le, by exact_mod_cast Nat.le_ceil (u : ℝ)⟩
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp (hΨ_l u huM).cauchySeq (ε / 3) (by positivity)
    refine ⟨K, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hφ_sub (ρ k₁) F (ψ_seq l) u; have h2 := hφ_sub (ρ k₂) (ψ_seq l) F u
    rw [norm_sub_rev] at h2
    have h3 : |φ (ρ k₁) (ψ_seq l) u - φ (ρ k₂) (ψ_seq l) u| < ε / 3 := by
      simpa only [Nat.unpair_pair, Real.dist_eq] using hK k₁ hk₁ k₂ hk₂
    linarith [abs_sub_le (φ (ρ k₁) F u) (φ (ρ k₁) (ψ_seq l) u) (φ (ρ k₂) F u),
      abs_sub_le (φ (ρ k₁) (ψ_seq l) u) (φ (ρ k₂) (ψ_seq l) u) (φ (ρ k₂) F u)]
  have hΦ_bdd : ∀ F u, |Φ F u| ≤ B_Z * ‖F‖ := fun F u ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (hΦ_pt F u))
      (Eventually.of_forall fun k ↦ hφ_bdd (ρ k) F u)
  have hΦ_sub : ∀ F₁ F₂ u, |Φ F₁ u - Φ F₂ u| ≤ B_Z * ‖F₁ - F₂‖ := fun F₁ F₂ u ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp ((hΦ_pt F₁ u).sub (hΦ_pt F₂ u)))
      (Eventually.of_forall fun k ↦ hφ_sub (ρ k) F₁ F₂ u)
  have hΦ_cont_seq : ∀ l, Continuous (Φ (ψ_seq l)) := fun l ↦ by
    rw [continuous_iff_continuousAt]; intro u
    let M : ℕ := Nat.floor (u : ℝ) + 1
    obtain ⟨Ψ_l, hΨ_cont, hΨ_lim⟩ := hP_θ (Nat.pair l M)
    have hEqOn : EqOn Ψ_l (Φ (ψ_seq l)) (Iio (M : ℝ≥0)) := fun w hw ↦ by
      have hwM : w ∈ Icc (0 : ℝ≥0) ((Nat.pair l M).unpair.2 : ℝ≥0) := by
        rw [Nat.unpair_pair]; exact ⟨zero_le, le_of_lt hw⟩
      exact tendsto_nhds_unique (by simpa only [Nat.unpair_pair] using hΨ_lim w hwM)
        (hΦ_pt (ψ_seq l) w)
    have hu_lt : u < (M : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]; dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (u : ℝ)
    exact hΨ_cont.continuousAt.congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hu_lt) fun w hw ↦ (hEqOn hw).symm)
  have hΦ_cont : ∀ F, Continuous (Φ F) := fun F ↦ by
    rw [Metric.continuous_iff]; intro u ε hε
    obtain ⟨l, hBZ_lt⟩ := happrox F hε
    obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuous_iff.mp (hΦ_cont_seq l) u (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := hΦ_sub F (ψ_seq l) w; have h2 := hΦ_sub (ψ_seq l) F u; rw [norm_sub_rev] at h2
    have h3 : |Φ (ψ_seq l) w - Φ (ψ_seq l) u| < ε / 3 := by
      simpa only [Real.dist_eq] using hδ_spec w hw
    linarith [abs_sub_le (Φ F w) (Φ (ψ_seq l) w) (Φ F u),
      abs_sub_le (Φ (ψ_seq l) w) (Φ (ψ_seq l) u) (Φ F u)]
  have hΦ_add : ∀ F₁ F₂ u, Φ (F₁ + F₂) u = Φ F₁ u + Φ F₂ u := fun F₁ F₂ u ↦
    tendsto_nhds_unique ((hΦ_pt (F₁ + F₂) u).congr fun k ↦ hφ_add (ρ k) F₁ F₂ u)
      ((hΦ_pt F₁ u).add (hΦ_pt F₂ u))
  have hΦ_smul : ∀ (c : ℝ) F u, Φ (c • F) u = c * Φ F u := fun c F u ↦
    tendsto_nhds_unique ((hΦ_pt (c • F) u).congr fun k ↦ hφ_smul (ρ k) c F u)
      ((hΦ_pt F u).const_mul c)
  have hΦ_zero : ∀ F, Φ F 0 = L₀ F := fun F ↦
    tendsto_nhds_unique (hΦ_pt F 0) ((hI₀_0 F).comp hρ_mono.tendsto_atTop)
  have hode_seq : ∀ l (u : ℝ≥0), Φ (ψ_seq l) u - L₀ (ψ_seq l) =
      ∫ w in (0 : ℝ)..(u : ℝ),
        Φ (S.toStronglyContinuousSemigroup.generator
          ⟨ψ_seq l, hcore.le_domain (hψ_D l)⟩) w.toNNReal := fun l u ↦ by
    let ψ := ψ_seq l
    let g := S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain (hψ_D l)⟩
    let T : ℝ≥0 := s + u
    obtain ⟨ψ_N, g_N, M_g, hψ_int, hψ_L1, hg_m, hg_int, hg_bdd, hg_L1, hmart⟩ :=
      hdynkin ψ (hψ_D l) T
    have hlim_lhs : Tendsto (fun k ↦ φ (ρ k) ψ u - φ (ρ k) ψ 0) atTop (𝓝 (Φ ψ u - L₀ ψ)) := by
      rw [← hΦ_zero ψ]; exact (hΦ_pt ψ u).sub (hΦ_pt ψ 0)
    have hdiff₁ := (hdyn_diff ψ T ψ_N g_N M_g hψ_int hψ_L1 hg_m hg_int hg_bdd hmart
      u le_rfl).comp hρ_mono.tendsto_atTop
    have hdiff₂ : Tendsto (fun k ↦
        (∫ v in (s : ℝ)..(T : ℝ), (∫ ω, Z (ρ k) ω * g_N (ρ k) (Y (ρ k) v.toNNReal ω) ∂P (ρ k))) -
        ∫ v in (s : ℝ)..(T : ℝ),
          (∫ ω, Z (ρ k) ω * g (η (ρ k) (Y (ρ k) v.toNNReal ω)) ∂P (ρ k))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) (by simpa only [mul_zero] using
          (hg_L1.comp hρ_mono.tendsto_atTop).const_mul B_Z))
      let N := ρ k
      have hm_to : Measurable (fun p : ℝ × Ω N ↦ (p.1.toNNReal, p.2)) :=
        (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
      have hii_gN : IntervalIntegrable
          (fun v : ℝ ↦ ∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N) volume (s : ℝ) (T : ℝ) :=
        intervalIntegrable_of_bdd_uIoc (B_Z * max M_g 0)
          ((((hZ_m N).comp measurable_snd).mul ((hg_m N).comp hm_to)).stronglyMeasurable
            |>.integral_prod_right') fun v hv ↦ by
          rw [uIoc_of_le (NNReal.coe_le_coe.mpr le_self_add)] at hv
          exact abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N)
            (hg_int N v.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hv.2⟩)
            ((hg_bdd N v.toNNReal ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hv.2⟩).trans
              (le_max_left M_g 0))
      have hii_g : IntervalIntegrable
          (fun v : ℝ ↦ ∫ ω, Z N ω * g (η N (Y N v.toNNReal ω)) ∂P N) volume (s : ℝ) (T : ℝ) :=
        intervalIntegrable_of_bdd_uIoc (B_Z * ‖g‖)
          ((((hZ_m N).comp measurable_snd).mul (g.continuous.measurable.comp
            ((hη_meas N).comp hm_to))).stronglyMeasurable.integral_prod_right') fun v _ ↦
          abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N) (hF_int N g v.toNNReal) <|
            (integral_mono (hF_int N g v.toNNReal).norm (integrable_const ‖g‖) fun _ ↦
              (Real.norm_eq_abs _).symm.trans_le (g.norm_coe_le_norm _)).trans_eq (by simp)
      have hii_abs : ∀ a b : ℝ≥0, a ≤ b → b ≤ T → IntervalIntegrable
          (fun v : ℝ ↦ ∫ ω, |g_N N (Y N v.toNNReal ω) - g (η N (Y N v.toNNReal ω))| ∂P N)
          volume a b := fun a b hab hbT ↦
        intervalIntegrable_of_bdd_uIoc (max M_g 0 + ‖g‖)
          ((continuous_abs.measurable.comp (((hg_m N).comp hm_to).sub
            (g.continuous.measurable.comp ((hη_meas N).comp hm_to)))).stronglyMeasurable
            |>.integral_prod_right') fun v hv ↦ by
          rw [uIoc_of_le (NNReal.coe_le_coe.mpr hab)] at hv
          have hvT : v.toNNReal ∈ Icc (0 : ℝ≥0) T :=
            ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr (hv.2.trans (NNReal.coe_le_coe.mpr hbT))⟩
          rw [abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
          exact integral_abs_sub_le_max_add_norm (hη_t N v.toNNReal) (hg_int N v.toNNReal hvT)
            (hg_bdd N v.toNNReal hvT)
      rw [← intervalIntegral.integral_sub hii_gN hii_g]
      calc ‖∫ v in (s : ℝ)..(T : ℝ), ((∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N) -
              ∫ ω, Z N ω * g (η N (Y N v.toNNReal ω)) ∂P N)‖
          ≤ ∫ v in (s : ℝ)..(T : ℝ),
              ‖(∫ ω, Z N ω * g_N N (Y N v.toNNReal ω) ∂P N) -
                ∫ ω, Z N ω * g (η N (Y N v.toNNReal ω)) ∂P N‖ :=
            intervalIntegral.norm_integral_le_integral_norm (NNReal.coe_le_coe.mpr le_self_add)
        _ ≤ ∫ v in (s : ℝ)..(T : ℝ),
              B_Z * (∫ ω, |g_N N (Y N v.toNNReal ω) - g (η N (Y N v.toNNReal ω))| ∂P N) := by
            refine intervalIntegral.integral_mono_on (NNReal.coe_le_coe.mpr le_self_add)
              (hii_gN.sub hii_g).norm ((hii_abs s T le_self_add le_rfl).const_mul B_Z) fun v hv ↦ ?_
            have hvT : v.toNNReal ∈ Icc (0 : ℝ≥0) T :=
              ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hv.2⟩
            rw [← integral_sub (integrable_mul_of_bdd (hZ_m N) (hZ_b N) (hg_int N v.toNNReal hvT))
              (hφ_int N g v.toNNReal), Real.norm_eq_abs,
              integral_congr_ae (Eventually.of_forall fun _ ↦ (mul_sub _ _ _).symm)]
            exact abs_integral_mul_le hB_Z (hZ_m N) (hZ_b N)
              ((hg_int N v.toNNReal hvT).sub (hF_int N g v.toNNReal)) le_rfl
        _ = B_Z * ∫ v in (s : ℝ)..(T : ℝ),
              (∫ ω, |g_N N (Y N v.toNNReal ω) - g (η N (Y N v.toNNReal ω))| ∂P N) :=
            intervalIntegral.integral_const_mul B_Z _
        _ ≤ B_Z * ∫ v in (0 : ℝ)..(T : ℝ),
              (∫ ω, |g_N N (Y N v.toNNReal ω) - g (η N (Y N v.toNNReal ω))| ∂P N) := by
            refine mul_le_mul_of_nonneg_left ?_ hB_Z
            have hadj := (intervalIntegral.integral_add_adjacent_intervals
              (hii_abs 0 s zero_le le_self_add) (hii_abs s T le_self_add le_rfl)).symm
            have hnn : 0 ≤ ∫ v in (0 : ℝ)..(s : ℝ),
                (∫ ω, |g_N N (Y N v.toNNReal ω) - g (η N (Y N v.toNNReal ω))| ∂P N) :=
              intervalIntegral.integral_nonneg s.coe_nonneg fun _ _ ↦
                integral_nonneg fun _ ↦ abs_nonneg _
            rw [NNReal.coe_zero] at hadj; linarith
    have hlim_g : Tendsto (fun k ↦ ∫ v in (s : ℝ)..(T : ℝ),
        (∫ ω, Z (ρ k) ω * g (η (ρ k) (Y (ρ k) v.toNNReal ω)) ∂P (ρ k))) atTop
        (𝓝 (∫ w in (0 : ℝ)..(u : ℝ), Φ g w.toNNReal)) := by
      have hshift_eq : ∀ k, (∫ v in (s : ℝ)..(T : ℝ),
          (∫ ω, Z (ρ k) ω * g (η (ρ k) (Y (ρ k) v.toNNReal ω)) ∂P (ρ k))) =
          ∫ w in (0 : ℝ)..(u : ℝ), φ (ρ k) g w.toNNReal := fun k ↦ by
        have hcomp := intervalIntegral.integral_comp_add_right (a := 0) (b := (u : ℝ))
          (fun v : ℝ ↦ ∫ ω, Z (ρ k) ω * g (η (ρ k) (Y (ρ k) v.toNNReal ω)) ∂P (ρ k)) (s : ℝ)
        rw [zero_add, add_comm (u : ℝ) (s : ℝ), ← NNReal.coe_add] at hcomp
        refine hcomp.symm.trans (intervalIntegral.integral_congr_ae
          (Eventually.of_forall fun w hw ↦ ?_))
        rw [uIoc_of_le u.coe_nonneg] at hw
        dsimp only [φ]
        rw [add_comm w (s : ℝ), Real.toNNReal_add s.coe_nonneg (le_of_lt hw.1), Real.toNNReal_coe]
      simp_rw [hshift_eq]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ ↦ B_Z * ‖g‖) ?_ ?_ intervalIntegrable_const
        (Eventually.of_forall fun w _ ↦ hΦ_pt g w.toNNReal)
      · exact Eventually.of_forall fun k ↦ (((hZ_m (ρ k)).comp measurable_snd).mul
          (g.continuous.measurable.comp ((hη_meas (ρ k)).comp
            (((continuous_const.add continuous_real_toNNReal).measurable.comp
              measurable_fst).prodMk measurable_snd)))).stronglyMeasurable
          |>.integral_prod_right'.aestronglyMeasurable
      · exact Eventually.of_forall fun k ↦ Eventually.of_forall fun w _ ↦ by
          rw [Real.norm_eq_abs]; exact hφ_bdd (ρ k) g w.toNNReal
    have hcomb := (hdiff₁.add hdiff₂).add hlim_g
    rw [zero_add, zero_add] at hcomb
    exact tendsto_nhds_unique hlim_lhs
      (hcomb.congr fun k ↦ by dsimp only [Function.comp_apply, T]; ring)
  have hode_all : ∀ x : S.toStronglyContinuousSemigroup.generator.domain, ∀ u : ℝ≥0,
      Φ (x : C(E, ℝ)) u - L₀ (x : C(E, ℝ)) =
        ∫ w in (0 : ℝ)..(u : ℝ),
          Φ (S.toStronglyContinuousSemigroup.generator x) w.toNNReal := fun x u ↦ by
    obtain ⟨idx, hidx_x, hidx_Ax⟩ := hψ_graph x
    let g_n : ℕ → C(E, ℝ) := fun n ↦
      S.toStronglyContinuousSemigroup.generator ⟨ψ_seq (idx n), hcore.le_domain (hψ_D (idx n))⟩
    let Ax : C(E, ℝ) := S.toStronglyContinuousSemigroup.generator x
    have hlhs : Tendsto (fun n ↦ Φ (ψ_seq (idx n)) u - L₀ (ψ_seq (idx n))) atTop
        (𝓝 (Φ (x : C(E, ℝ)) u - L₀ (x : C(E, ℝ)))) := by
      have hΦ_lim : Tendsto (fun n ↦ Φ (ψ_seq (idx n)) u) atTop (𝓝 (Φ (x : C(E, ℝ)) u)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ (Real.norm_eq_abs _).trans_le (hΦ_sub (ψ_seq (idx n)) x u))
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp hidx_x).const_mul B_Z)
      exact hΦ_lim.sub (L₀.continuous.tendsto _ |>.comp hidx_x)
    have hrhs : Tendsto (fun n ↦ ∫ w in (0 : ℝ)..(u : ℝ), Φ (g_n n) w.toNNReal) atTop
        (𝓝 (∫ w in (0 : ℝ)..(u : ℝ), Φ Ax w.toNNReal)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa only [mul_zero, zero_mul] using
          ((tendsto_iff_norm_sub_tendsto_zero.mp hidx_Ax).const_mul B_Z).mul_const |(u : ℝ) - 0|)
      have hii_gn : IntervalIntegrable (fun w : ℝ ↦ Φ (g_n n) w.toNNReal) volume 0 u :=
        ((hΦ_cont (g_n n)).comp continuous_real_toNNReal).intervalIntegrable 0 u
      have hii_Ax : IntervalIntegrable (fun w : ℝ ↦ Φ Ax w.toNNReal) volume 0 u :=
        ((hΦ_cont Ax).comp continuous_real_toNNReal).intervalIntegrable 0 u
      rw [← intervalIntegral.integral_sub hii_gn hii_Ax]
      exact intervalIntegral.norm_integral_le_of_norm_le_const fun w _ ↦ by
        rw [Real.norm_eq_abs]; exact hΦ_sub (g_n n) Ax w.toNNReal
    exact tendsto_nhds_unique (hlhs.congr fun n ↦ hode_seq (idx n) u) hrhs
  have hΦ_eq : Φ F₀ u₀ = I₀ (S u₀ F₀) :=
    laplace_eq_of_integral_ode S L₀ Φ hΦ_cont hΦ_bdd hΦ_add hΦ_smul hode_all F₀ u₀
  exact ⟨φ_sub ∘ θ, by rw [← hΦ_eq]; exact hΦ_pt F₀ u₀⟩

end EthierKurtzHelpers

section EthierKurtz

/-- **Ethier–Kurtz generator-to-fidi convergence (`L¹`-integrated Dynkin approximation)**:
if initial expectations of `η_N (Y_N 0)` converge to `ν₀` and every `ψ` in a generator core `D`
admits approximate martingale pairs `(ψ_N, g_N)` with `ψ_N → ψ ∘ η_N` in pointwise `L¹`,
`g_N` uniformly `L¹`-bounded on `[0, T]` and converging to `(A ψ) ∘ η_N` in `L¹([0, T]; L¹(P_N))`,
and asymptotically vanishing conditional increments against finite products at prior times, then
for every monotone tuple `t : Fin m → ℝ≥0` and observables `h : Fin m → C(E, ℝ)`, the
finite-dimensional expectations converge to `semigroupFidiExpect S ν₀ m t h`. -/
theorem tendsto_fidi_of_dynkin_L1_approx
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → E)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure E)
    (hinit : ∀ f : C(E, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (η N (Y N 0 ω)) ∂P N) atTop (𝓝 (∫ x, f x ∂(ν₀ : Measure E))))
    (hdynkin : ∀ (ψ : C(E, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |g_N N (Y N u.toNNReal ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u.toNNReal ω))| ∂P N) atTop (𝓝 0) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0)) :
    ∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t → ∀ h : Fin m → C(E, ℝ),
      Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N (t i) ω))) ∂P N)
        atTop (𝓝 (semigroupFidiExpect S ν₀ m t h)) := by
  intro m; induction m with
  | zero =>
    intro t _ h
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ, one_smul,
      semigroupFidiExpect_zero] using tendsto_const_nhds
  | succ m ih =>
    cases m with
    | zero =>
      intro t _ h
      have hstep := tendsto_step_of_dynkin_L1_approx P Y η hη_meas S hcore hdynkin
        (k_Z := 0) (r_Z := Fin.elim0) (f_Z := Fin.elim0) (s := 0) (fun i ↦ i.elim0)
        (I₀ := fun F ↦ ∫ x, F x ∂(ν₀ : Measure E))
        (fun F ↦ by simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul] using hinit F)
        (t 0) (h 0)
      simpa only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, zero_add, Fin.prod_univ_succ,
        semigroupFidiExpect_succ, List.ofFn_zero, semigroupChain_nil, mul_one] using hstep
    | succ k =>
      intro t ht h
      let t' : Fin (k + 1) → ℝ≥0 := fun i ↦ t i.castSucc
      let h' : Fin (k + 1) → C(E, ℝ) := fun i ↦ h i.castSucc
      have ht'_mono : Monotone t' := fun i j hij ↦ ht (Fin.castSucc_le_castSucc_iff.mpr hij)
      let s : ℝ≥0 := t' (Fin.last k)
      have hr_le : ∀ i : Fin (k + 1), t' i ≤ s := fun i ↦ ht'_mono (Fin.le_last i)
      let h_mod : C(E, ℝ) → Fin (k + 1) → C(E, ℝ) :=
        fun F ↦ Function.update h' (Fin.last k) (h' (Fin.last k) * F)
      have hprod_mod : ∀ (F : C(E, ℝ)) N ω,
          (∏ i, h' i (η N (Y N (t' i) ω))) * F (η N (Y N s ω)) =
            ∏ i, h_mod F i (η N (Y N (t' i) ω)) := fun F N ω ↦ by
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]; dsimp only [h_mod, s]
        rw [Function.update_self, mul_apply, mul_assoc]
        congr 1; exact Finset.prod_congr rfl fun i _ ↦ by
          rw [Function.update_of_ne (Fin.castSucc_lt_last i).ne]
      have hI₀ : ∀ F : C(E, ℝ), Tendsto
          (fun N ↦ ∫ ω, (∏ i, h' i (η N (Y N (t' i) ω))) * F (η N (Y N s ω)) ∂P N)
          atTop (𝓝 (semigroupFidiExpect S ν₀ (k + 1) t' (h_mod F))) := fun F ↦
        (ih t' ht'_mono (h_mod F)).congr fun N ↦
          integral_congr_ae (Eventually.of_forall fun ω ↦ (hprod_mod F N ω).symm)
      let u₀ : ℝ≥0 := t (Fin.last (k + 1)) - s
      have hsu₀ : s + u₀ = t (Fin.last (k + 1)) := add_tsub_cancel_of_le (ht (Fin.le_last _))
      have hstep := tendsto_step_of_dynkin_L1_approx P Y η hη_meas S hcore hdynkin hr_le hI₀
        u₀ (h (Fin.last (k + 1)))
      have hexpect_eq : semigroupFidiExpect S ν₀ (k + 1) t' (h_mod (S u₀ (h (Fin.last (k + 1))))) =
          semigroupFidiExpect S ν₀ (k + 2) t h := by
        rw [semigroupFidiExpect_succ, semigroupFidiExpect_succ]; congr 1; funext x; congr 1
        let F_end := S u₀ (h (Fin.last (k + 1)))
        cases k with
        | zero =>
          simp only [List.ofFn_zero, List.ofFn_succ, semigroupChain_nil, semigroupChain_cons,
            mul_one, t', h_mod, Fin.last_zero, Function.update_self, h', Fin.castSucc_zero, u₀, s,
            Fin.succ_zero_eq_one]
          rfl
        | succ j =>
          have h0 : h_mod F_end 0 = h 0 := by
            dsimp only [h_mod, h']
            rw [Function.update_of_ne (by intro heq; simpa using congrArg Fin.val heq),
              Fin.castSucc_zero]
          rw [h0]; congr 1; congr 1
          rw [List.ofFn_succ', List.ofFn_succ', List.ofFn_succ', List.concat_eq_append,
            List.concat_eq_append, List.concat_eq_append, List.append_assoc]
          have hinit_list : (List.ofFn fun i : Fin j ↦
                (t' i.castSucc.succ - t' i.castSucc.castSucc, h_mod F_end i.castSucc.succ)) =
              List.ofFn fun i : Fin j ↦
                (t i.castSucc.castSucc.succ - t i.castSucc.castSucc.castSucc,
                  h i.castSucc.castSucc.succ) :=
            congrArg List.ofFn (funext fun i ↦ Prod.ext
              (by dsimp only [t']; rw [← Fin.succ_castSucc])
              (by dsimp only [h_mod, h']
                  have hne : i.castSucc.succ ≠ Fin.last (j + 1) := by
                    rw [← Fin.succ_last]
                    exact (Fin.succ_lt_succ_iff.mpr (Fin.castSucc_lt_last i)).ne
                  rw [Function.update_of_ne hne, ← Fin.succ_castSucc]))
          have hpair₁ : (t' (Fin.last j).succ - t' (Fin.last j).castSucc,
              h_mod F_end (Fin.last j).succ) =
              (t (Fin.last j).castSucc.succ - t (Fin.last j).castSucc.castSucc,
                h (Fin.last j).castSucc.succ * F_end) := Prod.ext
            (by dsimp only [t']; rw [← Fin.succ_castSucc])
            (by dsimp only [h_mod, h']
                rw [Fin.succ_last, Function.update_self, ← Fin.succ_last, ← Fin.succ_castSucc])
          have hpair₂ : (t (Fin.last (j + 1)).succ - t (Fin.last (j + 1)).castSucc,
              h (Fin.last (j + 1)).succ) = (u₀, h (Fin.last (j + 2))) := Prod.ext
            (by dsimp only [u₀, s, t']; rw [Fin.succ_last]) (by rw [Fin.succ_last])
          rw [hinit_list, hpair₁, hpair₂]
          exact (semigroupChain_append_pair S _ _ _ _ _).symm
      rw [hexpect_eq] at hstep
      refine hstep.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      rw [hsu₀]; exact (Fin.prod_univ_castSucc fun i ↦ h i (η N (Y N (t i) ω))).symm

/-- **Non-monotone time-tuple corollary of Ethier–Kurtz fidi convergence**: for an arbitrary
(not necessarily ordered) tuple of times `t : Fin m → ℝ≥0`, finite-dimensional expectations
converge to `semigroupFidiExpect` evaluated along the sorting permutation `Tuple.sort t`. -/
theorem tendsto_fidi_of_dynkin_L1_approx_nonmonotone
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → E)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure E)
    (hinit : ∀ f : C(E, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (η N (Y N 0 ω)) ∂P N) atTop (𝓝 (∫ x, f x ∂(ν₀ : Measure E))))
    (hdynkin : ∀ (ψ : C(E, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |g_N N (Y N u.toNNReal ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u.toNNReal ω))| ∂P N) atTop (𝓝 0) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) (h : Fin m → C(E, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N (t i) ω))) ∂P N) atTop
      (𝓝 (semigroupFidiExpect S ν₀ m (t ∘ Tuple.sort t) (h ∘ Tuple.sort t))) := by
  have hmono := tendsto_fidi_of_dynkin_L1_approx P Y η hη_meas S hcore ν₀ hinit hdynkin
    m (t ∘ Tuple.sort t) (Tuple.monotone_sort t) (h ∘ Tuple.sort t)
  refine hmono.congr fun N ↦ integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  exact Equiv.prod_comp (Tuple.sort t) fun i ↦ h i (η N (Y N (t i) ω))

/-- **Direct `E`-valued process specialization of Ethier–Kurtz fidi convergence**: when `X_N`
already takes values in the compact metric Borel space `E` (`η_N = id`), initial-law convergence
and core Dynkin `L¹`-approximation imply finite-dimensional convergence to `semigroupFidiExpect`. -/
theorem tendsto_fidi_of_dynkin_L1_approx_process
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (X : ∀ N, ℝ≥0 → Ω N → E)
    (hX_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ X N p.1 p.2))
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure E)
    (hinit : ∀ f : C(E, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (X N 0 ω) ∂P N) atTop (𝓝 (∫ x, f x ∂(ν₀ : Measure E))))
    (hdynkin : ∀ (ψ : C(E, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ℕ → E → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (X N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (X N u ω) - ψ (X N u ω)| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (X N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (X N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (X N u ω)| ∂P N) ≤ M_g) ∧
        Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
          ∫ ω, |g_N N (X N u.toNNReal ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (X N u.toNNReal ω)| ∂P N) atTop (𝓝 0) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (X N (r i) ω)) *
              (ψ_N N (X N s₂ ω) - ψ_N N (X N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (X N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) (ht : Monotone t) (h : Fin m → C(E, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, h i (X N (t i) ω)) ∂P N)
      atTop (𝓝 (semigroupFidiExpect S ν₀ m t h)) :=
  tendsto_fidi_of_dynkin_L1_approx P X (fun _ ↦ id) hX_meas S hcore ν₀ hinit hdynkin m t ht h

/-- **Pointwise-in-time `L¹` Dynkin approximation corollary**: if `∫ |g_N (Y_N u)| ≤ M_g`
uniformly on `u ∈ [0, T]` and `∫ |g_N (Y_N u) - (A ψ)(η_N (Y_N u))| → 0` for each `u ∈ (0, T]`,
dominated convergence on `(0, T]` yields the integrated `L¹` condition and hence fidi convergence
to `semigroupFidiExpect`. -/
theorem tendsto_fidi_of_dynkin_pointwise_approx
    {E : Type*} [MetricSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω E_N : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (Y : ∀ N, ℝ≥0 → Ω N → E_N N) (η : ∀ N, E_N N → E)
    (hη_meas : ∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ η N (Y N p.1 p.2)))
    (S : ContractionSemigroup C(E, ℝ)) {D : Submodule ℝ C(E, ℝ)}
    (hcore : S.toStronglyContinuousSemigroup.generator.HasCore D)
    (ν₀ : ProbabilityMeasure E)
    (hinit : ∀ f : C(E, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (η N (Y N 0 ω)) ∂P N) atTop (𝓝 (∫ x, f x ∂(ν₀ : Measure E))))
    (hdynkin_pt : ∀ (ψ : C(E, ℝ)) (hψ : ψ ∈ D) (T : ℝ≥0),
      ∃ (ψ_N g_N : ∀ N, E_N N → ℝ) (M_g : ℝ),
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ ψ_N N (Y N u ω)) (P N)) ∧
        (∀ u ∈ Icc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |ψ_N N (Y N u ω) - ψ (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        (∀ N, Measurable (fun p : ℝ≥0 × Ω N ↦ g_N N (Y N p.1 p.2))) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, Integrable (fun ω ↦ g_N N (Y N u ω)) (P N)) ∧
        (∀ N, ∀ u ∈ Icc (0 : ℝ≥0) T, (∫ ω, |g_N N (Y N u ω)| ∂P N) ≤ M_g) ∧
        (∀ u ∈ Ioc (0 : ℝ≥0) T,
          Tendsto (fun N ↦ ∫ ω, |g_N N (Y N u ω) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
              (η N (Y N u ω))| ∂P N) atTop (𝓝 0)) ∧
        ∀ (k : ℕ) (r : Fin k → ℝ≥0) (s₁ s₂ : ℝ≥0),
          (∀ i, r i ≤ s₁) → s₁ ≤ s₂ → s₂ ≤ T → ∀ f : Fin k → C(E, ℝ),
            Tendsto (fun N ↦ ∫ ω, (∏ i, f i (η N (Y N (r i) ω))) *
              (ψ_N N (Y N s₂ ω) - ψ_N N (Y N s₁ ω) -
                ∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N N (Y N u.toNNReal ω)) ∂P N) atTop (𝓝 0))
    (m : ℕ) (t : Fin m → ℝ≥0) (ht : Monotone t) (h : Fin m → C(E, ℝ)) :
    Tendsto (fun N ↦ ∫ ω, (∏ i, h i (η N (Y N (t i) ω))) ∂P N)
      atTop (𝓝 (semigroupFidiExpect S ν₀ m t h)) := by
  refine tendsto_fidi_of_dynkin_L1_approx P Y η hη_meas S hcore ν₀ hinit
    (fun ψ hψ T ↦ ?_) m t ht h
  obtain ⟨ψ_N, g_N, M_g, hψ_int, hψ_L1, hg_m, hg_int, hg_bdd, hg_pt, hmart⟩ :=
    hdynkin_pt ψ hψ T
  refine ⟨ψ_N, g_N, M_g, hψ_int, hψ_L1, hg_m, hg_int, hg_bdd, ?_, hmart⟩
  let g := S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩
  suffices Tendsto (fun N ↦ ∫ u in (0 : ℝ)..(T : ℝ),
      ∫ ω, |g_N N (Y N u.toNNReal ω) - g (η N (Y N u.toNNReal ω))| ∂P N)
      atTop (𝓝 (∫ _ in (0 : ℝ)..(T : ℝ), (0 : ℝ))) by
    simpa only [intervalIntegral.integral_zero] using this
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ max M_g 0 + ‖g‖) ?_ ?_ intervalIntegrable_const ?_
  · refine Eventually.of_forall fun N ↦ ?_
    have hm_to : Measurable (fun p : ℝ × Ω N ↦ (p.1.toNNReal, p.2)) :=
      (continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd
    exact (continuous_abs.measurable.comp (((hg_m N).comp hm_to).sub
      (g.continuous.measurable.comp ((hη_meas N).comp hm_to)))).stronglyMeasurable
      |>.integral_prod_right'.aestronglyMeasurable
  · refine Eventually.of_forall fun N ↦ Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le T.coe_nonneg] at hu
    have huT : u.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact integral_abs_sub_le_max_add_norm
      ((hη_meas N).comp (measurable_const.prodMk measurable_id))
      (hg_int N u.toNNReal huT) (hg_bdd N u.toNNReal huT)
  · refine Eventually.of_forall fun u hu ↦ ?_
    rw [uIoc_of_le T.coe_nonneg] at hu
    exact hg_pt u.toNNReal ⟨Real.toNNReal_pos.mpr hu.1, Real.toNNReal_le_iff_le_coe.mpr hu.2⟩

end EthierKurtz

/-! ### 5. Positive and hypothesis-sharpness witnesses on `unitInterval` -/

section Witnesses

open scoped unitInterval

private lemma id_unitInterval_hasCore :
    (ContractionSemigroup.id C(unitInterval, ℝ)).toStronglyContinuousSemigroup.generator.HasCore
      ⊤ := by
  rw [ContractionSemigroup.id_toStronglyContinuousSemigroup]
  exact (StronglyContinuousSemigroup.id C(unitInterval, ℝ)).hasCore_generator_of_dense_invariant
    (by rw [StronglyContinuousSemigroup.id_domain_eq_top]) dense_univ fun _ _ _ ↦ Submodule.mem_top

private lemma linearPMap_apply_of_eq_zero {X : Type*} [AddCommGroup X] [Module ℝ X]
    {A : X →ₗ.[ℝ] X} (hA : A = 0) (ψ : X) (hψ : ψ ∈ A.domain) : A ⟨ψ, hψ⟩ = 0 := by
  subst hA; exact LinearPMap.zero_apply _

private lemma id_unitInterval_generator_apply (ψ : C(unitInterval, ℝ))
    (hψ : ψ ∈ ((ContractionSemigroup.id C(unitInterval, ℝ))
      |>.toStronglyContinuousSemigroup.generator.domain)) :
    (ContractionSemigroup.id C(unitInterval, ℝ)).toStronglyContinuousSemigroup.generator
      ⟨ψ, hψ⟩ = 0 :=
  linearPMap_apply_of_eq_zero
    (by rw [ContractionSemigroup.id_toStronglyContinuousSemigroup]
        exact StronglyContinuousSemigroup.id_generator_eq_zero) ψ hψ

/-- **Positive witness on `unitInterval`**: for the identity contraction semigroup on
`C(unitInterval, ℝ)` with generator core `⊤` and initial law `diracProba 0`, the deterministic
sequence of distinct trajectories `X_N(t) ≡ 1 / (N + 1) ∈ (0, 1]` satisfies all hypotheses of
`tendsto_fidi_of_dynkin_L1_approx_process` and its finite-dimensional expectations converge to
`semigroupFidiExpect`. -/
theorem exists_fellerConvergence_unitInterval_witness :
    ∃ (P : ℕ → Measure Unit) (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : ℕ → ℝ≥0 → Unit → unitInterval)
      (S : ContractionSemigroup C(unitInterval, ℝ))
      (_ : S.toStronglyContinuousSemigroup.generator.HasCore ⊤)
      (ν₀ : ProbabilityMeasure unitInterval),
      (∀ N, X N 0 () ≠ 0) ∧
      (∀ N, Measurable (fun p : ℝ≥0 × Unit ↦ X N p.1 p.2)) ∧
      (∀ f : C(unitInterval, ℝ),
        Tendsto (fun N ↦ ∫ ω, f (X N 0 ω) ∂P N) atTop
          (𝓝 (∫ x, f x ∂(ν₀ : Measure unitInterval)))) ∧
      (∀ (m : ℕ) (t : Fin m → ℝ≥0), Monotone t → ∀ h : Fin m → C(unitInterval, ℝ),
        Tendsto (fun N ↦ ∫ ω, (∏ i, h i (X N (t i) ω)) ∂P N)
          atTop (𝓝 (semigroupFidiExpect S ν₀ m t h))) := by
  let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
  let xN : ℕ → unitInterval := fun N ↦ ⟨1 / ((N : ℝ) + 1), ⟨by positivity,
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by positivity)⟩⟩
  let X : ℕ → ℝ≥0 → Unit → unitInterval := fun N _ _ ↦ xN N
  let S : ContractionSemigroup C(unitInterval, ℝ) := ContractionSemigroup.id C(unitInterval, ℝ)
  let ν₀ : ProbabilityMeasure unitInterval := diracProba (0 : unitInterval)
  have hxN_ne : ∀ N, X N 0 () ≠ 0 := fun N h0 ↦
    (div_pos one_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1)).ne' (congrArg Subtype.val h0)
  have hX_meas : ∀ N, Measurable (fun p : ℝ≥0 × Unit ↦ X N p.1 p.2) := fun _ ↦ measurable_const
  have hxN_lim : Tendsto xN atTop (𝓝 (0 : unitInterval)) := by
    rw [tendsto_subtype_rng]; simpa using tendsto_one_div_add_atTop_nhds_zero_nat
  have hinit : ∀ f : C(unitInterval, ℝ), Tendsto (fun N ↦ ∫ ω, f (X N 0 ω) ∂P N) atTop
      (𝓝 (∫ x, f x ∂(ν₀ : Measure unitInterval))) := fun f ↦ by
    rw [show (∫ x, f x ∂(ν₀ : Measure unitInterval)) = f 0 by simp [ν₀, diracProba]]
    exact ((f.continuous.tendsto 0).comp hxN_lim).congr fun N ↦ by simp [P, X]
  refine ⟨P, fun _ ↦ Measure.dirac.isProbabilityMeasure, X, S, id_unitInterval_hasCore, ν₀,
    hxN_ne, hX_meas, hinit, fun m t ht h ↦ ?_⟩
  exact tendsto_fidi_of_dynkin_L1_approx_process P X hX_meas S id_unitInterval_hasCore ν₀ hinit
    (fun ψ _ _ ↦ ⟨fun _ ↦ ψ, fun _ _ ↦ 0, 0, fun N _ _ ↦ integrable_const (ψ (xN N)),
      fun _ _ ↦ by simp [P, X], fun _ ↦ measurable_const, fun _ _ _ ↦ integrable_const 0,
      fun _ _ _ ↦ by simp [P], by simp [S, id_unitInterval_generator_apply ψ _, P],
      fun _ _ _ _ _ _ _ _ ↦ by simp [P, X]⟩) m t ht h

/-- **Hypothesis-sharpness witness on `unitInterval`**: if initial-law convergence is dropped
(`X_N(t) ≡ 1` while `ν₀ = diracProba 0`), the core Dynkin condition holds with identically zero
error for every `ψ ∈ ⊤`, yet one-point expectations fail to converge to
`semigroupFidiExpect S ν₀`. -/
theorem exists_fellerConvergence_unitInterval_sharpness_witness :
    ∃ (P : ℕ → Measure Unit) (_ : ∀ N, IsProbabilityMeasure (P N))
      (X : ℕ → ℝ≥0 → Unit → unitInterval)
      (S : ContractionSemigroup C(unitInterval, ℝ))
      (hcore : S.toStronglyContinuousSemigroup.generator.HasCore ⊤)
      (ν₀ : ProbabilityMeasure unitInterval)
      (h : Fin 1 → C(unitInterval, ℝ)),
      (∀ N, Measurable (fun p : ℝ≥0 × Unit ↦ X N p.1 p.2)) ∧
      (∀ (ψ : C(unitInterval, ℝ)) (hψ : ψ ∈ (⊤ : Submodule ℝ C(unitInterval, ℝ))) (_ : ℝ≥0),
        ∃ (ψ_N g_N : ℕ → unitInterval → ℝ),
          (∀ N u, |ψ_N N (X N u ()) - ψ (X N u ())| = 0) ∧
          (∀ N u, |g_N N (X N u ()) -
            S.toStronglyContinuousSemigroup.generator ⟨ψ, hcore.le_domain hψ⟩ (X N u ())| = 0) ∧
          ∀ s₁ s₂ : ℝ≥0, ψ_N 0 (X 0 s₂ ()) - ψ_N 0 (X 0 s₁ ()) -
            (∫ u in (s₁ : ℝ)..(s₂ : ℝ), g_N 0 (X 0 u.toNNReal ())) = 0) ∧
      ¬ Tendsto (fun N ↦ ∫ ω, (∏ i, h i (X N 0 ω)) ∂P N)
          atTop (𝓝 (semigroupFidiExpect S ν₀ 1 (fun _ ↦ 0) h)) := by
  let P : ℕ → Measure Unit := fun _ ↦ Measure.dirac ()
  let X : ℕ → ℝ≥0 → Unit → unitInterval := fun _ _ _ ↦ 1
  let S : ContractionSemigroup C(unitInterval, ℝ) := ContractionSemigroup.id C(unitInterval, ℝ)
  let ν₀ : ProbabilityMeasure unitInterval := diracProba (0 : unitInterval)
  let h : Fin 1 → C(unitInterval, ℝ) := fun _ ↦ ⟨Subtype.val, continuous_subtypeVal⟩
  refine ⟨P, fun _ ↦ Measure.dirac.isProbabilityMeasure, X, S, id_unitInterval_hasCore, ν₀, h,
    fun _ ↦ measurable_const, fun ψ _ _ ↦ ⟨fun _ ↦ ψ, fun _ _ ↦ 0, fun _ _ ↦ by simp,
      fun _ _ ↦ by simp [S, id_unitInterval_generator_apply ψ _], fun _ _ ↦ by simp [X]⟩, ?_⟩
  intro hlim
  have hLHS : (fun N ↦ ∫ ω, (∏ i, h i (X N 0 ω)) ∂P N) = fun _ ↦ (1 : ℝ) := by
    funext N; simp [P, X, h]
  have hRHS : semigroupFidiExpect S ν₀ 1 (fun _ ↦ 0) h = 0 := by
    rw [semigroupFidiExpect_succ]; simp [List.ofFn_zero, S, ν₀, diracProba, h]
  rw [hLHS, hRHS] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Witnesses

end ProbabilityTheory
