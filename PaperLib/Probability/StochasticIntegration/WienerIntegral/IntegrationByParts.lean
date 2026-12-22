module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic

import TauCeti.Probability.Finance.SimpleStrategy.Refinement

/-!
# Mean-Square $C^1$ Integration by Parts and Ornstein–Uhlenbeck Variance

Building on the Paley–Wiener–Zygmund real linear isometry `IsPreBrownianReal.wienerIntegralL2`
from `PaperLib.Probability.StochasticIntegration.WienerIntegral.Basic`, this module proves
that smooth $C^1(\mathbb{R})$ integrands obey a mean-square integration-by-parts identity against
the `L²(P)`-valued Brownian curve `u ↦ hB.toL2 u.toNNReal`, derives the exact Ornstein–Uhlenbeck
exponential damping variance `(1 - exp (-2 * θ * T)) / (2 * θ)`, and constructs `[Nontrivial]`
positive and negative independence witnesses on `stdWienerInfinitePi`.

## Main declarations

* `ProbabilityTheory.IsPreBrownianReal.memLp_continuous_timeMeasure`: continuous functions on
  `ℝ≥0` belong to `MemLp · 2 (timeMeasure T)` on every finite horizon `T : ℝ≥0`.
* `ProbabilityTheory.IsPreBrownianReal.wienerIntegralL2_contDiff_eq_sub_intervalIntegral`:
  mean-square $C^1(\mathbb{R})$ integration-by-parts formula in `Lp ℝ 2 P`.
* `ProbabilityTheory.IsPreBrownianReal.norm_wienerIntegralL2_ornsteinUhlenbeck_sq`,
  `ProbabilityTheory.IsPreBrownianReal.variance_wienerIntegralL2_ornsteinUhlenbeck`: exact
  Ornstein–Uhlenbeck damping variance `(1 - exp (-2 * θ * T)) / (2 * θ)`.
* `ProbabilityTheory.exists_wienerIntegralL2_orthogonal_indep_and_nonindep_witness`: active
  `[Nontrivial]` positive and negative independence witnesses on `stdWienerInfinitePi`.

## References

* Christopher W. Curtis, David M. Bortz, *Weak-form Extended Dynamic Mode Decomposition*,
  arXiv:2607.25950 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability TauCeti.Finance
open scoped NNReal ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

namespace IsPreBrownianReal

/-! ### Mean-square $C^1$ integration by parts and Ornstein–Uhlenbeck damping variance -/

section IntegrationByPartsAndOU

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- Every continuous function on `ℝ≥0` defines an element of `MemLp · 2 (timeMeasure T)` on each
finite horizon `T : ℝ≥0`. -/
theorem memLp_continuous_timeMeasure (T : ℝ≥0) {g : ℝ≥0 → ℝ} (hg : Continuous g) :
    MemLp g 2 (timeMeasure T) :=
  hg.memLp_timeMeasure 2 T

private lemma sum_smul_sub_eq_by_parts {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (X : ℕ → E) (hX0 : X 0 = 0) (M : ℕ) :
    ∑ k ∈ Finset.range M, a (k + 1) • (X (k + 1) - X k) =
      a M • X M - ∑ k ∈ Finset.range M, (a (k + 1) - a k) • X k := by
  induction M with
  | zero => simp [hX0]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp only [smul_sub, sub_smul]
    abel

private lemma tau_equidistant_end (T : ℝ≥0) (m : ℕ) :
    ((m + 1 : ℕ) : ℝ≥0) * T / (m + 1) = T := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  ext
  simp only [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add, NNReal.coe_one,
    Nat.cast_add, Nat.cast_one]
  exact mul_div_cancel_left₀ (T : ℝ) hm

private lemma tendsto_rightStep_Lp_of_continuous {T : ℝ≥0} (hT : 0 < T)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {φLp : Lp ℝ 2 (timeMeasure T)}
    (hφLp : ⇑φLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ φ s) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc ((k : ℝ≥0) * T / (m + 1)) (((k + 1 : ℕ) : ℝ≥0) * T / (m + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (((k + 1 : ℕ) : ℝ≥0) * T / (m + 1))))
      atTop (𝓝 φLp) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * T / (m + 1)
  let hstep_Lp : ℕ → Lp ℝ 2 (timeMeasure T) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1)))
  change Tendsto hstep_Lp atTop (𝓝 φLp)
  have hφ_uc : UniformContinuousOn φ (Icc 0 (T : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * Real.sqrt T)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hφ_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hφ_uc η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (T : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast (hm.trans (Nat.le_succ m))
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = T := tau_equidistant_end T m
  have hcoe_step : ⇑(hstep_Lp m) =ᵐ[timeMeasure T]
      fun s ↦ ∑ k ∈ Finset.range M,
        (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ φ (τ m (k + 1))) s := by
    have hcoe := Lp.coeFn_finsetSum (s := Finset.range M) (fun k ↦
      indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1))))
    have ht : ∀ᶠ s in ae (timeMeasure T), ∀ k ∈ Finset.range M,
        indicatorConstLp (μ := timeMeasure T) 2 (s := Ioc (τ m k) (τ m (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1))) s =
          (Ioc (τ m k) (τ m (k + 1))).indicator (fun _ ↦ φ (τ m (k + 1))) s :=
      eventually_all_finset (Finset.range M) |>.mpr fun k _ ↦ indicatorConstLp_coeFn
    filter_upwards [hcoe, ht] with s hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
  have hae_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
    rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
  have hae_sq : ∀ᵐ s ∂timeMeasure T,
      ⟪(hstep_Lp m - φLp : Lp ℝ 2 (timeMeasure T)) s,
        (hstep_Lp m - φLp : Lp ℝ 2 (timeMeasure T)) s⟫_ℝ ≤ η ^ 2 := by
    filter_upwards [Lp.coeFn_sub (hstep_Lp m) φLp, hcoe_step, hφLp, hae_Ioc]
      with s hsub hs_step hs_φ hs_mem
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hs_step, hs_φ]
    have hs_mem' : s ∈ Ioc (τ m 0) (τ m M) := by rwa [hτ0, hτM]
    obtain ⟨k, hkM, hsk⟩ := TauCeti.exists_lt_mem_Ioc_of_mem_Ioc hs_mem'
    have hsh : (∑ j ∈ Finset.range M,
        (Ioc (τ m j) (τ m (j + 1))).indicator (fun _ ↦ φ (τ m (j + 1))) s) =
        φ (τ m (k + 1)) := by
      simpa only [simpleHolding_def] using
        simpleHolding_of_mem_Ioc (Ω := Unit) (a := fun j _ ↦ φ (τ m (j + 1)))
          (hτ_mono.monotoneOn _) hkM hsk ()
    rw [hsh]
    have hs_Icc : (s : ℝ) ∈ Icc 0 (T : ℝ) := ⟨s.coe_nonneg, by exact_mod_cast hs_mem.2⟩
    have hτk1_Icc : (τ m (k + 1) : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨(τ m (k + 1)).coe_nonneg, by
        rw [← hτM]; exact_mod_cast hτ_mono (Nat.succ_le_of_lt hkM)⟩
    have hdist_sk : dist (τ m (k + 1) : ℝ) (s : ℝ) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hsk.2))]
      have hstep_len : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (T : ℝ) / M := by
        simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
          NNReal.coe_one, Nat.cast_add, Nat.cast_one]
        ring
      have hlt_k : (τ m k : ℝ) < s := by exact_mod_cast hsk.1
      linarith
    have hlt_η : |φ (τ m (k + 1)) - φ s| < η := by
      simpa only [Real.dist_eq] using hδ _ hτk1_Icc _ hs_Icc hdist_sk
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hlt_η.le 2
  rw [dist_eq_norm]
  have hsq_le : ‖hstep_Lp m - φLp‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ s, ⟪(hstep_Lp m - φLp) s, (hstep_Lp m - φLp) s⟫_ℝ ∂timeMeasure T
      _ ≤ ∫ _, η ^ 2 ∂timeMeasure T :=
        integral_mono_ae (L2.integrable_inner _ _) (integrable_const _) hae_sq
      _ = (T : ℝ) * η ^ 2 := by
        rw [integral_const, smul_eq_mul, measureReal_def, timeMeasure_univ, ENNReal.coe_toReal]
      _ = (ε / 2) ^ 2 := by
        dsimp only [η]
        rw [div_pow, mul_pow, Real.sq_sqrt T.coe_nonneg]
        field_simp
  have hnorm_le : ‖hstep_Lp m - φLp‖ ≤ ε / 2 := by
    have h1 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  linarith

private lemma tendsto_sum_sub_smul_toL2_intervalIntegral (hB : IsPreBrownianReal B P)
    {T : ℝ≥0} (hT : 0 < T) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
      (φ ((((k + 1 : ℕ) : ℝ≥0) * T / (m + 1) : ℝ≥0) : ℝ) -
        φ (((k : ℝ≥0) * T / (m + 1) : ℝ≥0) : ℝ)) •
        hB.toL2 ((k : ℝ≥0) * T / (m + 1)))
      atTop (𝓝 (∫ u in (0 : ℝ)..T, deriv φ u • hB.toL2 u.toNNReal)) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * T / (m + 1)
  let F : ℝ → Lp ℝ 2 P := fun u ↦ deriv φ u • hB.toL2 u.toNNReal
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  have hF_cont : Continuous F := hφ'.smul hB.continuous_toL2_toNNReal
  have hKcpt : IsCompact (deriv φ '' Icc (0 : ℝ) T) := isCompact_Icc.image hφ'
  obtain ⟨Cφ', hCφ'⟩ := hKcpt.isBounded.exists_norm_le
  have hB_uc : UniformContinuousOn (fun u : ℝ ↦ hB.toL2 u.toNNReal) (Icc 0 (T : ℝ)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hB.continuous_toL2_toNNReal.continuousOn
  change Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range (m + 1),
    (φ (τ m (k + 1)) - φ (τ m k)) • hB.toL2 (τ m k)) atTop (𝓝 (∫ u in (0 : ℝ)..T, F u))
  rw [Metric.tendsto_nhds]
  intro ε hε
  let K : ℝ := max Cφ' 0 + 1
  have hK_pos : 0 < K := by positivity
  have hε_rad : 0 < ε / (2 * K * T) := div_pos hε (by positivity)
  rw [Metric.uniformContinuousOn_iff] at hB_uc
  obtain ⟨δ, hδ_pos, hδ⟩ := hB_uc (ε / (2 * K * T)) hε_rad
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / δ)
  filter_upwards [eventually_ge_atTop N] with m hm
  let M : ℕ := m + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hmesh : (T : ℝ) / M < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : (T : ℝ) < N * δ := (div_lt_iff₀ hδ_pos).mp hN
    have h2 : (N : ℝ) ≤ M := by exact_mod_cast (hm.trans (Nat.le_succ m))
    exact h1.trans_le (by nlinarith)
  have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
  have hτ0 : τ m 0 = 0 := by simp [τ]
  have hτM : τ m M = T := tau_equidistant_end T m
  have hterm_int (k : ℕ) :
      (φ (τ m (k + 1)) - φ (τ m k)) • hB.toL2 (τ m k) =
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k) := by
    have hftc : ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u =
        φ (τ m (k + 1)) - φ (τ m k) :=
      intervalIntegral.integral_deriv_eq_sub
        (fun u _ ↦ (hφ.differentiable one_ne_zero) u)
        (hφ'.intervalIntegrable _ _)
    rw [← hftc, intervalIntegral.integral_smul_const]
  have hsum_int :
      (∑ k ∈ Finset.range M, (φ (τ m (k + 1)) - φ (τ m k)) • hB.toL2 (τ m k)) =
        ∑ k ∈ Finset.range M,
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k) :=
    Finset.sum_congr rfl fun k _ ↦ hterm_int k
  have htarget_split : (∫ u in (0 : ℝ)..T, F u) =
      ∑ k ∈ Finset.range M, ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u := by
    have h0_coe : ((0 : ℝ)) = (τ m 0 : ℝ) := by simp [hτ0]
    have hM_coe : ((T : ℝ)) = (τ m M : ℝ) := by simp [hτM]
    rw [h0_coe, hM_coe]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (a := fun k ↦ (τ m k : ℝ)) fun k _ ↦ hF_cont.intervalIntegrable _ _).symm
  rw [dist_eq_norm]
  change ‖(∑ k ∈ Finset.range M, (φ (τ m (k + 1)) - φ (τ m k)) • hB.toL2 (τ m k)) -
    ∫ u in (0 : ℝ)..T, F u‖ < ε
  rw [hsum_int, htarget_split, ← Finset.sum_sub_distrib]
  have hcell_bound (k : ℕ) (hk : k ∈ Finset.range M) :
      ‖(∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k)) -
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u‖ ≤
        (ε / (2 * T)) * ((τ m (k + 1) : ℝ) - (τ m k : ℝ)) := by
    have hkM : k < M := Finset.mem_range.mp hk
    have hk_le : (τ m k : ℝ) ≤ (τ m (k + 1) : ℝ) := by exact_mod_cast hτ_mono (Nat.le_succ k)
    have hint_diff :
        (∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k)) -
          (∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u) =
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ),
            (deriv φ u • hB.toL2 (τ m k) - F u) :=
      (intervalIntegral.integral_sub
        (f := fun u ↦ deriv φ u • hB.toL2 (τ m k)) (g := F)
        ((hφ'.smul continuous_const).intervalIntegrable _ _)
        (hF_cont.intervalIntegrable _ _)).symm
    rw [hint_diff, ← abs_of_nonneg (sub_nonneg.mpr hk_le)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro u hu
    rw [uIoc_of_le hk_le] at hu
    have hk1_T : (τ m (k + 1) : ℝ) ≤ T := by
      rw [← hτM]; exact_mod_cast hτ_mono hkM
    have hτk_Icc : (τ m k : ℝ) ∈ Icc 0 (T : ℝ) :=
      ⟨(τ m k).coe_nonneg, hk_le.trans hk1_T⟩
    have hu_Icc : u ∈ Icc 0 (T : ℝ) := ⟨hτk_Icc.1.trans hu.1.le, hu.2.trans hk1_T⟩
    have hdist_uk : dist (τ m k : ℝ) u < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu.1)]
      have hstep_len : (τ m (k + 1) : ℝ) - (τ m k : ℝ) = (T : ℝ) / M := by
        simp only [τ, M, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_add,
          NNReal.coe_one, Nat.cast_add, Nat.cast_one]
        ring
      exact (sub_le_sub_right hu.2 _).trans_lt (hstep_len ▸ hmesh)
    have hB_diff : ‖hB.toL2 (τ m k) - hB.toL2 u.toNNReal‖ < ε / (2 * K * T) := by
      have htnn : ((τ m k : ℝ)).toNNReal = τ m k := Real.toNNReal_coe
      simpa only [dist_eq_norm, htnn] using hδ _ hτk_Icc _ hu_Icc hdist_uk
    have hφ'_le : ‖deriv φ u‖ ≤ K := by
      have h1 : ‖deriv φ u‖ ≤ Cφ' := hCφ' (deriv φ u) ⟨u, hu_Icc, rfl⟩
      have h2 : Cφ' ≤ max Cφ' 0 := le_max_left _ _
      linarith
    dsimp only [F]
    rw [← smul_sub, norm_smul]
    calc ‖deriv φ u‖ * ‖hB.toL2 (τ m k) - hB.toL2 u.toNNReal‖
      _ ≤ K * (ε / (2 * K * T)) :=
        mul_le_mul hφ'_le hB_diff.le (norm_nonneg _) hK_pos.le
      _ = ε / (2 * T) := by field_simp
  calc ‖∑ k ∈ Finset.range M,
      ((∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k)) -
        ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u)‖
    _ ≤ ∑ k ∈ Finset.range M,
        ‖(∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), deriv φ u • hB.toL2 (τ m k)) -
          ∫ u in (τ m k : ℝ)..(τ m (k + 1) : ℝ), F u‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range M, (ε / (2 * T)) * ((τ m (k + 1) : ℝ) - (τ m k : ℝ)) :=
      Finset.sum_le_sum hcell_bound
    _ = (ε / (2 * T)) * ((τ m M : ℝ) - (τ m 0 : ℝ)) := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (τ m k : ℝ))]
    _ = ε / 2 := by
      rw [hτM, hτ0, NNReal.coe_zero, sub_zero]
      field_simp
    _ < ε := by linarith

/-- **Mean-square $C^1(\mathbb{R})$ integration by parts for the Paley–Wiener–Zygmund integral**:
for any `φ : ℝ → ℝ` with `ContDiff ℝ 1 φ` and any `φLp : Lp ℝ 2 (timeMeasure T)` representing
`s ↦ φ s` almost everywhere under `timeMeasure T`,
`hB.wienerIntegralL2 T φLp = φ T • hB.toL2 T - ∫ u in (0 : ℝ)..T, deriv φ u • hB.toL2 u.toNNReal`
in `Lp ℝ 2 P`. -/
theorem wienerIntegralL2_contDiff_eq_sub_intervalIntegral (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) {φLp : Lp ℝ 2 (timeMeasure T)}
    (hφLp : ⇑φLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ φ s) :
    hB.wienerIntegralL2 T φLp =
      φ T • hB.toL2 T - ∫ u in (0 : ℝ)..T, deriv φ u • hB.toL2 u.toNNReal := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with rfl | hT
  · rw [hB.wienerIntegralL2_zero, NNReal.coe_zero, intervalIntegral.integral_same,
      hB.toL2_zero, smul_zero, sub_zero]
  let τ : ℕ → ℕ → ℝ≥0 := fun m k ↦ (k : ℝ≥0) * T / (m + 1)
  let hstep_Lp : ℕ → Lp ℝ 2 (timeMeasure T) := fun m ↦
    ∑ k ∈ Finset.range (m + 1),
      indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1)))
  have htend_wiener : Tendsto (fun m ↦ hB.wienerIntegralL2 T (hstep_Lp m)) atTop
      (𝓝 (hB.wienerIntegralL2 T φLp)) :=
    ((hB.wienerIntegralL2 T).continuous.tendsto φLp).comp
      (tendsto_rightStep_Lp_of_continuous hT hφ.continuous hφLp)
  have hstep_wiener (m : ℕ) :
      hB.wienerIntegralL2 T (hstep_Lp m) =
        φ T • hB.toL2 T -
          ∑ k ∈ Finset.range (m + 1),
            (φ (τ m (k + 1)) - φ (τ m k)) • hB.toL2 (τ m k) := by
    let M : ℕ := m + 1
    have hτ_mono : Monotone (τ m) := fun i j hij ↦ by dsimp only [τ]; gcongr
    have hτ0 : τ m 0 = 0 := by simp [τ]
    have hτM : τ m M = T := tau_equidistant_end T m
    change hB.wienerIntegralL2 T
      (∑ k ∈ Finset.range M, indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
        measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1)))) = _
    rw [map_sum]
    have hterms : (∑ k ∈ Finset.range M,
        hB.wienerIntegralL2 T (indicatorConstLp 2 (s := Ioc (τ m k) (τ m (k + 1)))
          measurableSet_Ioc (measure_ne_top _ _) (φ (τ m (k + 1))))) =
        ∑ k ∈ Finset.range M,
          φ (τ m (k + 1)) • (hB.toL2 (τ m (k + 1)) - hB.toL2 (τ m k)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkM : k < M := Finset.mem_range.mp hk
      have hk1_le : τ m (k + 1) ≤ T := by rw [← hτM]; exact hτ_mono hkM
      have hk_le : τ m k ≤ T := (hτ_mono (Nat.le_succ k)).trans hk1_le
      rw [hB.wienerIntegralL2_indicatorConstLp_Ioc_of_le T (hτ_mono (Nat.le_succ k)),
        min_eq_left hk1_le, min_eq_left hk_le]
    rw [hterms, sum_smul_sub_eq_by_parts (fun k ↦ φ (τ m k)) (fun k ↦ hB.toL2 (τ m k))
      (by rw [hτ0, hB.toL2_zero]) M, hτM]
  have htend_rhs : Tendsto (fun m ↦ hB.wienerIntegralL2 T (hstep_Lp m)) atTop
      (𝓝 (φ T • hB.toL2 T - ∫ u in (0 : ℝ)..T, deriv φ u • hB.toL2 u.toNNReal)) := by
    simp_rw [hstep_wiener]
    exact tendsto_const_nhds.sub (hB.tendsto_sum_sub_smul_toL2_intervalIntegral hT hφ)
  exact tendsto_nhds_unique htend_wiener htend_rhs

/-- **Ornstein–Uhlenbeck damping variance**: for any nonzero damping rate `θ ≠ 0` (in particular
for any `θ > 0`) and horizon `T : ℝ≥0`, the exponential damping kernel
`s ↦ exp (-θ * (T - s))` has squared Wiener-integral `L²(P)` norm
`(1 - exp (-2 * θ * T)) / (2 * θ)`. -/
theorem norm_wienerIntegralL2_ornsteinUhlenbeck_sq (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {θ : ℝ} (hθ : θ ≠ 0) {kLp : Lp ℝ 2 (timeMeasure T)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ Real.exp (-θ * ((T : ℝ) - s))) :
    ‖hB.wienerIntegralL2 T kLp‖ ^ 2 = (1 - Real.exp (-2 * θ * T)) / (2 * θ) := by
  rw [hB.norm_wienerIntegralL2, ← real_inner_self_eq_norm_sq, L2.inner_def]
  have hae : (fun s ↦ ⟪kLp s, kLp s⟫_ℝ) =ᵐ[timeMeasure T]
      fun s : ℝ≥0 ↦ Real.exp (2 * θ * (s : ℝ) - 2 * θ * T) := by
    filter_upwards [hkLp] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, ← Real.exp_add]
    congr 1
    ring
  rw [integral_congr_ae hae, integral_timeMeasure]
  have hcongr : ∫ r in (0 : ℝ)..T, Real.exp (2 * θ * (r.toNNReal : ℝ) - 2 * θ * T) =
      ∫ u in (0 : ℝ)..T, Real.exp (2 * θ * u - 2 * θ * T) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le T.coe_nonneg] at hu
      rw [Real.coe_toNNReal u hu.1]
  rw [hcongr]
  have h2θ : 2 * θ ≠ 0 := mul_ne_zero two_ne_zero hθ
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) T,
      HasDerivAt (fun x ↦ Real.exp (2 * θ * x - 2 * θ * T) / (2 * θ))
        (Real.exp (2 * θ * u - 2 * θ * T)) u := by
    intro u _
    have hd : HasDerivAt (fun x ↦ 2 * θ * x - 2 * θ * T) (2 * θ) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * θ)).sub_const (2 * θ * T)
    have hexp : HasDerivAt (fun x ↦ Real.exp (2 * θ * x - 2 * θ * T))
        (Real.exp (2 * θ * u - 2 * θ * T) * (2 * θ)) u :=
      hd.exp
    simpa [mul_div_cancel_right₀ _ h2θ] using hexp.div_const (2 * θ)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h1 : 2 * θ * (T : ℝ) - 2 * θ * T = 0 := by ring
  have h0 : 2 * θ * (0 : ℝ) - 2 * θ * T = -2 * θ * T := by ring
  rw [h1, h0, Real.exp_zero]
  ring

/-- **Ornstein–Uhlenbeck variance identity**: for any `θ ≠ 0` and `T : ℝ≥0`, the variance under `P`
of the Wiener integral of `s ↦ exp (-θ * (T - s))` equals `(1 - exp (-2 * θ * T)) / (2 * θ)`. -/
theorem variance_wienerIntegralL2_ornsteinUhlenbeck (hB : IsPreBrownianReal B P)
    (T : ℝ≥0) {θ : ℝ} (hθ : θ ≠ 0) {kLp : Lp ℝ 2 (timeMeasure T)}
    (hkLp : ⇑kLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ Real.exp (-θ * ((T : ℝ) - s))) :
    Var[hB.wienerIntegralL2 T kLp; P] = (1 - Real.exp (-2 * θ * T)) / (2 * θ) := by
  rw [hB.variance_wienerIntegralL2, ← hB.norm_wienerIntegralL2 T kLp,
    hB.norm_wienerIntegralL2_ornsteinUhlenbeck_sq T hθ hkLp]

end IntegrationByPartsAndOU

end IsPreBrownianReal

/-! ### Domain-authentic `[Nontrivial]` orthogonal independence and non-independence witnesses -/

section Witnesses

/-- **Active `[Nontrivial]` witness on `stdWienerInfinitePi` over `[0, 2]`**:
on the nontrivial canonical path-sequence space `ℕ → C(unitInterval, ℝ)` carrying standard Brownian
motion `gluedWienerProcess`, the step integrands `f = 1_{(0, 1]} + 1_{(1, 2]}` and
`g = 1_{(0, 1]} - 1_{(1, 2]}` in `Lp ℝ 2 (timeMeasure 2)` produce centered Gaussian Wiener
integrals of strictly positive variance `2` that are stochastically independent, whereas the Wiener
integrals of `f` and `h = 1_{(0, 1]}` are not independent. -/
theorem exists_wienerIntegralL2_orthogonal_indep_and_nonindep_witness :
    Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      ∃ f g h : Lp ℝ 2 (timeMeasure 2),
        ‖isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f‖ ^ 2 = 2 ∧
        ‖isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 g‖ ^ 2 = 2 ∧
        HasLaw (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f)
          (gaussianReal 0 2) stdWienerInfinitePi ∧
        IndepFun (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f)
          (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 g) stdWienerInfinitePi ∧
        ¬ IndepFun (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 f)
          (isPreBrownianReal_gluedWienerProcess.wienerIntegralL2 2 h) stdWienerInfinitePi := by
  have hnt : Nontrivial (ℕ → C(unitInterval, ℝ)) := by
    refine ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1, fun heq ↦ ?_⟩
    have heval := congrFun heq 0
    exact zero_ne_one (DFunLike.congr_fun heval 0)
  refine ⟨hnt, ?_⟩
  let e1 : Lp ℝ 2 (timeMeasure 2) :=
    indicatorConstLp 2 (s := Ioc 0 1) measurableSet_Ioc (measure_ne_top _ _) 1
  let e2 : Lp ℝ 2 (timeMeasure 2) :=
    indicatorConstLp 2 (s := Ioc 1 2) measurableSet_Ioc (measure_ne_top _ _) 1
  let f : Lp ℝ 2 (timeMeasure 2) := e1 + e2
  let g : Lp ℝ 2 (timeMeasure 2) := e1 - e2
  have he11 : ⟪e1, e1⟫_ℝ = 1 := by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc,
      inter_self, measureReal_def, timeMeasure_Ioc]
    norm_num
  have he22 : ⟪e2, e2⟫_ℝ = 1 := by
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc,
      inter_self, measureReal_def, timeMeasure_Ioc]
    norm_num
  have he12 : ⟪e1, e2⟫_ℝ = 0 := by
    have hdisj : Disjoint (Ioc (0 : ℝ≥0) 1) (Ioc 1 2) :=
      Set.disjoint_left.mpr fun s hs1 hs2 ↦ hs2.1.not_ge hs1.2
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one measurableSet_Ioc measurableSet_Ioc,
      hdisj.inter_eq, measureReal_empty]
  have he21 : ⟪e2, e1⟫_ℝ = 0 := by rw [real_inner_comm, he12]
  have hf_sq : ‖f‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [f, inner_add_left, inner_add_right, he11, he22, he12, he21]
    norm_num
  have hg_sq : ‖g‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [g, inner_sub_left, inner_sub_right, he11, he22, he12, he21]
    norm_num
  have hfg_orth : ⟪f, g⟫_ℝ = 0 := by
    simp only [f, g, inner_add_left, inner_sub_right, he11, he22, he12, he21]
    norm_num
  have hfe1_inner : ⟪f, e1⟫_ℝ = 1 := by
    simp only [f, inner_add_left, he11, he21]
    norm_num
  let hB := isPreBrownianReal_gluedWienerProcess
  have hf_nnnorm_sq : ‖f‖₊ ^ 2 = (2 : ℝ≥0) := by
    ext
    simpa only [NNReal.coe_pow, coe_nnNorm, NNReal.coe_ofNat] using hf_sq
  refine ⟨f, g, e1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB.norm_wienerIntegralL2, hf_sq]
  · rw [hB.norm_wienerIntegralL2, hg_sq]
  · simpa only [hf_nnnorm_sq] using hB.hasLaw_wienerIntegralL2 2 f
  · exact (hB.indepFun_wienerIntegralL2_iff 2 f g).mpr hfg_orth
  · rw [hB.indepFun_wienerIntegralL2_iff 2 f e1, hfe1_inner]
    exact one_ne_zero

end Witnesses

end ProbabilityTheory
