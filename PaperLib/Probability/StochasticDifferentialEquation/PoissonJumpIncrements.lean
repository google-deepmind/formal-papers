module

public import PaperLib.Probability.StochasticDifferentialEquation.PoissonJumpMoments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Increment Independence, Tail Moments, and Filtered Approximation for Poisson Jump SDEs

This module establishes foundational increment and measurability results for multi-channel
Poisson jump-driven stochastic differential equations on real Banach spaces:

1. **Pathwise non-anticipativity and filtered measurable approximation**
   (`ProbabilityTheory.multiPoissonJumpSDEFlow_congr_of_le`,
   `ProbabilityTheory.exists_filtered_measurable_flow_ae_eq`): the solution flow depends only on
   counting paths up to time $t$ and admits an $\mathcal{F}_t$-measurable modification agreeing
   $P$-almost surely with the sample-path solution.
2. **Increment $\sigma$-algebra independence and set-integral factorization**
   (`ProbabilityTheory.indepFun_of_isFilteredIndepPoisson_incr`,
   `ProbabilityTheory.setIntegral_of_isFilteredIndepPoisson_incr`,
   `ProbabilityTheory.setIntegral_mul_of_isFilteredIndepPoisson_incr`): any
   $\mathcal{F}_t$-measurable random variable is independent of functions of the forward increments
   $(N_k(s) - N_k(t))_{k \in \kappa}$ ($t \le s$), yielding exact product formulas over
   increment events.
3. **Pooled increment event probabilities and partition**
   (`ProbabilityTheory.measureReal_sum_sub_eq_zero`,
   `ProbabilityTheory.measureReal_sum_sub_eq_one`,
   `ProbabilityTheory.measureReal_sum_sub_eq_one_and_coord`,
   `ProbabilityTheory.measureReal_sum_sub_ge_one`,
   `ProbabilityTheory.measureReal_sum_sub_ge_two`,
   `ProbabilityTheory.sum_indicator_sum_sub_partition`): exact Poisson probabilities for zero,
   single-channel unit, and multi-jump increment events.
4. **Truncated Poisson exponential moments and small-step tail decay**
   (`ProbabilityTheory.integral_indicator_ge_one_exp_mul`,
   `ProbabilityTheory.integral_indicator_ge_two_exp_mul`,
   `ProbabilityTheory.tendsto_poisson_tail_exp_div`).

## Main declarations

* `ProbabilityTheory.multiPoissonJumpSDEFlow_congr_of_le`,
  `ProbabilityTheory.exists_filtered_measurable_flow_ae_eq`.
* `ProbabilityTheory.indepFun_of_isFilteredIndepPoisson_incr`,
  `ProbabilityTheory.setIntegral_of_isFilteredIndepPoisson_incr`,
  `ProbabilityTheory.setIntegral_mul_of_isFilteredIndepPoisson_incr`.
* `ProbabilityTheory.measureReal_sum_sub_eq_zero`, `ProbabilityTheory.measureReal_sum_sub_eq_one`,
  `ProbabilityTheory.measureReal_sum_sub_eq_one_and_coord`,
  `ProbabilityTheory.measureReal_sum_sub_ge_one`, `ProbabilityTheory.measureReal_sum_sub_ge_two`,
  `ProbabilityTheory.sum_indicator_sum_sub_partition`.
* `ProbabilityTheory.integral_indicator_ge_one_exp_mul`,
  `ProbabilityTheory.integral_indicator_ge_two_exp_mul`,
  `ProbabilityTheory.tendsto_poisson_tail_exp_div`.

## References

* Marc Weber, John Paul Strachan, Christian Ebenbauer, *A Poisson Jump-driven SDE Approach to
  Distributed Gradient Descent with Sparse Communication*, arXiv:2511.06379 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset Function Metric
open scoped ENNReal Nat NNReal Topology

namespace ProbabilityTheory

/-! ### Pathwise non-anticipativity and filtered measurable modification -/

section FilteredApproximation

private lemma jumpTimeSeq_congr_of_le {M₁ M₂ : ℝ≥0 → ℕ} {t₀ t : ℝ≥0}
    (hM : ∀ s ≤ t, M₁ s = M₂ s) (j : ℕ) :
    jumpTimeSeq M₁ t₀ t j = jumpTimeSeq M₂ t₀ t j := by
  rw [jumpTimeSeq_def, jumpTimeSeq_def]
  congr 1
  ext s
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · rintro (⟨hs, hle⟩ | rfl)
    · exact Or.inl ⟨hs, by rw [← hM t₀ (hs.1.trans hs.2), ← hM s hs.2]; exact hle⟩
    · exact Or.inr rfl
  · rintro (⟨hs, hle⟩ | rfl)
    · exact Or.inl ⟨hs, by rw [hM t₀ (hs.1.trans hs.2), hM s hs.2]; exact hle⟩
    · exact Or.inr rfl

/-- Non-anticipativity of `ProbabilityTheory.multiPoissonJumpSDEFlow`: if two counting path
families agree at $\omega$ on $[0, t]$ and $t_0 \le t$, their flows coincide at $(t, \omega)$. -/
theorem multiPoissonJumpSDEFlow_congr_of_le {Ω E κ : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Finite κ]
    {f : ℝ → E → E} (hfc : ∀ x : E, Continuous fun s ↦ f s x)
    {Lf : ℝ≥0} (hf_lip : ∀ s : ℝ, LipschitzWith Lf (f s))
    (g : κ → ℝ → E → E) (N₁ N₂ : κ → ℝ≥0 → Ω → ℕ)
    {t₀ t : ℝ≥0} (ht₀t : t₀ ≤ t) (x₀ : E) {ω : Ω}
    (hN : ∀ k : κ, ∀ s ≤ t, N₁ k s ω = N₂ k s ω) :
    multiPoissonJumpSDEFlow f g N₁ t₀ x₀ t ω = multiPoissonJumpSDEFlow f g N₂ t₀ x₀ t ω := by
  classical
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [multiPoissonJumpSDEFlow_def hfc hf_lip, multiPoissonJumpSDEFlow_def hfc hf_lip,
    ite_eq_left ht₀t, ite_eq_left ht₀t]
  dsimp only
  have hM : ∀ s ≤ t, (∑ k : κ, N₁ k s ω) = ∑ k : κ, N₂ k s ω := fun s hs ↦
    Finset.sum_congr rfl fun k _ ↦ hN k s hs
  have hτ : ∀ j, jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t j =
      jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t j :=
    fun j ↦ jumpTimeSeq_congr_of_le hM j
  have hm : (∑ k : κ, N₁ k t ω) - (∑ k : κ, N₁ k t₀ ω) =
      (∑ k : κ, N₂ k t ω) - (∑ k : κ, N₂ k t₀ ω) := by
    rw [hM t le_rfl, hM t₀ ht₀t]
  have hrec : ∀ j : ℕ,
      @Nat.rec (fun _ ↦ E) x₀ (fun i xi ↦
        let _ := Classical.propDecidable
        if h : ∃ k : κ, ∀ s < jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1),
            N₁ k s ω < N₁ k (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1)) ω then
          ODE.nonautonomousSolution f hfc hf_lip
              (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t i : ℝ) xi
              (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1) : ℝ) +
            g h.choose (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1) : ℝ)
              (ODE.nonautonomousSolution f hfc hf_lip
                (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t i : ℝ) xi
                (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1) : ℝ))
        else
          ODE.nonautonomousSolution f hfc hf_lip
            (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t i : ℝ) xi
            (jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1) : ℝ)) j =
      @Nat.rec (fun _ ↦ E) x₀ (fun i xi ↦
        let _ := Classical.propDecidable
        if h : ∃ k : κ, ∀ s < jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1),
            N₂ k s ω < N₂ k (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1)) ω then
          ODE.nonautonomousSolution f hfc hf_lip
              (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t i : ℝ) xi
              (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1) : ℝ) +
            g h.choose (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1) : ℝ)
              (ODE.nonautonomousSolution f hfc hf_lip
                (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t i : ℝ) xi
                (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1) : ℝ))
        else
          ODE.nonautonomousSolution f hfc hf_lip
            (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t i : ℝ) xi
            (jumpTimeSeq (fun s ↦ ∑ k : κ, N₂ k s ω) t₀ t (i + 1) : ℝ)) j := by
    intro j
    induction j with
    | zero => rfl
    | succ i ih =>
      dsimp only
      rw [ih, ← hτ i, ← hτ (i + 1)]
      set τ₂ := jumpTimeSeq (fun s ↦ ∑ k : κ, N₁ k s ω) t₀ t (i + 1)
      have hτ₂_le : τ₂ ≤ t := (jumpTimeSeq_mem_Icc _ ht₀t (i + 1)).2
      have hpred : (fun k : κ ↦ ∀ s < τ₂, N₁ k s ω < N₁ k τ₂ ω) =
          (fun k : κ ↦ ∀ s < τ₂, N₂ k s ω < N₂ k τ₂ ω) := by
        funext k
        exact propext (forall₂_congr fun s hs ↦ by
          rw [hN k s (le_trans (le_of_lt hs) hτ₂_le), hN k τ₂ hτ₂_le])
      by_cases h1 : ∃ k : κ, ∀ s < τ₂, N₁ k s ω < N₁ k τ₂ ω
      · have h2 : ∃ k : κ, ∀ s < τ₂, N₂ k s ω < N₂ k τ₂ ω := hpred ▸ h1
        rw [dite_eq_left h1, dite_eq_left h2]
        have hch : h1.choose = h2.choose := by
          let sel : {P : κ → Prop // ∃ k, P k} → κ := fun p ↦ p.property.choose
          have hsub : (⟨fun k ↦ ∀ s < τ₂, N₁ k s ω < N₁ k τ₂ ω, h1⟩ :
              {P : κ → Prop // ∃ k, P k}) =
              ⟨fun k ↦ ∀ s < τ₂, N₂ k s ω < N₂ k τ₂ ω, h2⟩ := Subtype.ext hpred
          exact congrArg sel hsub
        rw [hch]
      · have h2 : ¬ ∃ k : κ, ∀ s < τ₂, N₂ k s ω < N₂ k τ₂ ω := hpred ▸ h1
        rw [dite_eq_right h1, dite_eq_right h2]
  rw [hm]
  rw [hτ ((∑ k : κ, N₂ k t ω) - (∑ k : κ, N₂ k t₀ ω))]
  exact congrArg (fun z ↦ ODE.nonautonomousSolution f hfc hf_lip _ z (t : ℝ))
    (hrec ((∑ k : κ, N₂ k t ω) - (∑ k : κ, N₂ k t₀ ω)))

/-- Existence of an $\mathcal{F}_t$-measurable modification agreeing $P$-almost surely with
`ProbabilityTheory.multiPoissonJumpSDEFlow f g N t₀ x₀ t` when $t_0 \le t$. -/
theorem exists_filtered_measurable_flow_ae_eq {Ω E κ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [Finite κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {f : ℝ → E → E} {Lf Bf : ℝ≥0}
    (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ t x y, ‖f t x - f t y‖ ≤ Lf * ‖x - y‖)
    (hf_zero : ∀ t, ‖f t 0‖ ≤ Bf)
    {g : κ → ℝ → E → E} (hg_cont : ∀ k, Continuous (Function.uncurry (g k)))
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) (t₀ : ℝ≥0) (x₀ : E) {t : ℝ≥0} (ht₀t : t₀ ≤ t) :
    ∃ Y : Ω → E, Measurable[ℱ t] Y ∧
      ∀ᵐ ω ∂P, Y ω = multiPoissonJumpSDEFlow f g N t₀ x₀ t ω := by
  let idx : Option ℚ → ℝ≥0 := fun o ↦ Option.elim o t fun q ↦ min (Real.toNNReal (q : ℝ)) t
  have hidx_le : ∀ q : Option ℚ, idx q ≤ t := fun q ↦ by
    cases q with
    | none => exact le_rfl
    | some q => exact min_le_right _ _
  let f₀ : κ → Option ℚ → Ω → ENNReal := fun k q ω ↦
    ⨆ p : Option ℚ,
      if idx p ≤ idx q then ((min (N k (idx p) ω) (N k t ω) : ℕ) : ENNReal) else 0
  have hf₀_meas : ∀ k q, Measurable[ℱ t] (f₀ k q) := fun k q ↦ by
    refine Measurable.iSup fun p ↦ ?_
    by_cases hp : idx p ≤ idx q
    · simp only [hp, ite_true]
      have hm1 : Measurable[ℱ t] (N k (idx p)) :=
        ((hN.coord k).adapted (idx p)).mono (ℱ.mono (hidx_le p)) le_rfl
      have hm2 : Measurable[ℱ t] (N k t) := (hN.coord k).adapted t
      exact (measurable_of_countable _).comp (hm1.min hm2)
    · simp only [hp, ite_false]; exact measurable_const
  have hf₀_le_t : ∀ k q ω, f₀ k q ω ≤ (N k t ω : ENNReal) := fun k q ω ↦ by
    refine iSup_le fun p ↦ ?_
    split_ifs
    · exact Nat.cast_le.mpr (min_le_right _ _)
    · exact bot_le
  have hf₀_nat : ∀ k q ω, ∃ m : ℕ, m ≤ N k t ω ∧ f₀ k q ω = (m : ENNReal) := fun k q ω ↦ by
    classical
    have hex : ∃ m : ℕ, f₀ k q ω ≤ (m : ENNReal) := ⟨N k t ω, hf₀_le_t k q ω⟩
    let m := Nat.find hex
    have hm_le : f₀ k q ω ≤ (m : ENNReal) := Nat.find_spec hex
    have hm_t : m ≤ N k t ω := Nat.find_min' hex (hf₀_le_t k q ω)
    refine ⟨m, hm_t, le_antisymm hm_le ?_⟩
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [hm0]; simp
    · have hnot : ((m - 1 : ℕ) : ENNReal) < f₀ k q ω :=
        lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
      obtain ⟨p, hp⟩ := lt_iSup_iff.mp hnot
      refine le_trans ?_ (le_iSup_of_le p le_rfl)
      split_ifs at hp ⊢
      · exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hp; omega)
      · simp at hp
  let N' : κ → ℝ≥0 → Ω → ℕ := fun k s ω ↦
    if t ≤ s then N k t ω
    else Nat.floor (⨅ q : Option ℚ, if s < idx q then f₀ k q ω else ⊤).toReal
  have hN'_meas : ∀ k s, Measurable[ℱ t] (N' k s) := fun k s ↦ by
    by_cases hts : t ≤ s
    · simp only [N', hts, ite_true]
      exact (hN.coord k).adapted t
    · simp only [N', hts, ite_false]
      refine Nat.measurable_floor.comp (ENNReal.measurable_toReal.comp (Measurable.iInf fun q ↦ ?_))
      by_cases hsq : s < idx q
      · simp only [hsq, ite_true]; exact hf₀_meas k q
      · simp only [hsq, ite_false]; exact measurable_const
  have hN'_mono : ∀ k ω, Monotone (fun s ↦ N' k s ω) := fun k ω s₁ s₂ hs ↦ by
    dsimp only [N']
    by_cases hs₁ : t ≤ s₁
    · have hs₂ : t ≤ s₂ := hs₁.trans hs
      simp [hs₁, hs₂]
    · by_cases hs₂ : t ≤ s₂
      · simp only [hs₁, hs₂, ite_false, ite_true]
        have hv_le : (⨅ q : Option ℚ, if s₁ < idx q then f₀ k q ω else ⊤) ≤
            (N k t ω : ENNReal) :=
          (iInf_le _ none).trans (by simp [idx, lt_of_not_ge hs₁, hf₀_le_t])
        have hto : (⨅ q : Option ℚ, if s₁ < idx q then f₀ k q ω else ⊤).toReal ≤
            (N k t ω : ℝ) :=
          ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg _)
            (by simpa [ENNReal.ofReal_natCast] using hv_le)
        exact Nat.floor_le_of_le hto
      · simp only [hs₁, hs₂, ite_false]
        have hlt : (⨅ q : Option ℚ, if s₁ < idx q then f₀ k q ω else ⊤) ≤
            ⨅ q : Option ℚ, if s₂ < idx q then f₀ k q ω else ⊤ := by
          refine iInf_mono fun q ↦ ?_
          by_cases h1 : s₁ < idx q <;> by_cases h2 : s₂ < idx q <;>
            simp only [h1, h2, ite_true, ite_false, le_refl, le_top]
          exact absurd (lt_of_le_of_lt hs h2) h1
        have hne_top : (⨅ q : Option ℚ, if s₂ < idx q then f₀ k q ω else ⊤) ≠ ⊤ := by
          refine ne_top_of_le_ne_top (ENNReal.natCast_ne_top (N k t ω)) ?_
          exact (iInf_le _ none).trans (by simp [idx, lt_of_not_ge hs₂, hf₀_le_t])
        exact Nat.floor_mono (ENNReal.toReal_mono hne_top hlt)
  have hN'_rc : ∀ k ω, IsRightContinuous (fun s ↦ N' k s ω) := fun k ω s ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff,
      Metric.eventually_nhds_iff]
    by_cases hts : t ≤ s
    · refine ⟨1, zero_lt_one, fun u _ (hsu : s < u) ↦ ?_⟩
      simp only [N', hts, ite_true, hts.trans hsu.le]
    · set v := ⨅ q : Option ℚ, if s < idx q then f₀ k q ω else ⊤
      let m_fn : {q : Option ℚ // s < idx q} → ℕ := fun q ↦ (hf₀_nat k q.val ω).choose
      have hm_fn : ∀ q : {q : Option ℚ // s < idx q}, f₀ k q.val ω = (m_fn q : ENNReal) :=
        fun q ↦ (hf₀_nat k q.val ω).choose_spec.2
      let S : Set ℕ := Set.range m_fn
      have hS_ne : S.Nonempty := ⟨m_fn ⟨none, lt_of_not_ge hts⟩, ⟨_, rfl⟩⟩
      obtain ⟨⟨q₁, hsq₁⟩, hmq₁⟩ := Nat.sInf_mem hS_ne
      have hv_eq : v = f₀ k q₁ ω := by
        have hv1 : v ≤ f₀ k q₁ ω := (iInf_le _ q₁).trans (by simp [hsq₁])
        have hv2 : f₀ k q₁ ω ≤ v := by
          rw [hm_fn ⟨q₁, hsq₁⟩, hmq₁]
          refine le_iInf fun q ↦ ?_
          by_cases hsq : s < idx q
          · simp only [hsq, ite_true, hm_fn ⟨q, hsq⟩]
            exact Nat.cast_le.mpr (Nat.sInf_le ⟨⟨q, hsq⟩, rfl⟩)
          · simp only [hsq, ite_false]; exact le_top
        exact le_antisymm hv1 hv2
      refine ⟨((idx q₁ : ℝ) - (s : ℝ)), sub_pos.mpr (NNReal.coe_lt_coe.mpr hsq₁),
        fun u hu (hsu : s < u) ↦ ?_⟩
      have hu_lt : u < idx q₁ := by
        change |(u : ℝ) - (s : ℝ)| < (idx q₁ : ℝ) - (s : ℝ) at hu
        rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hsu.le))] at hu
        exact NNReal.coe_lt_coe.mp (by linarith)
      have hut : ¬ (t ≤ u) := not_le.mpr (lt_of_lt_of_le hu_lt (hidx_le q₁))
      have heq_inf : (⨅ q : Option ℚ, if u < idx q then f₀ k q ω else ⊤) = v := by
        refine le_antisymm ?_ ?_
        · exact (iInf_le _ q₁).trans (by simp [hu_lt, ← hv_eq])
        · refine le_iInf fun q ↦ ?_
          by_cases huq : u < idx q
          · simp only [huq, ite_true]
            exact (iInf_le _ q).trans (by simp [hsu.trans huq])
          · simp only [huq, ite_false]; exact le_top
      simp only [N', hts, hut, ite_false]
      exact congrArg (fun x : ENNReal ↦ Nat.floor x.toReal) heq_inf
  let ℱ_const : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ ℱ t, fun _ _ _ ↦ le_rfl, fun _ ↦ ℱ.le t⟩
  refine ⟨multiPoissonJumpSDEFlow f g N' t₀ x₀ t, ?_, ?_⟩
  · exact adapted_multiPoissonJumpSDEFlow hf_cont hf_lip hf_zero hg_cont (ℱ := ℱ_const)
      hN'_meas hN'_mono hN'_rc t₀ x₀ t
  · have hall : ∀ᵐ ω ∂P, ∀ k : κ,
        Monotone (fun s ↦ N k s ω) ∧ IsRightContinuous (fun s ↦ N k s ω) :=
      ae_all_iff.mpr fun k ↦ ((hN.coord k).mono_ae).and (hN.coord k).rightContinuous_ae
    filter_upwards [hall] with ω hω
    have hfc : ∀ x : E, Continuous fun s ↦ f s x := fun x ↦
      hf_cont.comp (continuous_id.prodMk continuous_const)
    have hf_lip' : ∀ s : ℝ, LipschitzWith Lf (f s) := fun s ↦
      LipschitzWith.of_dist_le_mul fun x y ↦ by simpa only [dist_eq_norm] using hf_lip s x y
    refine multiPoissonJumpSDEFlow_congr_of_le hfc hf_lip' g N' N ht₀t x₀ fun k s hs ↦ ?_
    obtain ⟨hm, hrc⟩ := hω k
    have hf₀_eq : ∀ q : Option ℚ, f₀ k q ω = (N k (idx q) ω : ENNReal) := fun q ↦ by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun p ↦ ?_
        split_ifs with hp
        · exact Nat.cast_le.mpr ((min_le_left _ _).trans (hm hp))
        · exact bot_le
      · refine le_iSup_of_le q ?_
        simp [min_eq_left (hm (hidx_le q))]
    rcases eq_or_lt_of_le hs with rfl | hst
    · simp [N']
    · have hts : ¬ (t ≤ s) := not_le.mpr hst
      simp only [N', hts, ite_false]
      have hrc_s := hrc s
      rw [ContinuousWithinAt, nhds_discrete, tendsto_pure, eventually_nhdsWithin_iff,
        Metric.eventually_nhds_iff] at hrc_s
      obtain ⟨δ, hδ, hball⟩ := hrc_s
      obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn
        (show (s : ℝ) < min (t : ℝ) ((s : ℝ) + δ) from lt_min (NNReal.coe_lt_coe.mpr hst)
          (by linarith))
      let qnn : ℝ≥0 := Real.toNNReal (q : ℝ)
      have hqnn_coe : (qnn : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (le_trans s.val_nonneg hq_gt.le)
      have hs_lt_q : s < idx (some q) := lt_min (NNReal.coe_lt_coe.mp (hqnn_coe.symm ▸ hq_gt)) hst
      have hidx_eq : idx (some q) = qnn := min_eq_left (NNReal.coe_le_coe.mp
        (hqnn_coe.symm ▸ (hq_lt.trans_le (min_le_left _ _)).le))
      have hq_dist : dist (idx (some q)) s < δ := by
        rw [hidx_eq]
        change |(qnn : ℝ) - (s : ℝ)| < δ
        rw [hqnn_coe, abs_of_nonneg (sub_nonneg.mpr hq_gt.le)]
        linarith [hq_lt.trans_le (min_le_right _ _)]
      have hNq : N k (idx (some q)) ω = N k s ω := hball hq_dist hs_lt_q
      have hinf_eq : (⨅ q' : Option ℚ, if s < idx q' then f₀ k q' ω else ⊤) =
          (N k s ω : ENNReal) := by
        refine le_antisymm ?_ ?_
        · exact (iInf_le _ (some q)).trans (by simp [hs_lt_q, hf₀_eq, hNq])
        · refine le_iInf fun q' ↦ ?_
          by_cases hsq' : s < idx q'
          · simp only [hsq', ite_true, hf₀_eq]
            exact Nat.cast_le.mpr (hm hsq'.le)
          · simp only [hsq', ite_false]; exact le_top
      rw [hinf_eq, ENNReal.toReal_natCast, Nat.floor_natCast]

end FilteredApproximation

/-! ### Increment independence, pooled probabilities, and truncated Poisson moments -/

section IncrementLaws

private lemma measurable_incrVec {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) (t s : ℝ≥0) :
    Measurable (fun ω (k : κ) ↦ N k s ω - N k t ω) :=
  measurable_pi_iff.mpr fun k ↦
    (((hN.coord k).adapted s).mono (ℱ.le s) le_rfl).sub
      (((hN.coord k).adapted t).mono (ℱ.le t) le_rfl)

private lemma measurable_sum_incr {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) (t s : ℝ≥0) :
    Measurable (fun ω ↦ ∑ k : κ, (N k s ω - N k t ω)) :=
  Finset.measurable_sum Finset.univ fun k _ ↦
    (((hN.coord k).adapted s).mono (ℱ.le s) le_rfl).sub
      (((hN.coord k).adapted t).mono (ℱ.le t) le_rfl)

/-- Any $\mathcal{F}_t$-measurable random variable is independent under $P$ of any random variable
measurable with respect to the $\sigma$-algebra generated by the increments
$(N_k(s) - N_k(t))_{k \in \kappa}$ for $t \le s$. -/
theorem indepFun_of_isFilteredIndepPoisson_incr {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s)
    {U Z : Ω → ℝ} (hU : Measurable[ℱ t] U)
    (hZ : Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance] Z) :
    U ⟂ᵢ[P] Z := by
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left
    (indep_of_indep_of_le_right (hN.indep_sub hts) hZ.comap_le) hU.comap_le

/-- Set-integral factorization of an $\mathcal{F}_t$-measurable function over an increment event:
$\int_A U\,\mathrm{d}P = (\int U\,\mathrm{d}P)\,P_{\mathbb{R}}(A)$. -/
theorem setIntegral_of_isFilteredIndepPoisson_incr {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s)
    {U : Ω → ℝ} (hU : Measurable[ℱ t] U)
    {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      A) :
    ∫ ω in A, U ω ∂P = (∫ ω, U ω ∂P) * P.real A := by
  have hmΔ_le :
      MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance ≤ mΩ :=
    (measurable_incrVec hN t s).comap_le
  have hA_mΩ : MeasurableSet A := hmΔ_le _ hA
  have hZ : Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      (A.indicator (fun _ ↦ (1 : ℝ))) := measurable_const.indicator hA
  have hind := indepFun_of_isFilteredIndepPoisson_incr hN hts hU hZ
  have hint := hind.integral_fun_mul_eq_mul_integral
    ((hU.mono (ℱ.le t) le_rfl).aestronglyMeasurable)
    ((hZ.mono hmΔ_le le_rfl).aestronglyMeasurable)
  have hprod : (fun ω ↦ U ω * A.indicator (fun _ ↦ (1 : ℝ)) ω) = A.indicator U := by
    ext ω; simp [Set.indicator]
  rw [hprod, integral_indicator hA_mΩ, integral_indicator hA_mΩ, setIntegral_const, smul_eq_mul,
    mul_one] at hint
  exact hint

/-- Set-integral factorization of a product of an $\mathcal{F}_t$-measurable function and an
increment-measurable function over an increment event:
$\int_A U Z\,\mathrm{d}P = (\int U\,\mathrm{d}P)\,\int_A Z\,\mathrm{d}P$. -/
theorem setIntegral_mul_of_isFilteredIndepPoisson_incr {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s)
    {U Z : Ω → ℝ} (hU : Measurable[ℱ t] U)
    (hZ : Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance] Z)
    {A : Set Ω}
    (hA : MeasurableSet[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      A) :
    ∫ ω in A, U ω * Z ω ∂P = (∫ ω, U ω ∂P) * ∫ ω in A, Z ω ∂P := by
  have hmΔ_le :
      MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance ≤ mΩ :=
    (measurable_incrVec hN t s).comap_le
  have hA_mΩ : MeasurableSet A := hmΔ_le _ hA
  have hAZ : Measurable[MeasurableSpace.comap (fun ω (k : κ) ↦ N k s ω - N k t ω) inferInstance]
      (A.indicator Z) := hZ.indicator hA
  have hind := indepFun_of_isFilteredIndepPoisson_incr hN hts hU hAZ
  have hint := hind.integral_fun_mul_eq_mul_integral
    ((hU.mono (ℱ.le t) le_rfl).aestronglyMeasurable)
    ((hAZ.mono hmΔ_le le_rfl).aestronglyMeasurable)
  have hprod : (fun ω ↦ U ω * A.indicator Z ω) = A.indicator (fun ω ↦ U ω * Z ω) := by
    ext ω; simp [Set.indicator]
  rw [hprod, integral_indicator hA_mΩ, integral_indicator hA_mΩ] at hint
  exact hint

private lemma measureReal_sum_sub_singleton {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) (n : ℕ) :
    P.real {ω | ∑ k : κ, (N k s ω - N k t ω) = n} =
      (poissonMeasure ((∑ k : κ, r k) * (s - t))).real {n} := by
  have hlaw := hasLaw_sum_sub_poissonMeasure hN hts
  have hmap : P {ω | ∑ k : κ, (N k s ω - N k t ω) = n} =
      poissonMeasure ((∑ k : κ, r k) * (s - t)) {n} := by
    change P ((fun ω ↦ ∑ k : κ, (N k s ω - N k t ω)) ⁻¹' {n}) = _
    rw [← hlaw.map_eq, Measure.map_apply (measurable_sum_incr hN t s) (measurableSet_singleton n)]
  rw [Measure.real, hmap]
  rfl

/-- Exact probability of zero total jumps across all channels on $[t, s]$ ($t \le s$). -/
theorem measureReal_sum_sub_eq_zero {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) :
    P.real {ω | ∑ k : κ, (N k s ω - N k t ω) = 0} =
      Real.exp (-((∑ k : κ, (r k : ℝ)) * ((s : ℝ) - (t : ℝ)))) := by
  rw [measureReal_sum_sub_singleton hN hts 0,
    TauCeti.Probability.poissonMeasure_real_singleton_zero,
    NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_sub hts]

/-- Exact probability of exactly one total jump across all channels on $[t, s]$ ($t \le s$). -/
theorem measureReal_sum_sub_eq_one {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) :
    P.real {ω | ∑ k : κ, (N k s ω - N k t ω) = 1} =
      ((∑ k : κ, (r k : ℝ)) * ((s : ℝ) - (t : ℝ))) *
        Real.exp (-((∑ k : κ, (r k : ℝ)) * ((s : ℝ) - (t : ℝ)))) := by
  rw [measureReal_sum_sub_singleton hN hts 1, poissonMeasure_real_singleton,
    NNReal.coe_mul, NNReal.coe_sum, NNReal.coe_sub hts]
  simp [mul_comm]

/-- Exact probability that channel `k` produces the unique jump across all channels on $[t, s]$. -/
theorem measureReal_sum_sub_eq_one_and_coord {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) (k : κ) :
    P.real {ω | (∑ i : κ, (N i s ω - N i t ω)) = 1 ∧ (N k s ω - N k t ω) = 1} =
      (r k : ℝ) * ((s : ℝ) - (t : ℝ)) *
        Real.exp (-((∑ i : κ, (r i : ℝ)) * ((s : ℝ) - (t : ℝ)))) := by
  classical
  let target : κ → Set ℕ := fun i ↦ {if i = k then 1 else 0}
  have heq : {ω | (∑ i : κ, (N i s ω - N i t ω)) = 1 ∧ (N k s ω - N k t ω) = 1} =
      ⋂ i : κ, (fun ω ↦ N i s ω - N i t ω) ⁻¹' target i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, target, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hsum, hk⟩ i
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp only [hik, ite_false]
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ N j s ω - N j t ω)
          (Finset.mem_univ k)
        have hrest0 : ∑ j ∈ Finset.univ.erase k, (N j s ω - N j t ω) = 0 := by omega
        exact (Finset.sum_eq_zero_iff.mp hrest0) i (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)
    · intro hi
      have hk : N k s ω - N k t ω = 1 := by simpa using hi k
      have hsum : ∑ i : κ, (N i s ω - N i t ω) = ∑ i : κ, if i = k then 1 else 0 :=
        Finset.sum_congr rfl fun i _ ↦ hi i
      rw [Finset.sum_ite_eq'] at hsum
      simp only [Finset.mem_univ, ite_true] at hsum
      exact ⟨hsum, hk⟩
  have hmeas_i : ∀ i : κ, Measurable (fun ω ↦ N i s ω - N i t ω) := fun i ↦
    (((hN.coord i).adapted s).mono (ℱ.le s) le_rfl).sub
      (((hN.coord i).adapted t).mono (ℱ.le t) le_rfl)
  have hpi := (hN.iIndepFun_sub hts).meas_iInter (s := fun i ↦
      (fun ω ↦ N i s ω - N i t ω) ⁻¹' target i) fun i ↦ ⟨target i, measurableSet_singleton _, rfl⟩
  rw [Measure.real, heq, hpi, ENNReal.toReal_prod]
  have hfac : ∀ i : κ,
      (P ((fun ω ↦ N i s ω - N i t ω) ⁻¹' target i)).toReal =
        (if i = k then (r k : ℝ) * ((s : ℝ) - (t : ℝ)) else 1) *
          Real.exp (-((r i : ℝ) * ((s : ℝ) - (t : ℝ)))) := fun i ↦ by
    have hlaw := (hN.coord i).hasLaw_sub hts
    have hmap : P ((fun ω ↦ N i s ω - N i t ω) ⁻¹' target i) =
        poissonMeasure (r i * (s - t)) (target i) := by
      rw [← hlaw.map_eq, Measure.map_apply (hmeas_i i) (measurableSet_singleton _)]
    change (P ((fun ω ↦ N i s ω - N i t ω) ⁻¹' target i)).toReal = _
    rw [hmap]
    change (poissonMeasure (r i * (s - t))).real (target i) = _
    by_cases hik : i = k
    · subst hik
      simp only [target, ite_true]
      rw [poissonMeasure_real_singleton, NNReal.coe_mul, NNReal.coe_sub hts]
      simp [mul_comm]
    · simp only [target, hik, ite_false]
      rw [TauCeti.Probability.poissonMeasure_real_singleton_zero, NNReal.coe_mul,
        NNReal.coe_sub hts, one_mul]
  simp_rw [hfac, Finset.prod_mul_distrib]
  have hleft : (∏ i : κ, if i = k then (r k : ℝ) * ((s : ℝ) - (t : ℝ)) else 1) =
      (r k : ℝ) * ((s : ℝ) - (t : ℝ)) := by
    rw [Finset.prod_ite_eq']
    simp
  have hright : (∏ i : κ, Real.exp (-((r i : ℝ) * ((s : ℝ) - (t : ℝ))))) =
      Real.exp (-((∑ i : κ, (r i : ℝ)) * ((s : ℝ) - (t : ℝ)))) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [hleft, hright]

/-- Exact probability of at least one jump across all channels on $[t, s]$ ($t \le s$). -/
theorem measureReal_sum_sub_ge_one {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) :
    P.real {ω | 1 ≤ ∑ k : κ, (N k s ω - N k t ω)} =
      1 - Real.exp (-((∑ k : κ, (r k : ℝ)) * ((s : ℝ) - (t : ℝ)))) := by
  let A0 : Set Ω := {ω | ∑ k : κ, (N k s ω - N k t ω) = 0}
  have hA0_m : MeasurableSet A0 := (measurable_sum_incr hN t s) (measurableSet_singleton 0)
  have heq : {ω | 1 ≤ ∑ k : κ, (N k s ω - N k t ω)} = A0ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, A0]; omega
  rw [heq, measureReal_compl hA0_m, Measure.real, measure_univ, ENNReal.toReal_one,
    measureReal_sum_sub_eq_zero hN hts]

/-- Exact probability of at least two jumps across all channels on $[t, s]$ ($t \le s$). -/
theorem measureReal_sum_sub_ge_two {Ω κ : Type*} {mΩ : MeasurableSpace Ω} [Fintype κ]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {N : κ → ℝ≥0 → Ω → ℕ} {r : κ → ℝ≥0}
    (hN : IsFilteredIndepPoisson ℱ P N r) {t s : ℝ≥0} (hts : t ≤ s) :
    let R := (∑ k : κ, (r k : ℝ)) * ((s : ℝ) - (t : ℝ))
    P.real {ω | 2 ≤ ∑ k : κ, (N k s ω - N k t ω)} =
      1 - Real.exp (-R) - R * Real.exp (-R) := by
  dsimp only
  let A0 : Set Ω := {ω | ∑ k : κ, (N k s ω - N k t ω) = 0}
  let A1 : Set Ω := {ω | ∑ k : κ, (N k s ω - N k t ω) = 1}
  have hA0_m : MeasurableSet A0 := (measurable_sum_incr hN t s) (measurableSet_singleton 0)
  have hA1_m : MeasurableSet A1 := (measurable_sum_incr hN t s) (measurableSet_singleton 1)
  have heq : {ω | 2 ≤ ∑ k : κ, (N k s ω - N k t ω)} = (A0 ∪ A1)ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_union, A0, A1]
    omega
  have hdisj : Disjoint A0 A1 := by
    rw [Set.disjoint_iff]
    intro ω ⟨h0, h1⟩
    simp only [Set.mem_ofPred_eq, A0, A1] at h0 h1
    omega
  rw [heq, measureReal_compl (hA0_m.union hA1_m), measureReal_union hdisj hA1_m,
    Measure.real, measure_univ, ENNReal.toReal_one, measureReal_sum_sub_eq_zero hN hts,
    measureReal_sum_sub_eq_one hN hts]
  ring

/-- Pointwise partition of an arbitrary real-valued function $F(\omega)$ across zero, unique-channel
unit, and $\ge 2$ pooled counting increments on $[t, s]$. -/
theorem sum_indicator_sum_sub_partition {Ω κ : Type*} [Fintype κ]
    (N : κ → ℝ≥0 → Ω → ℕ) (t s : ℝ≥0) (F : Ω → ℝ) (ω : Ω) :
    F ω =
      {ω' | ∑ k : κ, (N k s ω' - N k t ω') = 0}.indicator F ω +
        (∑ k : κ, {ω' | (∑ i : κ, (N i s ω' - N i t ω')) = 1 ∧
          (N k s ω' - N k t ω') = 1}.indicator F ω) +
        {ω' | 2 ≤ ∑ k : κ, (N k s ω' - N k t ω')}.indicator F ω := by
  classical
  let D := ∑ k : κ, (N k s ω - N k t ω)
  rcases Nat.lt_trichotomy D 1 with h0 | h1 | h2
  · have hD0 : D = 0 := by omega
    have h0' : {ω' | ∑ k : κ, (N k s ω' - N k t ω') = 0}.indicator F ω = F ω :=
      Set.indicator_of_mem hD0 F
    have hsum0 : (∑ k : κ, {ω' | (∑ i : κ, (N i s ω' - N i t ω')) = 1 ∧
        (N k s ω' - N k t ω') = 1}.indicator F ω) = 0 :=
      Finset.sum_eq_zero fun k _ ↦
        Set.indicator_of_notMem (by simp [D, hD0]) F
    have hge2 : {ω' | 2 ≤ ∑ k : κ, (N k s ω' - N k t ω')}.indicator F ω = 0 :=
      Set.indicator_of_notMem (by change ¬ (2 ≤ D); omega) F
    rw [h0', hsum0, hge2]; ring
  · have hex : ∃ k₀ : κ, (N k₀ s ω - N k₀ t ω) = 1 ∧
        ∀ k ≠ k₀, (N k s ω - N k t ω) = 0 := by
      by_contra hnone
      have hle : ∀ k : κ, (N k s ω - N k t ω) = 0 ∨ 2 ≤ (N k s ω - N k t ω) := by
        intro k
        by_cases hk0 : N k s ω - N k t ω = 0
        · exact Or.inl hk0
        · by_cases hk1 : N k s ω - N k t ω = 1
          · refine Or.inr ?_
            exfalso
            apply hnone
            refine ⟨k, hk1, fun j hjk ↦ ?_⟩
            have hsum_ge : (N k s ω - N k t ω) + (N j s ω - N j t ω) ≤ D := by
              let S : Finset κ := {k, j}
              have hS := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ N i s ω - N i t ω)
                (Finset.subset_univ S) (fun _ _ _ ↦ Nat.zero_le _)
              simpa [S, Finset.sum_pair hjk.symm] using hS
            omega
          · exact Or.inr (by omega)
      have hbad : ∃ k : κ, 2 ≤ N k s ω - N k t ω := by
        by_contra hno2
        have hall0 : ∀ k : κ, N k s ω - N k t ω = 0 := fun k ↦
          (hle k).resolve_right (fun hk2 ↦ hno2 ⟨k, hk2⟩)
        have hD0 : D = 0 := Finset.sum_eq_zero fun k _ ↦ hall0 k
        omega
      obtain ⟨k, hk2⟩ := hbad
      have hk_le := Finset.single_le_sum (f := fun i ↦ N i s ω - N i t ω)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
      omega
    obtain ⟨k₀, hk₀1, hk₀_other⟩ := hex
    have hsum1 : (∑ k : κ, {ω' | (∑ i : κ, (N i s ω' - N i t ω')) = 1 ∧
        (N k s ω' - N k t ω') = 1}.indicator F ω) = F ω := by
      rw [Finset.sum_eq_single k₀]
      · exact Set.indicator_of_mem (show ω ∈ {ω' | (∑ i : κ, (N i s ω' - N i t ω')) = 1 ∧
          (N k₀ s ω' - N k₀ t ω') = 1} from ⟨h1, hk₀1⟩) F
      · intro k _ hkne
        exact Set.indicator_of_notMem (by
          simp only [Set.mem_ofPred_eq]
          rintro ⟨_, h2'⟩
          have := hk₀_other k hkne
          omega) F
      · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
    have h0 : {ω' | ∑ k : κ, (N k s ω' - N k t ω') = 0}.indicator F ω = 0 :=
      Set.indicator_of_notMem (by change D ≠ 0; omega) F
    have hge2 : {ω' | 2 ≤ ∑ k : κ, (N k s ω' - N k t ω')}.indicator F ω = 0 :=
      Set.indicator_of_notMem (by change ¬ (2 ≤ D); omega) F
    rw [h0, hsum1, hge2]; ring
  · have hD2 : 2 ≤ D := h2
    have h0 : {ω' | ∑ k : κ, (N k s ω' - N k t ω') = 0}.indicator F ω = 0 :=
      Set.indicator_of_notMem (by change D ≠ 0; omega) F
    have hsum0 : (∑ k : κ, {ω' | (∑ i : κ, (N i s ω' - N i t ω')) = 1 ∧
        (N k s ω' - N k t ω') = 1}.indicator F ω) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (by
        simp only [Set.mem_ofPred_eq]; rintro ⟨h1', _⟩; change D = 1 at h1'; omega) F
    have hge2 : {ω' | 2 ≤ ∑ k : κ, (N k s ω' - N k t ω')}.indicator F ω = F ω :=
      Set.indicator_of_mem hD2 F
    rw [h0, hsum0, hge2]; ring

end IncrementLaws

/-! ### Truncated Poisson exponential moments and small-step tail decay -/

section PoissonTailMoments

private lemma poisson_exp_mul_mgf (lam : ℝ≥0) (c : ℝ) :
    Integrable (fun n : ℕ ↦ Real.exp (c * (n : ℝ))) (poissonMeasure lam) ∧
      ∫ n : ℕ, Real.exp (c * (n : ℝ)) ∂(poissonMeasure lam) =
        Real.exp ((lam : ℝ) * (Real.exp c - 1)) := by
  have hint : Integrable (fun n : ℕ ↦ Real.exp (c * (n : ℝ))) (poissonMeasure lam) :=
    (TauCeti.Probability.integrable_exp_mul_id_map_cast_poissonMeasure lam c).comp_measurable
      (measurable_of_countable Nat.cast)
  have hlaw_cast : HasLaw (Nat.cast : ℕ → ℝ)
      ((poissonMeasure lam).map Nat.cast) (poissonMeasure lam) :=
    ⟨(measurable_of_countable (Nat.cast : ℕ → ℝ)).aemeasurable, rfl⟩
  have hm := congrFun (TauCeti.Probability.mgf_id_map_cast_poissonMeasure lam) c
  rw [mgf] at hm
  dsimp only at hm
  have hint2 := hlaw_cast.integral_comp (f := fun x : ℝ ↦ Real.exp (c * x))
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
  dsimp only [Function.comp_def] at hint2
  exact ⟨hint, hint2.trans hm⟩

private lemma poisson_exp_singleton_zero (lam : ℝ≥0) :
    ∫ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam) = Real.exp (-(lam : ℝ)) := by
  have h1 : (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) = Set.indicator {0} (fun _ ↦ 1) := by
    ext n; simp [Set.indicator]
  rw [h1, integral_indicator (measurableSet_singleton 0), setIntegral_const, smul_eq_mul,
    mul_one, TauCeti.Probability.poissonMeasure_real_singleton_zero]

/-- Exact truncated exponential moment $\mathbb{E}[\mathbf{1}_{\{1 \le Z\}} e^{cZ}]$ for a
Poisson random variable $Z \sim \mathrm{Po}(\lambda)$. -/
theorem integral_indicator_ge_one_exp_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℕ} {lam : ℝ≥0}
    (hZ : HasLaw Z (poissonMeasure lam) P) (c : ℝ) :
    ∫ ω, Set.indicator {ω | 1 ≤ Z ω} (fun ω ↦ Real.exp (c * (Z ω : ℝ))) ω ∂P =
      Real.exp ((lam : ℝ) * (Real.exp c - 1)) - Real.exp (-(lam : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ if 1 ≤ n then Real.exp (c * (n : ℝ)) else 0
  have heq : (fun ω ↦ Set.indicator {ω | 1 ≤ Z ω} (fun ω ↦ Real.exp (c * (Z ω : ℝ))) ω) =
      f ∘ Z := by
    ext ω; dsimp [f, Set.indicator]; split_ifs <;> simp
  rw [heq, hZ.integral_comp (measurable_of_countable f).aestronglyMeasurable]
  obtain ⟨hint_exp, hmgf⟩ := poisson_exp_mul_mgf lam c
  have hf_eq : (fun n : ℕ ↦ Real.exp (c * (n : ℝ))) =
      fun n ↦ f n + (if n = 0 then (1 : ℝ) else 0) := by
    ext n; dsimp [f]; match n with | 0 => simp | n + 1 => simp
  have hint_0 : Integrable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) (poissonMeasure lam) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun n ↦ by split_ifs <;> simp)
  have hint_f : Integrable f (poissonMeasure lam) :=
    hint_exp.mono' (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun n ↦ by dsimp [f]; split_ifs <;> simp [(Real.exp_pos _).le])
  have hi0 := poisson_exp_singleton_zero lam
  have hsum : ∫ n : ℕ, Real.exp (c * (n : ℝ)) ∂(poissonMeasure lam) =
      (∫ n : ℕ, f n ∂(poissonMeasure lam)) +
        (∫ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam)) := by
    calc ∫ n : ℕ, Real.exp (c * (n : ℝ)) ∂(poissonMeasure lam)
        = ∫ n : ℕ, f n + (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam) := by rw [hf_eq]
      _ = (∫ n : ℕ, f n ∂(poissonMeasure lam)) +
            (∫ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam)) :=
            integral_add hint_f hint_0
  linarith

/-- Exact truncated exponential moment $\mathbb{E}[\mathbf{1}_{\{2 \le Z\}} e^{cZ}]$ for a
Poisson random variable $Z \sim \mathrm{Po}(\lambda)$. -/
theorem integral_indicator_ge_two_exp_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℕ} {lam : ℝ≥0}
    (hZ : HasLaw Z (poissonMeasure lam) P) (c : ℝ) :
    ∫ ω, Set.indicator {ω | 2 ≤ Z ω} (fun ω ↦ Real.exp (c * (Z ω : ℝ))) ω ∂P =
      Real.exp ((lam : ℝ) * (Real.exp c - 1)) - Real.exp (-(lam : ℝ)) -
        ((lam : ℝ) * Real.exp (-(lam : ℝ))) * Real.exp c := by
  let f : ℕ → ℝ := fun n ↦ if 2 ≤ n then Real.exp (c * (n : ℝ)) else 0
  have heq : (fun ω ↦ Set.indicator {ω | 2 ≤ Z ω} (fun ω ↦ Real.exp (c * (Z ω : ℝ))) ω) =
      f ∘ Z := by
    ext ω; dsimp [f, Set.indicator]; split_ifs <;> simp
  rw [heq, hZ.integral_comp (measurable_of_countable f).aestronglyMeasurable]
  obtain ⟨hint_exp, hmgf⟩ := poisson_exp_mul_mgf lam c
  have hf_eq : (fun n : ℕ ↦ Real.exp (c * (n : ℝ))) =
      fun n ↦ f n + (if n = 0 then (1 : ℝ) else 0) + (if n = 1 then Real.exp c else 0) := by
    ext n; dsimp [f]; match n with | 0 => simp | 1 => simp | n + 2 => simp
  have hint_0 : Integrable (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0) (poissonMeasure lam) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      (ae_of_all _ fun n ↦ by split_ifs <;> simp)
  have hint_1 : Integrable (fun n : ℕ ↦ if n = 1 then Real.exp c else 0) (poissonMeasure lam) :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp c)
      (ae_of_all _ fun n ↦ by split_ifs <;> simp [(Real.exp_pos c).le])
  have hint_f : Integrable f (poissonMeasure lam) :=
    hint_exp.mono' (measurable_of_countable f).aestronglyMeasurable
      (ae_of_all _ fun n ↦ by dsimp [f]; split_ifs <;> simp [(Real.exp_pos _).le])
  have hi0 := poisson_exp_singleton_zero lam
  have hi1 : ∫ n : ℕ, (if n = 1 then Real.exp c else 0) ∂(poissonMeasure lam) =
      ((lam : ℝ) * Real.exp (-(lam : ℝ))) * Real.exp c := by
    have h1 : (fun n : ℕ ↦ if n = 1 then Real.exp c else 0) =
        Set.indicator {1} (fun _ ↦ Real.exp c) := by
      ext n; simp [Set.indicator]
    rw [h1, integral_indicator (measurableSet_singleton 1), setIntegral_const, smul_eq_mul,
      poissonMeasure_real_singleton]
    simp [mul_comm]
  have hsum : ∫ n : ℕ, Real.exp (c * (n : ℝ)) ∂(poissonMeasure lam) =
      (∫ n : ℕ, f n ∂(poissonMeasure lam)) +
        (∫ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam)) +
        (∫ n : ℕ, (if n = 1 then Real.exp c else 0) ∂(poissonMeasure lam)) := by
    calc ∫ n : ℕ, Real.exp (c * (n : ℝ)) ∂(poissonMeasure lam)
        = ∫ n : ℕ, (f n + (if n = 0 then (1 : ℝ) else 0)) +
            (if n = 1 then Real.exp c else 0) ∂(poissonMeasure lam) := by
            rw [hf_eq]
      _ = (∫ n : ℕ, (f n + if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam)) +
            (∫ n : ℕ, if n = 1 then Real.exp c else 0 ∂(poissonMeasure lam)) :=
            integral_add (hint_f.add hint_0) hint_1
      _ = (∫ n : ℕ, f n ∂(poissonMeasure lam)) +
            (∫ n : ℕ, (if n = 0 then (1 : ℝ) else 0) ∂(poissonMeasure lam)) +
            (∫ n : ℕ, (if n = 1 then Real.exp c else 0) ∂(poissonMeasure lam)) := by
            rw [integral_add hint_f hint_0]
  linarith

/-- Second-order small-step decay ($o(h)$ as $h \downarrow 0$) of the multi-jump tail probability
and truncated exponential moment for rate $R h$. -/
theorem tendsto_poisson_tail_exp_div (R C₁ C₂ c : ℝ) :
    Tendsto (fun h : ℝ ↦
        h⁻¹ * (C₁ * (1 - Real.exp (-(R * h)) - (R * h) * Real.exp (-(R * h))) +
          C₂ * (Real.exp ((R * h) * (Real.exp c - 1)) - Real.exp (-(R * h)) -
            ((R * h) * Real.exp (-(R * h))) * Real.exp c)))
      (𝓝[Set.Ioi 0] 0) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun h ↦
    C₁ * (1 - Real.exp (-(R * h)) - (R * h) * Real.exp (-(R * h))) +
      C₂ * (Real.exp ((R * h) * (Real.exp c - 1)) - Real.exp (-(R * h)) -
        ((R * h) * Real.exp (-(R * h))) * Real.exp c)
  have hneg : ∀ h, HasDerivAt (fun x ↦ Real.exp (-(R * x)))
      (Real.exp (-(R * h)) * (-R)) h := fun h ↦ by
    have hd := (((hasDerivAt_id h).const_mul R).neg).exp
    simpa [Function.comp_def] using hd
  have hmul_neg : ∀ h, HasDerivAt (fun x ↦ (R * x) * Real.exp (-(R * x)))
      (R * Real.exp (-(R * h)) + (R * h) * (Real.exp (-(R * h)) * (-R))) h := fun h ↦ by
    have hlin : HasDerivAt (fun x ↦ R * x) R h := by simpa using (hasDerivAt_id h).const_mul R
    exact hlin.mul (hneg h)
  have hexp_c : ∀ h, HasDerivAt (fun x ↦ Real.exp ((R * x) * (Real.exp c - 1)))
      (Real.exp ((R * h) * (Real.exp c - 1)) * (R * (Real.exp c - 1))) h := fun h ↦ by
    have hlin : HasDerivAt (fun x ↦ (R * x) * (Real.exp c - 1)) (R * (Real.exp c - 1)) h := by
      have h1 := ((hasDerivAt_id h).const_mul R).mul_const (Real.exp c - 1)
      simpa using h1
    exact hlin.exp
  have hψ0 : HasDerivAt ψ 0 0 := by
    have hd1 : HasDerivAt (fun x ↦ 1 - Real.exp (-(R * x)) - (R * x) * Real.exp (-(R * x)))
        (0 - (Real.exp (-(R * 0)) * (-R)) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R)))) 0 :=
      ((hasDerivAt_const 0 1).sub (hneg 0)).sub (hmul_neg 0)
    have hd2 : HasDerivAt (fun x ↦ Real.exp ((R * x) * (Real.exp c - 1)) -
        Real.exp (-(R * x)) - ((R * x) * Real.exp (-(R * x))) * Real.exp c)
        (Real.exp ((R * 0) * (Real.exp c - 1)) * (R * (Real.exp c - 1)) -
          Real.exp (-(R * 0)) * (-R) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R))) * Real.exp c) 0 :=
      ((hexp_c 0).sub (hneg 0)).sub ((hmul_neg 0).mul_const (Real.exp c))
    have hsum : HasDerivAt ψ
        (C₁ * (0 - Real.exp (-(R * 0)) * (-R) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R)))) +
        C₂ * (Real.exp ((R * 0) * (Real.exp c - 1)) * (R * (Real.exp c - 1)) -
          Real.exp (-(R * 0)) * (-R) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R))) * Real.exp c)) 0 :=
      (hd1.const_mul C₁).add (hd2.const_mul C₂)
    have hval : C₁ * (0 - Real.exp (-(R * 0)) * (-R) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R)))) +
        C₂ * (Real.exp ((R * 0) * (Real.exp c - 1)) * (R * (Real.exp c - 1)) -
          Real.exp (-(R * 0)) * (-R) -
          (R * Real.exp (-(R * 0)) + (R * 0) * (Real.exp (-(R * 0)) * (-R))) * Real.exp c) = 0 := by
      simp only [mul_zero, zero_mul, zero_sub, neg_zero, Real.exp_zero, mul_one, add_zero]
      ring
    rwa [hval] at hsum
  have htend := (hasDerivAt_iff_tendsto_slope.mp hψ0).mono_left
    (nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt (Set.mem_Ioi.mp hx)))
  have hψ_zero : ψ 0 = 0 := by dsimp [ψ]; simp
  refine htend.congr' (eventually_nhdsWithin_of_forall fun h (hh : 0 < h) ↦ ?_)
  simp [slope, vsub_eq_sub, hψ_zero, smul_eq_mul, ψ]

end PoissonTailMoments

end ProbabilityTheory
