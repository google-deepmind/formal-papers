module

public import PaperLib.Probability.MarkovChain.Metastability.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Pathwise Approximate Memorylessness and Metastability without Reversibility

This module establishes the pathwise metastability theorem of Fernandez–Manzo–Nardi–Scoppola (2015)
for sequences of discrete-time homogeneous Markov kernels on general measurable state spaces,
without assuming reversibility or stationarity.

First, from a uniform return-or-hit tail bound at integer horizon `M` on `T ∪ {x₀}`, we apply the
Markov property at deterministic times and the strong Markov property at the first positive-time
entrance into `T ∪ {x₀}` to derive both submultiplicative and supermultiplicative approximate
memorylessness inequalities (`markovChainLaw_hittingAfter_gt_add_add_le` and
`sub_mul_le_markovChainLaw_hittingAfter_gt_add`).

Second, iterating these inequalities over mesoscopic blocks yields upper and lower geometric bounds
on `G_N(⌊t m_N⌋₊)`, establishing `Kernel.IsMetastableSeq` and weak convergence to `expMeasure 1`
(`isMetastableSeq_of_return_or_hit_tail` and `tendsto_expMeasure_of_return_or_hit_tail`).

Third, we derive two ergonomic downstream criteria—checking `hittingAfter ... 0` only outside
`T N ∪ {x₀ N}` when `m_N → ∞` (`isMetastableSeq_of_interior_return_or_hit_tail`) and a uniform
mean return-or-hit ratio bound via Markov's inequality
(`isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero`)—together with nontrivial
Markov-chain witnesses on `Bool` and `Fin (N + 2)` and a counterexample demonstrating the necessity
of `m_N → ∞` in the interior criterion.

## Main declarations

* `ProbabilityTheory.Kernel.markovChainLaw_hittingAfter_gt_add_add_le`,
  `ProbabilityTheory.Kernel.sub_mul_le_markovChainLaw_hittingAfter_gt_add`: submultiplicative and
  supermultiplicative pathwise approximate-memorylessness inequalities.
* `ProbabilityTheory.Kernel.isMetastableSeq_of_return_or_hit_tail`,
  `ProbabilityTheory.Kernel.tendsto_expMeasure_of_return_or_hit_tail`: pathwise metastability and
  weak convergence to `expMeasure 1` from uniform return-or-hit tail decay.
* `ProbabilityTheory.Kernel.isMetastableSeq_of_interior_return_or_hit_tail`,
  `ProbabilityTheory.Kernel.isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero`: interior
  entrance-time and uniform mean return-or-hit ratio criteria.
* `ProbabilityTheory.Kernel.exists_bool_isMetastableSeq`,
  `ProbabilityTheory.Kernel.exists_fin_hasHittingCutoffSeq`,
  `ProbabilityTheory.Kernel.exists_hittingAfter_zero_not_isMetastableSeq`: nontrivial Markov
  chain witnesses and divergence-necessity counterexample.

## References

* S. Gallo, G. Iacobelli, G. Ost, D. Y. Takahashi, *Self-Switching Markov Chains: Emerging
  dominance phenomena*, arXiv:2010.13279 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.Kernel

/-! ### Pathwise approximate memorylessness and FMNS metastability -/

section PathwiseMetastability

private lemma measurable_toENNReal_hittingAfter {α : Type*} [MeasurableSpace α] {A : Set α}
    (hA : MeasurableSet A) (m : ℕ) :
    Measurable fun ω : ℕ → α ↦ ENat.toENNReal (Function.hittingAfter ω A m) :=
  (measurable_of_countable (fun t : WithTop ℕ ↦ ENat.toENNReal t)).comp
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := m) hA).measurable'

private lemma hittingAfter_zero_gt_iff {α : Type*} {A : Set α} {s : ℕ} {ω : ℕ → α} :
    (s : WithTop ℕ) < Function.hittingAfter ω A 0 ↔ ∀ j ≤ s, ω j ∉ A := by
  rw [← not_le]
  have hle : Function.hittingAfter ω A 0 ≤ WithTop.some s ↔ ∃ j ≤ s, ω j ∈ A := by
    simpa [Nat.zero_le] using
      Function.hittingAfter_le_iff (f := ω) (A := A) (t₀ := 0) (t := s)
  change ¬ (Function.hittingAfter ω A 0 ≤ WithTop.some s) ↔ _
  rw [hle]
  push Not
  rfl

private lemma hittingAfter_one_eq_coe_iff {α : Type*} {A : Set α} {k : ℕ} {w : ℕ → α} :
    Function.hittingAfter w A 1 = (k : WithTop ℕ) →
      1 ≤ k ∧ w k ∈ A ∧ ∀ j, 1 ≤ j → j < k → w j ∉ A := by
  intro hk
  obtain ⟨j, ⟨hj1, hjk⟩, hjA⟩ := (Function.hittingAfter_le_iff (t := k)).1 hk.le
  have hjk_eq : j = k := by
    by_contra hne
    exact (hk ▸ Function.hittingAfter_le_of_mem hj1 hjA).not_gt
      (WithTop.coe_lt_coe.2 (Nat.lt_of_le_of_ne hjk hne))
  subst hjk_eq
  exact ⟨hj1, hjA, fun i hi1 hik hiA ↦
    (hk ▸ Function.hittingAfter_le_of_mem (f := w) hi1 hiA).not_gt
      (WithTop.coe_lt_coe.2 hik)⟩

private lemma le_one_hittingAfter_one {α : Type*} (A : Set α) (w : ℕ → α) :
    (1 : WithTop ℕ) ≤ Function.hittingAfter w A 1 := by
  induction h : Function.hittingAfter w A 1 using WithTop.recTopCoe with
  | top => exact le_top
  | coe k => exact WithTop.coe_le_coe.2 (hittingAfter_one_eq_coe_iff h).1

private lemma markovChainLaw_hittingAfter_gt_add_eq {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] (x₀ : S) {T : Set S} (hT : MeasurableSet T) (s n : ℕ) :
    markovChainLaw (Measure.dirac x₀) κ
        {ω | ((s + n : ℕ) : WithTop ℕ) < Function.hittingAfter ω T 0} =
      ∫⁻ ω in {ω | (s : WithTop ℕ) < Function.hittingAfter ω T 0},
        markovChainLaw (Measure.dirac (ω s)) κ
          {w | (n : WithTop ℕ) < Function.hittingAfter w T 0}
          ∂markovChainLaw (Measure.dirac x₀) κ := by
  set P₀ := markovChainLaw (Measure.dirac x₀) κ
  set B : ℕ → Set (ℕ → S) := fun m ↦ {w | (m : WithTop ℕ) < Function.hittingAfter w T 0}
  have hBm : ∀ m, MeasurableSet (B m) := fun m ↦
    (measurableSet_Ioi : MeasurableSet (Ioi (m : WithTop ℕ))).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
  let Cs : Set (Fin (s + 1) → S) := {u | ∀ i, u i ∉ T}
  have hCs : MeasurableSet Cs := by
    rw [show Cs = ⋂ i : Fin (s + 1), (fun u : Fin (s + 1) → S ↦ u i) ⁻¹' Tᶜ by ext u; simp [Cs]]
    exact MeasurableSet.iInter fun i ↦ hT.compl.preimage (measurable_pi_apply i)
  have hBs_pre : B s = (fun ω (i : Fin (s + 1)) ↦ ω i.val) ⁻¹' Cs := by
    ext ω
    simp only [B, Cs, mem_ofPred_eq, mem_preimage, hittingAfter_zero_gt_iff]
    exact ⟨fun h i ↦ h i.val (Nat.lt_succ_iff.1 i.isLt), fun h j hjs ↦ h ⟨j, Nat.lt_succ_of_le hjs⟩⟩
  have hBsn : B (s + n) = (shift S)^[s] ⁻¹' (B n) ∩ B s := by
    ext ω
    simp only [B, mem_inter_iff, mem_preimage, mem_ofPred_eq, hittingAfter_zero_gt_iff,
      shift_iterate_apply]
    refine ⟨fun h ↦ ⟨fun k hk ↦ h _ (by omega), fun j hj ↦ h j (by omega)⟩, fun ⟨h1, h2⟩ j hj ↦ ?_⟩
    by_cases hjs : j ≤ s
    · exact h2 j hjs
    · simpa [show j - s + s = j by omega, show s + (j - s) = j by omega] using h1 (j - s) (by omega)
  calc P₀ (B (s + n))
      = (P₀.restrict (B s)) ((shift S)^[s] ⁻¹' (B n)) := by
        rw [hBsn, Measure.restrict_apply ((hBm n).preimage (measurable_shift_iterate s))]
    _ = ((P₀.restrict (B s)).map (shift S)^[s]) (B n) :=
        (Measure.map_apply (measurable_shift_iterate s) (hBm n)).symm
    _ = (markovChainLaw ((P₀.restrict (B s)).map fun ω ↦ ω s) κ) (B n) := by
        rw [hBs_pre, Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac x₀) κ s hCs]
    _ = ∫⁻ y, κ.markovChainKernel y (B n) ∂((P₀.restrict (B s)).map fun ω ↦ ω s) := by
        rw [Measure.markovChainLaw_eq_comp,
          Measure.bind_apply (hBm n) κ.markovChainKernel.measurable.aemeasurable]
    _ = ∫⁻ ω in B s, markovChainLaw (Measure.dirac (ω s)) κ (B n) ∂P₀ := by
        simpa only [markovChainKernel_apply] using
          MeasureTheory.lintegral_map (κ.markovChainKernel.measurable_coe (hBm n))
            (measurable_pi_apply s)

private lemma markovChainLaw_return_before_hit_bounds {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x₀ : S} {T : Set S}
    (hsingle : MeasurableSet ({x₀} : Set S)) (hT : MeasurableSet T) (M u : ℕ) :
    ∃ A_ret : Set (ℕ → S), MeasurableSet A_ret ∧ ∀ y : S,
      markovChainLaw (Measure.dirac y) κ
          {w | ((M + u : ℕ) : WithTop ℕ) < Function.hittingAfter w T 0} ≤
        markovChainLaw (Measure.dirac x₀) κ
            {w | (u : WithTop ℕ) < Function.hittingAfter w T 0} +
          markovChainLaw (Measure.dirac y) κ
            {w | (M : WithTop ℕ) < Function.hittingAfter w (T ∪ {x₀}) 1} ∧
      markovChainLaw (Measure.dirac y) κ A_ret *
          markovChainLaw (Measure.dirac x₀) κ
            {w | (u : WithTop ℕ) < Function.hittingAfter w T 0} ≤
        markovChainLaw (Measure.dirac y) κ
          {w | (u : WithTop ℕ) < Function.hittingAfter w T 0} ∧
      markovChainLaw (Measure.dirac y) κ
          {w | (M : WithTop ℕ) < Function.hittingAfter w T 0} ≤
        markovChainLaw (Measure.dirac y) κ A_ret +
          markovChainLaw (Measure.dirac y) κ
            {w | (M : WithTop ℕ) < Function.hittingAfter w (T ∪ {x₀}) 1} := by
  let σ₁ : (ℕ → S) → WithTop ℕ := fun w ↦ Function.hittingAfter w (T ∪ {x₀}) 1
  have hσ₁ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) σ₁ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 1) (hT.union hsingle)
  let A_ret : Set (ℕ → S) :=
    {w | w 0 ∉ T ∧ σ₁ w ≤ (M : WithTop ℕ) ∧ stoppedValue (fun n v ↦ v n) σ₁ w = x₀}
  have h0_meas : MeasurableSet[hσ₁.measurableSpace] {w : ℕ → S | w 0 ∉ T} := by
    have hpi0 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ S) 0] {w : ℕ → S | w 0 ∉ T} := by
      rw [Filtration.piLE_eq_comap_prefix 0]
      exact ⟨(fun u : Fin 1 → S ↦ u 0) ⁻¹' Tᶜ, hT.compl.preimage (measurable_pi_apply 0), rfl⟩
    exact hσ₁.le_measurableSpace_of_const_le (i := 0) (fun _ ↦ bot_le) _ hpi0
  have hle_meas : MeasurableSet[hσ₁.measurableSpace] {w : ℕ → S | σ₁ w ≤ (M : WithTop ℕ)} := by
    simpa only [Nat.cast_withTop] using hσ₁.measurableSet_le_stopping_time
      (isStoppingTime_const (Filtration.piLE (X := fun _ : ℕ ↦ S)) M)
  have hA_σ : MeasurableSet[hσ₁.measurableSpace] A_ret :=
    h0_meas.inter (hle_meas.inter
      (hsingle.preimage (Filtration.adapted_piLE.measurable_stoppedValue hσ₁)))
  have hA_fin : A_ret ∩ {w | σ₁ w ≠ ⊤} = A_ret :=
    inter_eq_left.2 fun w hw htop ↦ absurd (htop ▸ hw.2.1) (WithTop.coe_lt_top M).not_ge
  let B : ℕ → Set (ℕ → S) := fun m ↦ {w | (m : WithTop ℕ) < Function.hittingAfter w T 0}
  have hBu_m : MeasurableSet (B u) :=
    (measurableSet_Ioi : MeasurableSet (Ioi (u : WithTop ℕ))).preimage
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
  let θσ := stoppedValue (fun n ↦ (shift S)^[n]) σ₁
  have hθσ_m : Measurable θσ :=
    measurable_stoppedValue_of_countable (fun n ↦ measurable_shift_iterate n) hσ₁.measurable'
  refine ⟨A_ret, hσ₁.measurableSpace_le _ hA_σ, fun y ↦ ?_⟩
  have hsm := congrArg (fun μ ↦ μ (B u))
    (Measure.markovChainLaw_restrict_map_stoppedValue_shift_iterate_eq_smul
      (Measure.dirac y) κ hσ₁ hA_σ (y := x₀) fun w hw ↦ hw.1.2.2)
  rw [hA_fin, Measure.map_apply hθσ_m hBu_m, Measure.restrict_apply (hBu_m.preimage hθσ_m),
    smul_apply, smul_eq_mul, inter_comm] at hsm
  refine ⟨?_, ?_, ?_⟩
  · have hsub : B (M + u) ⊆ (A_ret ∩ θσ ⁻¹' (B u)) ∪ {w | (M : WithTop ℕ) < σ₁ w} := fun w hw ↦ by
      rw [mem_ofPred_eq, hittingAfter_zero_gt_iff] at hw
      rcases lt_or_ge (M : WithTop ℕ) (σ₁ w) with hgt | hle
      · exact Or.inr hgt
      · refine Or.inl ?_
        induction hσw : σ₁ w using WithTop.recTopCoe with
        | top => exact absurd (hσw ▸ hle) (WithTop.coe_lt_top M).not_ge
        | coe k =>
          have hkM : k ≤ M := WithTop.coe_le_coe.1 (hσw ▸ hle)
          have hwk_eq : w k = x₀ := ((hittingAfter_one_eq_coe_iff hσw).2.1).elim
            (fun h ↦ absurd h (hw k (by omega))) mem_singleton_iff.1
          have hstop_x₀ : stoppedValue (fun n v ↦ v n) σ₁ w = x₀ := by
            simp only [stoppedValue, hσw, WithTop.untopD_coe]
            exact hwk_eq
          refine ⟨⟨hw 0 (Nat.zero_le _), hle, hstop_x₀⟩, ?_⟩
          simp only [θσ, B, mem_preimage, mem_ofPred_eq, hittingAfter_zero_gt_iff,
            stoppedValue, hσw, WithTop.untopD_coe, shift_iterate_apply]
          intro i hiu
          simpa only [Nat.add_comm i k] using hw (k + i) (by omega)
    calc markovChainLaw (Measure.dirac y) κ (B (M + u))
        ≤ markovChainLaw (Measure.dirac y) κ (A_ret ∩ θσ ⁻¹' (B u)) +
            markovChainLaw (Measure.dirac y) κ {w | (M : WithTop ℕ) < σ₁ w} :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ = markovChainLaw (Measure.dirac y) κ A_ret * markovChainLaw (Measure.dirac x₀) κ (B u) +
            markovChainLaw (Measure.dirac y) κ {w | (M : WithTop ℕ) < σ₁ w} := by rw [hsm]
      _ ≤ 1 * markovChainLaw (Measure.dirac x₀) κ (B u) +
            markovChainLaw (Measure.dirac y) κ {w | (M : WithTop ℕ) < σ₁ w} :=
          add_le_add_left (mul_le_mul_left prob_le_one _) _
      _ = _ := by rw [one_mul]
  · rw [← hsm]
    refine measure_mono fun w ⟨hwA, hwB⟩ ↦ ?_
    change (u : WithTop ℕ) < Function.hittingAfter w T 0
    rw [hittingAfter_zero_gt_iff]
    induction hσw : σ₁ w using WithTop.recTopCoe with
    | top => exact absurd (hσw ▸ hwA.2.1) (WithTop.coe_lt_top M).not_ge
    | coe k =>
      obtain ⟨_, _, hk_min⟩ := hittingAfter_one_eq_coe_iff hσw
      simp only [θσ, B, mem_preimage, mem_ofPred_eq, hittingAfter_zero_gt_iff,
        stoppedValue, hσw, WithTop.untopD_coe, shift_iterate_apply] at hwB
      intro j hju
      rcases eq_or_ne j 0 with rfl | hj0
      · exact hwA.1
      · by_cases hjk : j < k
        · exact fun hjT ↦ hk_min j (Nat.pos_of_ne_zero hj0) hjk (Or.inl hjT)
        · have hsub := hwB (j - k) (by omega)
          simpa only [show j - k + k = j by omega] using hsub
  · refine (measure_mono fun w hw ↦ ?_).trans (measure_union_le _ _)
    change (M : WithTop ℕ) < Function.hittingAfter w T 0 at hw
    rw [hittingAfter_zero_gt_iff] at hw
    rcases lt_or_ge (M : WithTop ℕ) (σ₁ w) with hgt | hle
    · exact Or.inr hgt
    · refine Or.inl ⟨hw 0 (Nat.zero_le _), hle, ?_⟩
      induction hσw : σ₁ w using WithTop.recTopCoe with
      | top => exact absurd (hσw ▸ hle) (WithTop.coe_lt_top M).not_ge
      | coe k =>
        have hwk_eq : w k = x₀ := ((hittingAfter_one_eq_coe_iff hσw).2.1).elim
          (fun h ↦ absurd h (hw k (WithTop.coe_le_coe.1 (hσw ▸ hle)))) mem_singleton_iff.1
        simp only [stoppedValue, hσw, WithTop.untopD_coe]
        exact hwk_eq

/-- **Submultiplicative approximate memorylessness** of entrance survival probabilities from a
uniform return-or-hit tail bound at integer horizon `M`: for all `s, u : ℕ`,
`G(s + M + u) ≤ G(s) * (G(u) + r)`. -/
theorem markovChainLaw_hittingAfter_gt_add_add_le {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x₀ : S} {T : Set S}
    (hsingle : MeasurableSet ({x₀} : Set S)) (hT : MeasurableSet T) {M : ℕ} {r : ℝ}
    (htail : ∀ x : S,
      (markovChainLaw (Measure.dirac x) κ).real
        {w | (M : WithTop ℕ) < Function.hittingAfter w (T ∪ {x₀}) 1} ≤ r)
    (s u : ℕ) :
    (markovChainLaw (Measure.dirac x₀) κ).real
        {ω | ((s + M + u : ℕ) : WithTop ℕ) < Function.hittingAfter ω T 0} ≤
      (markovChainLaw (Measure.dirac x₀) κ).real
          {ω | (s : WithTop ℕ) < Function.hittingAfter ω T 0} *
        ((markovChainLaw (Measure.dirac x₀) κ).real
          {ω | (u : WithTop ℕ) < Function.hittingAfter ω T 0} + r) := by
  have hr_nn : 0 ≤ r := measureReal_nonneg.trans (htail x₀)
  obtain ⟨_, _, hbounds⟩ := κ.markovChainLaw_return_before_hit_bounds hsingle hT M u
  set P₀ := markovChainLaw (Measure.dirac x₀) κ
  set B : ℕ → Set (ℕ → S) := fun m ↦ {ω | (m : WithTop ℕ) < Function.hittingAfter ω T 0}
  have h1 : P₀ (B (s + (M + u))) ≤ (P₀ (B u) + ENNReal.ofReal r) * P₀ (B s) := by
    rw [κ.markovChainLaw_hittingAfter_gt_add_eq x₀ hT s (M + u)]
    calc ∫⁻ ω in B s, markovChainLaw (Measure.dirac (ω s)) κ (B (M + u)) ∂P₀
        ≤ ∫⁻ _ in B s, (P₀ (B u) + ENNReal.ofReal r) ∂P₀ := lintegral_mono fun ω ↦
          (hbounds (ω s)).1.trans (add_le_add_right
            (by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (htail (ω s))) _)
      _ = (P₀ (B u) + ENNReal.ofReal r) * P₀ (B s) := MeasureTheory.setLIntegral_const _ _
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩)
      (measure_ne_top _ _)) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hr_nn, mul_comm] at h2
  simpa only [Nat.add_assoc, Measure.real] using h2

/-- **Supermultiplicative approximate memorylessness** of entrance survival probabilities from a
uniform return-or-hit tail bound at integer horizon `M`: for all `s, u : ℕ`,
`(G(s + M) - r * G(s)) * G(u) ≤ G(s + u)`. -/
theorem sub_mul_le_markovChainLaw_hittingAfter_gt_add {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x₀ : S} {T : Set S}
    (hsingle : MeasurableSet ({x₀} : Set S)) (hT : MeasurableSet T) {M : ℕ} {r : ℝ}
    (htail : ∀ x : S,
      (markovChainLaw (Measure.dirac x) κ).real
        {w | (M : WithTop ℕ) < Function.hittingAfter w (T ∪ {x₀}) 1} ≤ r)
    (s u : ℕ) :
    ((markovChainLaw (Measure.dirac x₀) κ).real
        {ω | ((s + M : ℕ) : WithTop ℕ) < Function.hittingAfter ω T 0} -
      r * (markovChainLaw (Measure.dirac x₀) κ).real
        {ω | (s : WithTop ℕ) < Function.hittingAfter ω T 0}) *
      (markovChainLaw (Measure.dirac x₀) κ).real
        {ω | (u : WithTop ℕ) < Function.hittingAfter ω T 0} ≤
      (markovChainLaw (Measure.dirac x₀) κ).real
        {ω | ((s + u : ℕ) : WithTop ℕ) < Function.hittingAfter ω T 0} := by
  have hr_nn : 0 ≤ r := measureReal_nonneg.trans (htail x₀)
  obtain ⟨A_ret, hAm, hbounds⟩ := κ.markovChainLaw_return_before_hit_bounds hsingle hT M u
  set P₀ := markovChainLaw (Measure.dirac x₀) κ
  set B : ℕ → Set (ℕ → S) := fun m ↦ {ω | (m : WithTop ℕ) < Function.hittingAfter ω T 0}
  let I : ℝ≥0∞ := ∫⁻ ω in B s, markovChainLaw (Measure.dirac (ω s)) κ A_ret ∂P₀
  have hI_fin : I ≠ ⊤ := ne_of_lt (lt_of_le_of_lt
    (by calc I ≤ ∫⁻ _ in B s, (1 : ℝ≥0∞) ∂P₀ := lintegral_mono fun _ ↦ prob_le_one
          _ = P₀ (B s) := by simp) (measure_lt_top P₀ (B s)))
  have hA_meas : Measurable fun ω : ℕ → S ↦ markovChainLaw (Measure.dirac (ω s)) κ A_ret := by
    have heq : (fun ω : ℕ → S ↦ markovChainLaw (Measure.dirac (ω s)) κ A_ret) =
        fun ω ↦ κ.markovChainKernel (ω s) A_ret :=
      funext fun ω ↦ congrArg (fun μ ↦ μ A_ret) (markovChainKernel_apply κ (ω s)).symm
    exact heq ▸ (κ.markovChainKernel.measurable_coe hAm).comp (measurable_pi_apply s)
  have hlo_enn : I * P₀ (B u) ≤ P₀ (B (s + u)) := by
    rw [κ.markovChainLaw_hittingAfter_gt_add_eq x₀ hT s u, ← lintegral_mul_const _ hA_meas]
    exact lintegral_mono fun ω ↦ (hbounds (ω s)).2.1
  have hhi_enn : P₀ (B (s + M)) ≤ I + ENNReal.ofReal r * P₀ (B s) := by
    rw [κ.markovChainLaw_hittingAfter_gt_add_eq x₀ hT s M]
    calc ∫⁻ ω in B s, markovChainLaw (Measure.dirac (ω s)) κ (B M) ∂P₀
        ≤ ∫⁻ ω in B s, (markovChainLaw (Measure.dirac (ω s)) κ A_ret + ENNReal.ofReal r) ∂P₀ :=
          lintegral_mono fun ω ↦ (hbounds (ω s)).2.2.trans (add_le_add_right
            (by rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal (htail (ω s))) _)
      _ = I + ENNReal.ofReal r * P₀ (B s) := by
          rw [lintegral_add_right _ measurable_const, MeasureTheory.setLIntegral_const]
  have hlo_real := ENNReal.toReal_mono (measure_ne_top P₀ _) hlo_enn
  rw [ENNReal.toReal_mul] at hlo_real
  have hhi_real := ENNReal.toReal_mono
    (ENNReal.add_ne_top.2 ⟨hI_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)⟩)
    hhi_enn
  rw [ENNReal.toReal_add hI_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_nn] at hhi_real
  have hsub_le : P₀.real (B (s + M)) - r * P₀.real (B s) ≤ I.toReal := by
    change (P₀ (B (s + M))).toReal - r * (P₀ (B s)).toReal ≤ I.toReal; linarith
  exact (mul_le_mul_of_nonneg_right hsub_le measureReal_nonneg).trans hlo_real

private lemma approx_memoryless_block_bounds {G : ℕ → ℝ} {m r : ℝ} {M : ℕ}
    (hG0 : G 0 = 1) (hG_anti : Antitone G) (hG_bdd : ∀ s, 0 ≤ G s ∧ G s ≤ 1)
    (hG_sum : Summable G) (hm_eq : ∑' s, G s = m) (hm_pos : 0 < m) (hr_nn : 0 ≤ r)
    (hsub : ∀ s u, G (s + M + u) ≤ G s * (G u + r))
    (hsup : ∀ s u, (G (s + M) - r) * G u ≤ G (s + u)) {b : ℕ} (hb : 1 ≤ b) :
    (∀ j : ℕ, G (j * (b + M)) ≤ (G b + r) ^ j) ∧
    (∀ j : ℕ, (max (G (b + M) - r) 0) ^ j ≤ G (j * b)) ∧
    G (b + M) ≤ 1 / (1 + (b : ℝ) / m) + r ∧
    (G b + r < 1 → 1 - ((b + M : ℕ) : ℝ) / m - r ≤ G b) := by
  have hpow1 : ∀ j : ℕ, G (j * (b + M)) ≤ (G b + r) ^ j := fun j ↦ by
    induction j with
    | zero => simp [hG0]
    | succ j ih =>
      rw [show (j + 1) * (b + M) = j * (b + M) + M + b by ring, pow_succ]
      exact (hsub (j * (b + M)) b).trans
        (mul_le_mul_of_nonneg_right ih (add_nonneg (hG_bdd b).1 hr_nn))
  let q₂ := max (G (b + M) - r) 0
  have hq₂_nn : 0 ≤ q₂ := le_max_right _ _
  have hpow2 : ∀ j : ℕ, q₂ ^ j ≤ G (j * b) := fun j ↦ by
    induction j with
    | zero => simp [hG0]
    | succ j ih =>
      rw [show (j + 1) * b = b + j * b by ring, pow_succ']
      refine (mul_le_mul_of_nonneg_left ih hq₂_nn).trans ?_
      rw [max_mul_of_nonneg _ _ (hG_bdd (j * b)).1, zero_mul]
      exact max_le (hsup b (j * b)) (hG_bdd (b + j * b)).1
  have hsum_lo : ∀ J : ℕ, (b : ℝ) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1) ≤ m := by
    have hfin : ∀ J : ℕ,
        (b : ℝ) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1) ≤ ∑ s ∈ Finset.range (J * b), G s := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        have hsum_lhs : (b : ℝ) * ∑ j ∈ Finset.range (J + 1), q₂ ^ (j + 1) =
            (b : ℝ) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1) + (b : ℝ) * q₂ ^ (J + 1) := by
          rw [Finset.sum_range_succ, mul_add]
        have hsum_rhs : ∑ s ∈ Finset.range ((J + 1) * b), G s =
            ∑ s ∈ Finset.range (J * b), G s + ∑ k ∈ Finset.range b, G (J * b + k) := by
          rw [Nat.succ_mul, Finset.sum_range_add]
        rw [hsum_lhs, hsum_rhs]
        refine add_le_add ih ?_
        calc (b : ℝ) * q₂ ^ (J + 1) = ∑ _k ∈ Finset.range b, q₂ ^ (J + 1) := by simp
          _ ≤ ∑ k ∈ Finset.range b, G (J * b + k) := Finset.sum_le_sum fun k hk ↦
              (hpow2 (J + 1)).trans (hG_anti (by
                have hk' := Finset.mem_range.1 hk
                rw [Nat.succ_mul]
                omega))
    exact fun J ↦ (hfin J).trans (hm_eq ▸ hG_sum.sum_le_tsum _ fun s _ ↦ (hG_bdd s).1)
  have hq₂_lt : q₂ < 1 := lt_of_le_of_ne (max_le (by linarith [(hG_bdd (b + M)).2]) zero_le_one)
    fun h_eq ↦ by
      obtain ⟨J, hJ⟩ := exists_nat_gt m
      have h1 := hsum_lo J; rw [h_eq] at h1
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
      have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      nlinarith
  have hgeom2 : ∀ J : ℕ, (1 - q₂) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1) = q₂ * (1 - q₂ ^ J) :=
    fun J ↦ by
      induction J with | zero => simp | succ J ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hub_q₂ : (b : ℝ) * q₂ ≤ m * (1 - q₂) := by
    have hlim : Tendsto (fun J : ℕ ↦ (b : ℝ) * q₂ * (1 - q₂ ^ J)) atTop (𝓝 ((b : ℝ) * q₂)) := by
      have h0 : Tendsto (fun J : ℕ ↦ 1 - q₂ ^ J) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq₂_nn hq₂_lt)
      simpa using h0.const_mul ((b : ℝ) * q₂)
    refine le_of_tendsto' hlim fun J ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hsum_lo J) (sub_nonneg.2 hq₂_lt.le)
    have hrew : (1 - q₂) * ((b : ℝ) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1)) =
        (b : ℝ) * q₂ * (1 - q₂ ^ J) := by
      rw [show (1 - q₂) * ((b : ℝ) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1)) =
        (b : ℝ) * ((1 - q₂) * ∑ j ∈ Finset.range J, q₂ ^ (j + 1)) by ring, hgeom2 J]; ring
    linarith
  have hGbM_ub : G (b + M) ≤ 1 / (1 + (b : ℝ) / m) + r := by
    have hq₂_div : q₂ ≤ 1 / (1 + (b : ℝ) / m) := by
      rw [le_div_iff₀ (by positivity)]
      have hnum : q₂ * (1 + (b : ℝ) / m) = q₂ * (m + b) / m := by field_simp [hm_pos.ne']
      rw [hnum, div_le_one hm_pos]
      linarith
    linarith [le_max_left (G (b + M) - r) 0]
  refine ⟨hpow1, hpow2, hGbM_ub, fun hq₁_lt ↦ ?_⟩
  let q₁ := G b + r
  let L := b + M
  have hfin_hi : ∀ J : ℕ,
      ∑ s ∈ Finset.range (J * L), G s ≤ (L : ℝ) * ∑ j ∈ Finset.range J, q₁ ^ j := fun J ↦ by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Nat.succ_mul, Finset.sum_range_add]
      have hstep : (L : ℝ) * ∑ j ∈ Finset.range (J + 1), q₁ ^ j =
          (L : ℝ) * ∑ j ∈ Finset.range J, q₁ ^ j + (L : ℝ) * q₁ ^ J := by
        rw [Finset.sum_range_succ, mul_add]
      rw [hstep]
      refine add_le_add ih ?_
      calc ∑ k ∈ Finset.range L, G (J * L + k) ≤ ∑ _k ∈ Finset.range L, q₁ ^ J :=
            Finset.sum_le_sum fun k _ ↦ (hG_anti (Nat.le_add_right _ _)).trans (hpow1 J)
        _ = (L : ℝ) * q₁ ^ J := by simp
  have hgeom1 : ∀ J : ℕ, (1 - q₁) * ∑ j ∈ Finset.range J, q₁ ^ j = 1 - q₁ ^ J := fun J ↦ by
    induction J with | zero => simp | succ J ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hpart_lim : Tendsto (fun J : ℕ ↦ (1 - q₁) * ∑ s ∈ Finset.range (J * L), G s)
      atTop (𝓝 ((1 - q₁) * m)) :=
    ((hm_eq ▸ hG_sum.hasSum).tendsto_sum_nat.comp
      (Filter.tendsto_atTop_atTop.2 fun n ↦ ⟨n, fun a ha ↦
        Nat.le_trans ha (Nat.le_mul_of_pos_right a (by omega : 0 < L))⟩)).const_mul (1 - q₁)
  have h_one_sub_m : (1 - q₁) * m ≤ (L : ℝ) := by
    refine le_of_tendsto' hpart_lim fun J ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hfin_hi J) (sub_nonneg.2 hq₁_lt.le)
    have hrew : (1 - q₁) * ((L : ℝ) * ∑ j ∈ Finset.range J, q₁ ^ j) = (L : ℝ) * (1 - q₁ ^ J) := by
      rw [show (1 - q₁) * ((L : ℝ) * ∑ j ∈ Finset.range J, q₁ ^ j) =
        (L : ℝ) * ((1 - q₁) * ∑ j ∈ Finset.range J, q₁ ^ j) by ring, hgeom1 J]
    have hpow_nn : 0 ≤ q₁ ^ J := pow_nonneg (add_nonneg (hG_bdd b).1 hr_nn) J
    have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have hdiv : 1 - q₁ ≤ (L : ℝ) / m := (le_div_iff₀ hm_pos).2 h_one_sub_m
  dsimp only [q₁, L] at hdiv; linarith

private lemma tendsto_pow_seq_exp {t : ℝ} :
    Tendsto (fun K : ℕ ↦ (1 / (1 + t / ((K : ℝ) + 1))) ^ K) atTop (𝓝 (Real.exp (-t))) ∧
    Tendsto (fun K : ℕ ↦ (1 - t / ((K : ℝ) + 1)) ^ (K + 1)) atTop (𝓝 (Real.exp (-t))) := by
  have hsub1 : Tendsto (fun K : ℕ ↦ 1 - 1 / ((K : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : Tendsto (fun K : ℕ ↦ (1 + t / ((K : ℝ) + 1)) ^ K) atTop (𝓝 (Real.exp t)) := by
    refine Real.tendsto_one_add_pow_exp_of_tendsto (g := fun K : ℕ ↦ t / ((K : ℝ) + 1)) ?_
    have heq : (fun K : ℕ ↦ (K : ℝ) * (t / ((K : ℝ) + 1))) =
        fun K : ℕ ↦ t * (1 - 1 / ((K : ℝ) + 1)) := funext fun K ↦ by
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    rw [heq]; simpa using hsub1.const_mul t
  have h2 : Tendsto (fun K : ℕ ↦ (1 - t / ((K : ℝ) + 1)) ^ K) atTop (𝓝 (Real.exp (-t))) := by
    have heq : (fun K : ℕ ↦ (1 - t / ((K : ℝ) + 1)) ^ K) =
        fun K : ℕ ↦ (1 + (-t) / ((K : ℝ) + 1)) ^ K := funext fun _ ↦ by ring
    rw [heq]
    refine Real.tendsto_one_add_pow_exp_of_tendsto (g := fun K : ℕ ↦ (-t) / ((K : ℝ) + 1)) ?_
    have heq' : (fun K : ℕ ↦ (K : ℝ) * ((-t) / ((K : ℝ) + 1))) =
        fun K : ℕ ↦ (-t) * (1 - 1 / ((K : ℝ) + 1)) := funext fun K ↦ by
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    rw [heq']; simpa using hsub1.const_mul (-t)
  constructor
  · have heq : (fun K : ℕ ↦ (1 / (1 + t / ((K : ℝ) + 1))) ^ K) =
        fun K : ℕ ↦ ((1 + t / ((K : ℝ) + 1)) ^ K)⁻¹ := funext fun _ ↦ by rw [one_div, inv_pow]
    rw [heq, Real.exp_neg]; exact h1.inv₀ (Real.exp_pos t).ne'
  · have hfac : Tendsto (fun K : ℕ ↦ 1 - t / ((K : ℝ) + 1)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun K : ℕ ↦ t * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
      have hsub : Tendsto (fun K : ℕ ↦ 1 - t * (1 / ((K : ℝ) + 1))) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      exact hsub.congr fun K ↦ by rw [mul_one_div]
    simpa [pow_succ] using h2.mul hfac

private lemma meanSetHittingTime_properties {S : Type*} [MeasurableSpace S]
    (κ : Kernel S S) [IsMarkovKernel κ] {x₀ : S} {T : Set S}
    (hx₀ : x₀ ∉ T) (hT : MeasurableSet T) (hfin : κ.meanSetHittingTime T x₀ ≠ ⊤) :
    let P₀ := markovChainLaw (Measure.dirac x₀) κ
    let τ : (ℕ → S) → WithTop ℕ := fun w ↦ Function.hittingAfter w T 0
    let G : ℕ → ℝ := fun s ↦ P₀.real {ω | (s : WithTop ℕ) < τ ω}
    G 0 = 1 ∧ Antitone G ∧ (∀ s, 0 ≤ G s ∧ G s ≤ 1) ∧
      Summable G ∧ ∑' s, G s = (κ.meanSetHittingTime T x₀).toReal ∧
      1 ≤ (κ.meanSetHittingTime T x₀).toReal ∧ (∀ᵐ ω ∂P₀, ENat.toENNReal (τ ω) < ⊤) := by
  set P₀ := markovChainLaw (Measure.dirac x₀) κ
  let τ : (ℕ → S) → WithTop ℕ := fun w ↦ Function.hittingAfter w T 0
  let G : ℕ → ℝ := fun s ↦ P₀.real {ω | (s : WithTop ℕ) < τ ω}
  have hτ_m : Measurable τ :=
    (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0) hT).measurable'
  have hG0 : G 0 = 1 := by
    have hae : ({ω : ℕ → S | (0 : WithTop ℕ) < τ ω} : Set (ℕ → S)) =ᵐ[P₀] univ :=
      (κ.ae_eval_zero_mem_of_mem hT.compl hx₀).mono fun ω hω ↦ by
        refine iff_of_true ?_ trivial
        have hgt : (0 : WithTop ℕ) < Function.hittingAfter ω T 0 := by
          change ((0 : ℕ) : WithTop ℕ) < Function.hittingAfter ω T 0
          rw [hittingAfter_zero_gt_iff]
          intro j hj
          rw [Nat.le_zero.1 hj]
          exact hω
        exact hgt
    simpa [G, Measure.real] using congrArg ENNReal.toReal (measure_congr hae)
  have hG_anti : Antitone G := fun _ _ hij ↦
    measureReal_mono fun _ hω ↦ lt_of_le_of_lt (WithTop.coe_le_coe.2 hij) hω
  have hG_bdd : ∀ s, 0 ≤ G s ∧ G s ≤ 1 := fun s ↦
    ⟨measureReal_nonneg, by
      change (P₀ {ω | (s : WithTop ℕ) < τ ω}).toReal ≤ 1
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P₀))⟩
  have htsum_enn : ∑' s : ℕ, P₀ {ω | (s : WithTop ℕ) < τ ω} = κ.meanSetHittingTime T x₀ := by
    rw [meanSetHittingTime_def, lintegral_toENNReal_eq_tsum_measure_gt P₀ hτ_m]
  have hG_sum : Summable G := ENNReal.summable_toReal (htsum_enn ▸ hfin)
  have hm_eq : ∑' s, G s = (κ.meanSetHittingTime T x₀).toReal := by
    rw [← htsum_enn, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P₀ _]; rfl
  have h1_le : 1 ≤ (κ.meanSetHittingTime T x₀).toReal := by
    rw [← hm_eq]
    simpa [hG0] using hG_sum.sum_le_tsum ({0} : Finset ℕ) fun s _ ↦ (hG_bdd s).1
  have hae_fin : ∀ᵐ ω ∂P₀, ENat.toENNReal (τ ω) < ⊤ :=
    ae_lt_top (measurable_toENNReal_hittingAfter hT 0) (meanSetHittingTime_def κ T x₀ ▸ hfin)
  exact ⟨hG0, hG_anti, hG_bdd, hG_sum, hm_eq, h1_le, hae_fin⟩

private lemma ofReal_lt_toENNReal_iff_floor_lt {x : ℝ} (hx : 0 ≤ x) (t : WithTop ℕ) :
    ENNReal.ofReal x < ENat.toENNReal t ↔ (⌊x⌋₊ : WithTop ℕ) < t := by
  cases t with
  | top =>
    have htop : ENat.toENNReal (⊤ : WithTop ℕ) = ⊤ := ENat.toENNReal_top
    exact iff_of_true (htop.symm ▸ ENNReal.ofReal_lt_top) (WithTop.coe_lt_top _)
  | coe k =>
    have hcoe : ENat.toENNReal (WithTop.some k) = ENNReal.ofReal (k : ℝ) :=
      (ENat.toENNReal_coe k).trans (ENNReal.ofReal_natCast k).symm
    have hwt : ((⌊x⌋₊ : WithTop ℕ) < WithTop.some k) ↔ ⌊x⌋₊ < k := WithTop.coe_lt_coe
    refine Iff.trans ?_ hwt.symm
    constructor
    · intro h
      have h' : ENNReal.ofReal x < ENNReal.ofReal (k : ℝ) := hcoe ▸ h
      have hxk : x < (k : ℝ) := by
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · simp at h'
        · exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.2 hkpos)).1 h'
      exact (Nat.floor_lt hx).2 hxk
    · intro h
      have hxk : x < (k : ℝ) := (Nat.floor_lt hx).1 h
      have h' : ENNReal.ofReal x < ENNReal.ofReal (k : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff (hx.trans_lt hxk)).2 hxk
      exact hcoe.symm ▸ h'

/-- **Pathwise metastability without reversibility (Fernandez–Manzo–Nardi–Scoppola).**
If `(κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤` eventually, `x₀ N ∉ T N`, `{x₀ N}` and `T N` are
measurable, and there exist scales `R N` and `r N` with `r N → 0`, `R N / m N → 0`, and
`sup_x P_x(hittingAfter ... (T N ∪ {x₀ N}) 1 > R N) ≤ r N` eventually, then
`Kernel.IsMetastableSeq κ x₀ T` holds. -/
theorem isMetastableSeq_of_return_or_hit_tail {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N))
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (S N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hfin : ∀ᶠ N in atTop, (κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤)
    {R r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hRm : Tendsto (fun N ↦ R N / ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop (𝓝 0))
    (htail : ∀ᶠ N in atTop, ∀ x : S N,
      (markovChainLaw (Measure.dirac x) (κ N)).real
        {ω | ENNReal.ofReal (R N) <
          ENat.toENNReal (Function.hittingAfter ω (T N ∪ {x₀ N}) 1)} ≤ r N) :
    IsMetastableSeq κ x₀ T := by
  let m : ℕ → ℝ := fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal
  let G : ∀ N, ℕ → ℝ := fun N s ↦
    (markovChainLaw (Measure.dirac (x₀ N)) (κ N)).real
      {ω | (s : WithTop ℕ) < Function.hittingAfter ω (T N) 0}
  let M : ℕ → ℕ := fun N ↦ ⌊R N⌋₊ + 1
  have h1_le_R : ∀ᶠ N in atTop, 1 ≤ R N := by
    filter_upwards [hr.eventually (gt_mem_nhds zero_lt_one), htail] with N hr1 htailN
    by_contra! hR1
    have hofReal_lt : ENNReal.ofReal (R N) < 1 := by
      rcases le_or_gt (R N) 0 with hnp | hpos
      · simp [ENNReal.ofReal_eq_zero.2 hnp]
      · simpa using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hR1
    have huniv : {ω : ℕ → S N | ENNReal.ofReal (R N) <
        ENat.toENNReal (Function.hittingAfter ω (T N ∪ {x₀ N}) 1)} = univ :=
      eq_univ_of_forall fun ω ↦ lt_of_lt_of_le hofReal_lt
        (ENat.toENNReal_one ▸ ENat.toENNReal_mono (le_one_hittingAfter_one _ ω))
    have h1_le_r := htailN (x₀ N)
    rw [huniv, Measure.real, measure_univ, ENNReal.toReal_one] at h1_le_r; linarith
  have hm_ge_one : ∀ᶠ N in atTop, 1 ≤ m N := hfin.mono fun N hfinN ↦
    ((κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN).2.2.2.2.2.1
  have hm_top : Tendsto m atTop atTop := Filter.tendsto_atTop.2 fun B ↦ by
    rcases le_or_gt B 1 with hB1 | hB1
    · exact hm_ge_one.mono fun N hN ↦ hB1.trans hN
    · have hB_pos : 0 < B := zero_lt_one.trans hB1
      filter_upwards [h1_le_R, hm_ge_one,
        (tendsto_order.1 hRm).2 (1 / B) (one_div_pos.2 hB_pos)] with N hRN hmN hlt
      have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
      exact ((one_div_lt_one_div hm_pos hB_pos).1
        ((div_le_div_of_nonneg_right hRN hm_pos.le).trans_lt hlt)).le
  have hinv_m : Tendsto (fun N ↦ (1 : ℝ) / m N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_top
  have hMm_zero : Tendsto (fun N ↦ (M N : ℝ) / m N) atTop (𝓝 0) := by
    have hsum : Tendsto (fun N ↦ R N / m N + 1 / m N) atTop (𝓝 0) := by
      simpa only [add_zero] using hRm.add hinv_m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
      (hm_ge_one.mono fun N hmN ↦ div_nonneg (Nat.cast_nonneg _) (zero_lt_one.trans_le hmN).le) ?_
    filter_upwards [h1_le_R, hm_ge_one] with N hRN hmN
    have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
    have hM_le : (M N : ℝ) ≤ R N + 1 := by
      dsimp [M]; push_cast; linarith [Nat.floor_le (zero_le_one.trans hRN)]
    exact (div_le_div_of_nonneg_right hM_le hm_pos.le).trans_eq (add_div _ _ _)
  have hM_tail : ∀ᶠ N in atTop, ∀ x : S N,
      (markovChainLaw (Measure.dirac x) (κ N)).real
        {w | (M N : WithTop ℕ) < Function.hittingAfter w (T N ∪ {x₀ N}) 1} ≤ r N := by
    filter_upwards [h1_le_R, htail] with N hRN htailN x
    refine (measureReal_mono fun w hw ↦ ?_).trans (htailN x)
    rw [mem_ofPred_eq, ofReal_lt_toENNReal_iff_floor_lt (zero_le_one.trans hRN)]
    exact lt_trans (WithTop.coe_lt_coe.2 (Nat.lt_succ_self _)) hw
  rw [isMetastableSeq_iff]
  intro t ht
  have heq_G : ∀ᶠ N in atTop,
      (markovChainLaw (Measure.dirac (x₀ N)) (κ N)).real
        {ω | ENNReal.ofReal (t * m N) <
          ENat.toENNReal (Function.hittingAfter ω (T N) 0)} = G N ⌊t * m N⌋₊ := by
    filter_upwards [hm_ge_one] with N hmN
    refine congrArg (markovChainLaw (Measure.dirac (x₀ N)) (κ N)).real ?_
    ext ω
    exact ofReal_lt_toENNReal_iff_floor_lt (mul_nonneg ht (zero_le_one.trans hmN)) _
  refine Tendsto.congr' (heq_G.mono fun _ hN ↦ hN.symm) ?_
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hfin] with N hfinN
    have hG0 := ((κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN).1
    simpa [G, zero_mul, Real.exp_zero] using hG0.symm
  obtain ⟨hpow_ub_lim, hpow_lb_lim⟩ := tendsto_pow_seq_exp (t := t)
  have hfloor_div : ∀ c : ℝ, 0 < c → Tendsto (fun N ↦ (⌊c * m N⌋₊ : ℝ) / m N) atTop (𝓝 c) :=
    fun c hc ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using (tendsto_const_nhds (x := c)).sub hinv_m) tendsto_const_nhds
      (hm_ge_one.mono fun N hmN ↦ by
        have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
        have hgt : c * m N - 1 ≤ (⌊c * m N⌋₊ : ℝ) :=
          (sub_lt_iff_lt_add.2 (Nat.lt_floor_add_one _)).le
        have h1 : (c * m N - 1) / m N ≤ (⌊c * m N⌋₊ : ℝ) / m N :=
          div_le_div_of_nonneg_right hgt hm_pos.le
        have h2 : c - 1 / m N = (c * m N - 1) / m N := by field_simp [hm_pos.ne']
        have h3 : c - (m N)⁻¹ = c - 1 / m N := by rw [one_div]
        rw [h3, h2]
        exact h1)
      (hm_ge_one.mono fun N hmN ↦ by
        have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
        exact (div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) hm_pos.le).trans_eq
          (mul_div_cancel_right₀ c hm_pos.ne'))
  have hmem_core : ∀ (K : ℕ) (c : ℝ), 0 < c →
      (∀ᶠ N in atTop, G N (⌊c * m N⌋₊) ≤ 1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + r N) ∧
      (∀ᶠ N in atTop, G N (⌊c * m N⌋₊ + M N) + r N < 1 →
        1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - r N ≤ G N (⌊c * m N⌋₊ + M N)) ∧
      (∀ᶠ N in atTop, G N (K * (⌊c * m N⌋₊ + M N)) ≤ (G N ⌊c * m N⌋₊ + r N) ^ K) ∧
      (∀ᶠ N in atTop,
        (max (G N (⌊c * m N⌋₊ + M N) - r N) 0) ^ (K + 1) ≤ G N ((K + 1) * ⌊c * m N⌋₊)) := by
    intro K c hc
    have hev : ∀ᶠ N in atTop,
        (κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤ ∧ 1 ≤ m N ∧
        (∀ x : S N, (markovChainLaw (Measure.dirac x) (κ N)).real
          {w | (M N : WithTop ℕ) < Function.hittingAfter w (T N ∪ {x₀ N}) 1} ≤ r N) ∧
        M N + 1 ≤ ⌊c * m N⌋₊ := by
      filter_upwards [hfin, hm_ge_one, hM_tail,
        (tendsto_order.1 (hfloor_div c hc)).1 (c / 2) (by linarith),
        (tendsto_order.1 hMm_zero).2 (c / 4) (by linarith),
        hm_top.eventually_ge_atTop (8 / c)] with N hfinN hmN hMtailN hb_gt hMm_lt hm_big
      refine ⟨hfinN, hmN, hMtailN, ?_⟩
      have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
      have h1 : (c / 2) * m N < (⌊c * m N⌋₊ : ℝ) := (lt_div_iff₀ hm_pos).1 hb_gt
      have h2 : (M N : ℝ) < (c / 4) * m N := (div_lt_iff₀ hm_pos).1 hMm_lt
      have h3 : (2 : ℝ) ≤ (c / 4) * m N := by
        have := mul_le_mul_of_nonneg_left hm_big (by positivity : 0 ≤ c / 4)
        have hcancel : (c / 4) * (8 / c) = 2 := by field_simp [hc.ne']; ring
        linarith
      exact_mod_cast (show (M N : ℝ) + 1 < (⌊c * m N⌋₊ : ℝ) by linarith).le
    have hblk_all : ∀ N,
        (κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤ → 1 ≤ m N →
        (∀ x : S N, (markovChainLaw (Measure.dirac x) (κ N)).real
          {w | (M N : WithTop ℕ) < Function.hittingAfter w (T N ∪ {x₀ N}) 1} ≤ r N) →
        M N + 1 ≤ ⌊c * m N⌋₊ →
        (G N (⌊c * m N⌋₊) ≤ 1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + r N) ∧
        (G N (⌊c * m N⌋₊ + M N) + r N < 1 →
          1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - r N ≤ G N (⌊c * m N⌋₊ + M N)) ∧
        (G N (K * (⌊c * m N⌋₊ + M N)) ≤ (G N ⌊c * m N⌋₊ + r N) ^ K) ∧
        ((max (G N (⌊c * m N⌋₊ + M N) - r N) 0) ^ (K + 1) ≤ G N ((K + 1) * ⌊c * m N⌋₊)) := by
      intro N hfinN hmN hMtailN hb_gt_M
      have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
      obtain ⟨hG0, hG_anti, hG_bdd, hG_sum, hm_eq, -, -⟩ :=
        (κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN
      have hr_nn : 0 ≤ r N := measureReal_nonneg.trans (hMtailN (x₀ N))
      have hsub := fun s u ↦ (κ N).markovChainLaw_hittingAfter_gt_add_add_le
        (hsingle N) (hT N) hMtailN s u
      have hsup : ∀ s u, (G N (s + M N) - r N) * G N u ≤ G N (s + u) := fun s u ↦ by
        have h := (κ N).sub_mul_le_markovChainLaw_hittingAfter_gt_add (hsingle N) (hT N) hMtailN s u
        have hrG : r N * G N s ≤ r N := by nlinarith [(hG_bdd s).2]
        exact (mul_le_mul_of_nonneg_right (by linarith) (hG_bdd u).1).trans h
      have hblk := approx_memoryless_block_bounds hG0 hG_anti hG_bdd hG_sum hm_eq hm_pos hr_nn
        hsub hsup (by omega : 1 ≤ ⌊c * m N⌋₊)
      have hblk_sub := approx_memoryless_block_bounds hG0 hG_anti hG_bdd hG_sum hm_eq hm_pos hr_nn
        hsub hsup (by omega : 1 ≤ ⌊c * m N⌋₊ - M N)
      have hblk_add := approx_memoryless_block_bounds hG0 hG_anti hG_bdd hG_sum hm_eq hm_pos hr_nn
        hsub hsup (by omega : 1 ≤ ⌊c * m N⌋₊ + M N)
      refine ⟨?_, ?_, hblk.1 K, hblk.2.1 (K + 1)⟩
      · have h1 := hblk_sub.2.2.1
        rw [Nat.sub_add_cancel (by omega : M N ≤ ⌊c * m N⌋₊), Nat.cast_sub (by omega)] at h1
        exact h1
      · intro hlt1
        have h1 := hblk_add.2.2.2 hlt1
        rwa [show ⌊c * m N⌋₊ + M N + M N = ⌊c * m N⌋₊ + 2 * M N by omega] at h1
    exact ⟨hev.mono fun N h ↦ (hblk_all N h.1 h.2.1 h.2.2.1 h.2.2.2).1,
      hev.mono fun N h ↦ (hblk_all N h.1 h.2.1 h.2.2.1 h.2.2.2).2.1,
      hev.mono fun N h ↦ (hblk_all N h.1 h.2.1 h.2.2.1 h.2.2.2).2.2.1,
      hev.mono fun N h ↦ (hblk_all N h.1 h.2.1 h.2.2.1 h.2.2.2).2.2.2⟩
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun v hv ↦ ?_⟩
  · have hpow_lim_2 :
        Tendsto (fun K : ℕ ↦ (1 - t / ((K : ℝ) + 1)) ^ (K + 2)) atTop (𝓝 (Real.exp (-t))) := by
      have hfac : Tendsto (fun K : ℕ ↦ 1 - t / ((K : ℝ) + 1)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun K : ℕ ↦ t * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
        have hsub : Tendsto (fun K : ℕ ↦ 1 - t * (1 / ((K : ℝ) + 1))) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
        exact hsub.congr fun K ↦ by rw [mul_one_div]
      simpa [pow_succ] using hpow_lb_lim.mul hfac
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hpow_lim_2).1 a ha)
    set K₀ := max K (⌈t⌉₊ + 1)
    let c : ℝ := t / ((K₀ : ℝ) + 1)
    have hc_pos : 0 < c := div_pos ht_pos (by positivity)
    have hc_lt1 : c < 1 := (div_lt_one (by positivity)).2 (by
      have : (⌈t⌉₊ : ℝ) + 1 ≤ K₀ := by exact_mod_cast le_max_right K _
      linarith [Nat.le_ceil t])
    have hb_div := hfloor_div c hc_pos
    obtain ⟨hub_ev, hlb_ev, -, hpow_ev⟩ := hmem_core (K₀ + 1) c hc_pos
    have hq₂_lim' : Tendsto
        (fun N ↦ (max (1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - 2 * r N) 0) ^ (K₀ + 2))
        atTop (𝓝 ((1 - c) ^ (K₀ + 2))) := by
      have hsum : Tendsto (fun N ↦ ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N) atTop (𝓝 c) := by
        have hadd := hb_div.add (hMm_zero.const_mul 2)
        have hcongr : Tendsto (fun N ↦ (⌊c * m N⌋₊ : ℝ) / m N + 2 * ((M N : ℝ) / m N))
            atTop (𝓝 c) := by simpa only [mul_zero, add_zero] using hadd
        exact hcongr.congr fun N ↦ by push_cast; ring
      have hinner : Tendsto (fun N ↦ 1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - 2 * r N)
          atTop (𝓝 (1 - c)) := by simpa using (tendsto_const_nhds.sub hsum).sub (hr.const_mul 2)
      have hmax : Tendsto (fun N ↦ max (1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - 2 * r N) 0)
          atTop (𝓝 (1 - c)) := by
        simpa [max_eq_left (by linarith : 0 ≤ 1 - c)] using
          hinner.max (tendsto_const_nhds (x := (0 : ℝ)))
      exact hmax.pow (K₀ + 2)
    have hub_lim : Tendsto
        (fun N ↦ 1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + 2 * r N)
        atTop (𝓝 (1 / (1 + c))) := by
      have hdiff : Tendsto (fun N ↦ ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) atTop (𝓝 c) := by
        have hsub : Tendsto (fun N ↦ (⌊c * m N⌋₊ : ℝ) / m N - (M N : ℝ) / m N) atTop (𝓝 c) := by
          simpa only [sub_zero] using hb_div.sub hMm_zero
        exact hsub.congr fun N ↦ (sub_div _ _ _).symm
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hdiff) (by linarith)).add (hr.const_mul 2)
    have hJb_lim : Tendsto (fun N ↦ (((K₀ + 2) * ⌊c * m N⌋₊ : ℕ) : ℝ) / m N)
        atTop (𝓝 (((K₀ + 2 : ℕ) : ℝ) * c)) := by
      have hmul := hb_div.const_mul ((K₀ + 2 : ℕ) : ℝ)
      exact hmul.congr fun N ↦ by push_cast; ring
    have hK2c : t < ((K₀ + 2 : ℕ) : ℝ) * c := by
      have h1 : ((K₀ : ℝ) + 1) * c = t := mul_div_cancel₀ t (by positivity)
      have h2 : ((K₀ + 2 : ℕ) : ℝ) * c = ((K₀ : ℝ) + 1) * c + c := by push_cast; ring
      linarith
    let mid := (t + ((K₀ + 2 : ℕ) : ℝ) * c) / 2
    filter_upwards [hfin, hm_ge_one, hub_ev, hlb_ev, hpow_ev,
      (tendsto_order.1 hub_lim).2 1 ((div_lt_one (by positivity)).2 (by linarith)),
      (tendsto_order.1 (hfloor_div t ht_pos)).2 mid (by dsimp [mid]; linarith),
      (tendsto_order.1 hJb_lim).1 mid (by dsimp [mid]; linarith),
      (tendsto_order.1 hq₂_lim').1 a (hK K₀ (le_max_left _ _))] with
      N hfinN hmN hubN hlbN hpowN hub_lt1 hk_lt hJb_gt hpow_gt
    have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
    have hG_anti := ((κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN).2.1
    have hG_le : G N (⌊c * m N⌋₊ + M N) ≤ G N ⌊c * m N⌋₊ := hG_anti (Nat.le_add_right _ _)
    have hlt1 : G N (⌊c * m N⌋₊ + M N) + r N < 1 := by linarith
    have hq₂_ge : max (1 - ((⌊c * m N⌋₊ + 2 * M N : ℕ) : ℝ) / m N - 2 * r N) 0 ≤
        max (G N (⌊c * m N⌋₊ + M N) - r N) 0 :=
      max_le_max (by linarith [hlbN hlt1]) le_rfl
    have hk_le : ⌊t * m N⌋₊ ≤ (K₀ + 2) * ⌊c * m N⌋₊ :=
      (Nat.cast_lt.1 ((div_lt_div_iff_of_pos_right hm_pos).1 (hk_lt.trans hJb_gt))).le
    exact hpow_gt.trans_le
      ((pow_le_pow_left₀ (le_max_right _ _) hq₂_ge (K₀ + 2)).trans (hpowN.trans (hG_anti hk_le)))
  · have hpow_lim_m : Tendsto (fun K : ℕ ↦ (1 / (1 + t / ((K : ℝ) + 1))) ^ (K - 1))
        atTop (𝓝 (Real.exp (-t))) := by
      have hfac : Tendsto (fun K : ℕ ↦ 1 / (1 + t / ((K : ℝ) + 1))) atTop (𝓝 1) := by
        have h0 : Tendsto (fun K : ℕ ↦ t * (1 / ((K : ℝ) + 1))) atTop (𝓝 0) := by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t
        have hden : Tendsto (fun K : ℕ ↦ 1 + t / ((K : ℝ) + 1)) atTop (𝓝 1) := by
          have h1 : Tendsto (fun K : ℕ ↦ 1 + t * (1 / ((K : ℝ) + 1))) atTop (𝓝 1) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
          exact h1.congr fun K ↦ by rw [mul_one_div]
        have hinv : Tendsto (fun K : ℕ ↦ (1 + t / ((K : ℝ) + 1))⁻¹) atTop (𝓝 1) := by
          simpa using hden.inv₀ one_ne_zero
        exact hinv.congr fun K ↦ (one_div _).symm
      have hdiv_lim : Tendsto
          (fun K : ℕ ↦ (1 / (1 + t / ((K : ℝ) + 1))) ^ K / (1 / (1 + t / ((K : ℝ) + 1))))
          atTop (𝓝 (Real.exp (-t))) := by
        have h_eq : Real.exp (-t) / 1 = Real.exp (-t) := div_one _
        exact h_eq ▸ (hpow_ub_lim.div hfac one_ne_zero)
      refine hdiv_lim.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with K hK1
      have hne : (1 / (1 + t / ((K : ℝ) + 1))) ≠ 0 := by positivity
      have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK1).symm
      rw [show (1 / (1 + t / ((K : ℝ) + 1))) ^ K =
          (1 / (1 + t / ((K : ℝ) + 1))) ^ (K - 1) * (1 / (1 + t / ((K : ℝ) + 1))) by
        rw [← pow_succ, ← hK_eq]]
      exact mul_div_cancel_right₀ _ hne
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hpow_lim_m).2 v hv)
    set K₀ := max K (max (⌈t⌉₊ + 1) 2)
    let c : ℝ := t / ((K₀ : ℝ) + 1)
    have hc_pos : 0 < c := div_pos ht_pos (by positivity)
    have hb_div := hfloor_div c hc_pos
    obtain ⟨hub_ev, -, hpow_ev, -⟩ := hmem_core (K₀ - 1) c hc_pos
    have hub_pow_lim : Tendsto
        (fun N ↦ (1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + 2 * r N) ^ (K₀ - 1))
        atTop (𝓝 ((1 / (1 + c)) ^ (K₀ - 1))) := by
      have hdiff : Tendsto (fun N ↦ ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) atTop (𝓝 c) := by
        have hsub : Tendsto (fun N ↦ (⌊c * m N⌋₊ : ℝ) / m N - (M N : ℝ) / m N) atTop (𝓝 c) := by
          simpa only [sub_zero] using hb_div.sub hMm_zero
        exact hsub.congr fun N ↦ (sub_div _ _ _).symm
      have hbase : Tendsto
          (fun N ↦ 1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + 2 * r N)
          atTop (𝓝 (1 / (1 + c))) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add hdiff) (by linarith)).add (hr.const_mul 2)
      exact hbase.pow (K₀ - 1)
    have hJbM_lim : Tendsto (fun N ↦ (((K₀ - 1) * (⌊c * m N⌋₊ + M N) : ℕ) : ℝ) / m N)
        atTop (𝓝 (((K₀ - 1 : ℕ) : ℝ) * c)) := by
      have hadd : Tendsto (fun N ↦ (⌊c * m N⌋₊ : ℝ) / m N + (M N : ℝ) / m N) atTop (𝓝 c) := by
        simpa only [add_zero] using hb_div.add hMm_zero
      exact (hadd.const_mul ((K₀ - 1 : ℕ) : ℝ)).congr fun N ↦ by push_cast; ring
    have hKm_lt : ((K₀ - 1 : ℕ) : ℝ) * c < t := by
      have hK2 : 2 ≤ K₀ := (le_max_right _ _).trans (le_max_right K _)
      have h1 : ((K₀ : ℝ) + 1) * c = t := mul_div_cancel₀ t (by positivity)
      have hlt : ((K₀ - 1 : ℕ) : ℝ) < (K₀ : ℝ) + 1 := by
        exact_mod_cast (by omega : K₀ - 1 < K₀ + 1)
      nlinarith
    let mid := (((K₀ - 1 : ℕ) : ℝ) * c + t) / 2
    filter_upwards [hfin, hm_ge_one, hM_tail, hub_ev, hpow_ev,
      (tendsto_order.1 hJbM_lim).2 mid (by dsimp [mid]; linarith),
      (tendsto_order.1 (hfloor_div t ht_pos)).1 mid (by dsimp [mid]; linarith),
      (tendsto_order.1 hub_pow_lim).2 v (hK K₀ (le_max_left _ _))] with
      N hfinN hmN hMtailN hubN hpowN hJbM_lt hk_gt hpow_lt
    have hm_pos : 0 < m N := zero_lt_one.trans_le hmN
    obtain ⟨-, hG_anti, hG_bdd, -, -, -, -⟩ :=
      (κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN
    have hr_nn : 0 ≤ r N := measureReal_nonneg.trans (hMtailN (x₀ N))
    have hq₁_le : G N ⌊c * m N⌋₊ + r N ≤
        1 / (1 + ((⌊c * m N⌋₊ : ℝ) - (M N : ℝ)) / m N) + 2 * r N := by linarith
    have hJbM_le : (K₀ - 1) * (⌊c * m N⌋₊ + M N) ≤ ⌊t * m N⌋₊ :=
      (Nat.cast_lt.1 ((div_lt_div_iff_of_pos_right hm_pos).1 (hJbM_lt.trans hk_gt))).le
    exact lt_of_le_of_lt ((hG_anti hJbM_le).trans
      (hpowN.trans (pow_le_pow_left₀ (add_nonneg (hG_bdd _).1 hr_nn) hq₁_le (K₀ - 1)))) hpow_lt

/-- **Weak-convergence form of FMNS pathwise metastability**: under the hypotheses of
`isMetastableSeq_of_return_or_hit_tail`, the rescaled entrance-time laws converge weakly in
`ProbabilityMeasure ℝ` to `expMeasure 1`. -/
theorem tendsto_expMeasure_of_return_or_hit_tail {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N))
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (S N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hfin : ∀ᶠ N in atTop, (κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤)
    {R r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hRm : Tendsto (fun N ↦ R N / ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop (𝓝 0))
    (htail : ∀ᶠ N in atTop, ∀ x : S N,
      (markovChainLaw (Measure.dirac x) (κ N)).real
        {ω | ENNReal.ofReal (R N) <
          ENat.toENNReal (Function.hittingAfter ω (T N ∪ {x₀ N}) 1)} ≤ r N) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(markovChainLaw (Measure.dirac (x₀ N)) (κ N)).map
        (fun ω ↦ (ENat.toENNReal (Function.hittingAfter ω (T N) 0)).toReal /
          ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal), inferInstance⟩)
      atTop (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure zero_lt_one⟩) := by
  have hmeta := isMetastableSeq_of_return_or_hit_tail κ x₀ T hx₀ hsingle hT hfin hr hRm htail
  rw [isMetastableSeq_def] at hmeta
  exact hmeta.tendsto_expMeasure
    (.of_forall fun N ↦ (measurable_toENNReal_hittingAfter (hT N) 0).aemeasurable)
    (hfin.mono fun N hfinN ↦ ((κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN).2.2.2.2.2.2)
    (hfin.mono fun N hfinN ↦ zero_lt_one.trans_le
      ((κ N).meanSetHittingTime_properties (hx₀ N) (hT N) hfinN).2.2.2.2.2.1)

/-- **Interior `hittingAfter ... 0` metastability criterion**: when `m N → ∞`, it suffices to check
the return-or-hit tail bound on interior states `x ∉ T N ∪ {x₀ N}` for `hittingAfter ... 0` with
`0 ≤ R N` eventually. -/
theorem isMetastableSeq_of_interior_return_or_hit_tail {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N))
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (S N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hm_top : Tendsto (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop atTop)
    {R r : ℕ → ℝ} (hR : ∀ᶠ N in atTop, 0 ≤ R N)
    (hr : Tendsto r atTop (𝓝 0))
    (hRm : Tendsto (fun N ↦ R N / ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop (𝓝 0))
    (htail : ∀ᶠ N in atTop, ∀ x ∉ T N ∪ {x₀ N},
      (markovChainLaw (Measure.dirac x) (κ N)).real
        {ω | ENNReal.ofReal (R N) <
          ENat.toENNReal (Function.hittingAfter ω (T N ∪ {x₀ N}) 0)} ≤ r N) :
    IsMetastableSeq κ x₀ T := by
  let m : ℕ → ℝ := fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal
  have hfin : ∀ᶠ N in atTop, (κ N).meanSetHittingTime (T N) (x₀ N) ≠ ⊤ :=
    (hm_top.eventually_gt_atTop 0).mono fun N hpos htop ↦ by
      rw [htop, ENNReal.toReal_top] at hpos; exact lt_irrefl 0 hpos
  let R' : ℕ → ℝ := fun N ↦ R N + 1
  let r' : ℕ → ℝ := fun N ↦ max (r N) 0
  have hr' : Tendsto r' atTop (𝓝 0) := by
    simpa only [max_self] using hr.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hinv_m : Tendsto (fun N ↦ (1 : ℝ) / m N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hm_top
  have hR'm : Tendsto (fun N ↦ R' N / m N) atTop (𝓝 0) := by
    have hadd : Tendsto (fun N ↦ R N / m N + 1 / m N) atTop (𝓝 0) := by
      simpa only [add_zero] using hRm.add hinv_m
    exact hadd.congr fun N ↦ (add_div _ _ _).symm
  refine isMetastableSeq_of_return_or_hit_tail κ x₀ T hx₀ hsingle hT hfin hr' hR'm ?_
  filter_upwards [hR, htail] with N hRN htailN x
  have hr'_nn : 0 ≤ r' N := le_max_right _ _
  let U : Set (S N) := T N ∪ {x₀ N}
  have hUm : MeasurableSet U := (hT N).union (hsingle N)
  let E : Set (ℕ → S N) :=
    {v | ENNReal.ofReal (R N) < ENat.toENNReal (Function.hittingAfter v U 0)}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioi : MeasurableSet (Ioi (ENNReal.ofReal (R N)))).preimage
      (measurable_toENNReal_hittingAfter hUm 0)
  have hev_eq : {ω : ℕ → S N | ENNReal.ofReal (R' N) <
      ENat.toENNReal (Function.hittingAfter ω U 1)} = (shift (S N))^[1] ⁻¹' E := by
    ext ω
    simp only [R', E, Function.iterate_one, mem_ofPred_eq, mem_preimage,
      hittingAfter_one_eq_one_add_shift]
    have hcalc : ENat.toENNReal ((1 : WithTop ℕ) +
        Function.hittingAfter (shift (S N) ω) U 0) =
        1 + ENat.toENNReal (Function.hittingAfter (shift (S N) ω) U 0) :=
      (ENat.toENNReal_add 1 _).trans (by rw [ENat.toENNReal_one])
    rw [ENNReal.ofReal_add hRN zero_le_one, ENNReal.ofReal_one,
      add_comm (ENNReal.ofReal (R N)) 1, hcalc]
    exact ENNReal.add_lt_add_iff_left ENNReal.one_ne_top
  have hmeas_le : markovChainLaw (Measure.dirac x) (κ N) ((shift (S N))^[1] ⁻¹' E) ≤
      ENNReal.ofReal (r' N) := by
    rw [← Measure.map_apply (measurable_shift_iterate 1) hEm,
      Measure.markovChainLaw_map_shift_iterate, pow_one, Measure.dirac_bind (κ N).measurable,
      Measure.markovChainLaw_eq_comp,
      Measure.bind_apply hEm (κ N).markovChainKernel.measurable.aemeasurable]
    calc ∫⁻ y, (κ N).markovChainKernel y E ∂(κ N x)
        ≤ ∫⁻ _, ENNReal.ofReal (r' N) ∂(κ N x) := lintegral_mono fun y ↦ by
          rw [markovChainKernel_apply]
          by_cases hy : y ∈ U
          · have hnull : markovChainLaw (Measure.dirac y) (κ N) E = 0 := by
              refine measure_mono_null (s := E) (t := {v : ℕ → S N | v 0 ∉ U}) ?_
                (ae_iff.1 ((κ N).ae_eval_zero_mem_of_mem hUm hy))
              intro v hv hv0
              have h0 : Function.hittingAfter v U 0 = 0 :=
                le_bot_iff.1 (Function.hittingAfter_le_of_mem le_rfl hv0)
              simp only [E, mem_ofPred_eq, h0, show (0 : WithTop ℕ) = (0 : ENat) from rfl,
                ENat.toENNReal_zero] at hv
              exact (not_lt_zero hv).elim
            simp [hnull]
          · rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal ((htailN y hy).trans (le_max_left _ _))
      _ = ENNReal.ofReal (r' N) := by simp
  rw [hev_eq]
  simpa only [Measure.real, ENNReal.toReal_ofReal hr'_nn] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le

/-- **Uniform mean return-or-hit ratio criterion for metastability**: if `m N → ∞` and the worst
expected entrance time into `T N ∪ {x₀ N}` from `x ∉ T N ∪ {x₀ N}` is bounded by `B N` with
`B N / m N → 0`, then `Kernel.IsMetastableSeq κ x₀ T` holds. -/
theorem isMetastableSeq_of_sup_meanSetHittingTime_div_tendsto_zero
    {S : ℕ → Type*} [∀ N, MeasurableSpace (S N)]
    (κ : ∀ N, Kernel (S N) (S N)) [∀ N, IsMarkovKernel (κ N)]
    (x₀ : ∀ N, S N) (T : ∀ N, Set (S N))
    (hx₀ : ∀ N, x₀ N ∉ T N)
    (hsingle : ∀ N, MeasurableSet ({x₀ N} : Set (S N)))
    (hT : ∀ N, MeasurableSet (T N))
    (hm_top : Tendsto (fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop atTop)
    {B : ℕ → ℝ}
    (hBm : Tendsto (fun N ↦ B N / ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal) atTop (𝓝 0))
    (hB_bound : ∀ᶠ N in atTop, ∀ x ∉ T N ∪ {x₀ N},
      (κ N).meanSetHittingTime (T N ∪ {x₀ N}) x ≤ ENNReal.ofReal (B N)) :
    IsMetastableSeq κ x₀ T := by
  let m : ℕ → ℝ := fun N ↦ ((κ N).meanSetHittingTime (T N) (x₀ N)).toReal
  let B' : ℕ → ℝ := fun N ↦ max (B N) 1
  let R : ℕ → ℝ := fun N ↦ Real.sqrt (B' N * m N)
  let r : ℕ → ℝ := fun N ↦ B' N / R N
  have hB'm : Tendsto (fun N ↦ B' N / m N) atTop (𝓝 0) := by
    have hinv : Tendsto (fun N ↦ (1 : ℝ) / m N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hm_top
    have hmax : Tendsto (fun N ↦ max (B N / m N) (1 / m N)) atTop (𝓝 0) := by
      simpa only [max_self] using hBm.max hinv
    exact hmax.congr' ((hm_top.eventually_gt_atTop 0).mono fun N hm_pos ↦ by
      have hm_pos' : 0 < m N := hm_pos
      have h := (max_div_div_right hm_pos'.le (B N) 1).symm
      simpa only [one_div] using h.symm)
  have hsqrt_lim : Tendsto (fun N ↦ Real.sqrt (B' N / m N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hB'm
  have hr : Tendsto r atTop (𝓝 0) := hsqrt_lim.congr'
    ((hm_top.eventually_gt_atTop 0).mono fun N hm_pos ↦ by
      have hB'_pos : 0 < B' N := zero_lt_one.trans_le (le_max_right _ _)
      dsimp [r, R]
      rw [Real.sqrt_div hB'_pos.le, Real.sqrt_mul hB'_pos.le]
      have hsq : Real.sqrt (B' N) * Real.sqrt (B' N) = B' N := Real.mul_self_sqrt hB'_pos.le
      calc Real.sqrt (B' N) / Real.sqrt (m N)
          = (Real.sqrt (B' N) * Real.sqrt (B' N)) / (Real.sqrt (B' N) * Real.sqrt (m N)) := by
            field_simp [(Real.sqrt_pos.2 hB'_pos).ne', (Real.sqrt_pos.2 hm_pos).ne']
        _ = B' N / (Real.sqrt (B' N) * Real.sqrt (m N)) := by rw [hsq])
  have hRm : Tendsto (fun N ↦ R N / m N) atTop (𝓝 0) := hsqrt_lim.congr'
    ((hm_top.eventually_gt_atTop 0).mono fun N hm_pos ↦ by
      have hB'_pos : 0 < B' N := zero_lt_one.trans_le (le_max_right _ _)
      dsimp [R]
      rw [Real.sqrt_div hB'_pos.le, Real.sqrt_mul hB'_pos.le]
      have hsq : Real.sqrt (m N) * Real.sqrt (m N) = m N := Real.mul_self_sqrt hm_pos.le
      calc Real.sqrt (B' N) / Real.sqrt (m N)
          = (Real.sqrt (B' N) * Real.sqrt (m N)) / (Real.sqrt (m N) * Real.sqrt (m N)) := by
            field_simp [(Real.sqrt_pos.2 hm_pos).ne']
        _ = Real.sqrt (B' N) * Real.sqrt (m N) / m N := by rw [hsq])
  refine isMetastableSeq_of_interior_return_or_hit_tail κ x₀ T hx₀ hsingle hT hm_top
    (.of_forall fun _ ↦ Real.sqrt_nonneg _) hr hRm ?_
  filter_upwards [hm_top.eventually_gt_atTop 0, hB_bound] with N hm_pos hBN x hx
  have hB'_pos : 0 < B' N := zero_lt_one.trans_le (le_max_right _ _)
  have hR_pos : 0 < R N := Real.sqrt_pos.2 (mul_pos hB'_pos hm_pos)
  let U := T N ∪ {x₀ N}
  let P_x := markovChainLaw (Measure.dirac x) (κ N)
  let E : Set (ℕ → S N) :=
    {ω | ENNReal.ofReal (R N) < ENat.toENNReal (Function.hittingAfter ω U 0)}
  have hEm : MeasurableSet E :=
    (measurableSet_Ioi : MeasurableSet (Ioi (ENNReal.ofReal (R N)))).preimage
      (measurable_toENNReal_hittingAfter ((hT N).union (hsingle N)) 0)
  have hmarkov : ENNReal.ofReal (R N) * P_x E ≤ ENNReal.ofReal (B' N) := by
    calc ENNReal.ofReal (R N) * P_x E
        = ∫⁻ ω, E.indicator (fun _ ↦ ENNReal.ofReal (R N)) ω ∂P_x :=
          (lintegral_indicator_const hEm _).symm
      _ ≤ ∫⁻ ω, ENat.toENNReal (Function.hittingAfter ω U 0) ∂P_x :=
          lintegral_mono fun ω ↦ by
            by_cases hω : ω ∈ E
            · rw [Set.indicator_of_mem hω]; exact (hω : ENNReal.ofReal (R N) < _).le
            · rw [Set.indicator_of_notMem hω]; exact bot_le
      _ = (κ N).meanSetHittingTime U x := (meanSetHittingTime_def (κ N) U x).symm
      _ ≤ ENNReal.ofReal (B N) := hBN x hx
      _ ≤ ENNReal.ofReal (B' N) := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le,
    ENNReal.toReal_ofReal hB'_pos.le] at hreal
  exact (le_div_iff₀' hR_pos).2 hreal

end PathwiseMetastability

/-! ### `[Nontrivial]` Markov-chain witnesses and hypothesis-sharpness counterexample -/

section WitnessesAndSharpness

private lemma ae_trajectory_deterministic {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {f : α → α} (hf : Measurable f) (x₀ : α) :
    ∀ᵐ ω ∂markovChainLaw (Measure.dirac x₀) (Kernel.deterministic f hf),
      ∀ k : ℕ, ω k = f^[k] x₀ := by
  let κ := Kernel.deterministic f hf
  have hmarg : ∀ k : ℕ,
      (markovChainLaw (Measure.dirac x₀) κ).map (fun ω ↦ ω k) =
        Measure.dirac (f^[k] x₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [markovChainLaw_map_eval_succ, ih, Measure.dirac_bind κ.measurable,
        Kernel.deterministic_apply, Function.iterate_succ_apply']
  rw [ae_all_iff]
  intro k
  rw [ae_iff]
  change (markovChainLaw (Measure.dirac x₀) κ) ((fun ω : ℕ → α ↦ ω k) ⁻¹' {f^[k] x₀}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_singleton _).compl, hmarg k,
    Measure.dirac_apply' _ (measurableSet_singleton _).compl]
  simp

/-- **Genuine `[Nontrivial]` metastable Markov chain on `Bool`:** escaping from `false` to
absorbing `true` with probability `1 / (N + 2)` satisfies all hypotheses of
`isMetastableSeq_of_return_or_hit_tail` with exact mean hitting time `N + 2` and
`IsMetastableSeq`. -/
theorem exists_bool_isMetastableSeq :
    ∃ κ : ℕ → Kernel Bool Bool,
      (∀ N, IsMarkovKernel (κ N)) ∧ ∀ [∀ N, IsMarkovKernel (κ N)],
        (∀ N, (κ N) false {true} = 1 / ((N : ℝ≥0∞) + 2) ∧
          (κ N).meanSetHittingTime {true} false = (N : ℝ≥0∞) + 2) ∧
        IsMetastableSeq κ (fun _ ↦ false) (fun _ ↦ {true}) ∧
        ¬ HasHittingCutoffSeq κ (fun _ ↦ false) (fun _ ↦ {true}) := by
  let p : ℕ → ℝ≥0∞ := fun N ↦ 1 / ((N : ℝ≥0∞) + 2)
  let q : ℕ → ℝ≥0∞ := fun N ↦ ((N : ℝ≥0∞) + 1) / ((N : ℝ≥0∞) + 2)
  let step : ℕ → Bool → Measure Bool := fun N b ↦
    if b then Measure.dirac true else q N • Measure.dirac false + p N • Measure.dirac true
  have hprob : ∀ N b, IsProbabilityMeasure (step N b) := fun N b ↦ by
    refine ⟨?_⟩
    cases b with
    | true => simp [step]
    | false =>
      have hne0 : ((N : ℝ≥0∞) + 2) ≠ 0 := by positivity
      have hne_top : ((N : ℝ≥0∞) + 2) ≠ ⊤ := by finiteness
      simp only [step, Bool.false_eq_true, ↓reduceIte, add_apply, smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
      dsimp only [q, p]
      rw [← ENNReal.add_div, show (N : ℝ≥0∞) + 1 + 1 = (N : ℝ≥0∞) + 2 by ring]
      exact ENNReal.div_self hne0 hne_top
  let κ : ℕ → Kernel Bool Bool := fun N ↦ ⟨step N, measurable_of_countable _⟩
  refine ⟨κ, fun N ↦ ⟨fun b ↦ hprob N b⟩, fun {_} ↦ ?_⟩
  have hκ_prob : ∀ N, (κ N) false {true} = p N := fun N ↦ by
    change step N false {true} = p N; simp [step]
  have hmean : ∀ N, (κ N).meanSetHittingTime {true} false = (N : ℝ≥0∞) + 2 := fun N ↦ by
    let g : Bool → ℝ≥0∞ := fun b ↦ if b then 0 else (N : ℝ≥0∞) + 2
    have hne0 : ((N : ℝ≥0∞) + 2) ≠ 0 := by positivity
    have hne_top : ((N : ℝ≥0∞) + 2) ≠ ⊤ := by finiteness
    have hg_eq := ((κ N).eq_meanSetHittingTime_of_finite (A := {true}) (g := g)
      (measurableSet_singleton true) (measurable_of_countable g)
      (fun b ↦ by cases b <;> [exact hne_top; simp [g]])
      (fun b hb ↦ by rw [mem_singleton_iff.1 hb]; rfl)
      (fun b hb ↦ by
        cases b with
        | true => exact absurd (mem_singleton true) hb
        | false =>
          change (N : ℝ≥0∞) + 2 = 1 + ∫⁻ y, g y ∂(step N false)
          rw [show step N false = q N • Measure.dirac false + p N • Measure.dirac true from rfl,
            lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
            lintegral_dirac' _ (measurable_of_countable g),
            lintegral_dirac' _ (measurable_of_countable g)]
          simp only [g, Bool.false_eq_true, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, q]
          rw [ENNReal.div_mul_cancel hne0 hne_top]; ring)
      (fun b ↦ ⟨1, by
        rw [pow_one]
        cases b with
        | true => change 0 < Measure.dirac true {true}; simp
        | false => rw [hκ_prob N]; exact ENNReal.div_pos one_ne_zero hne_top⟩)
      false)
    exact hg_eq.symm
  have hmeta : IsMetastableSeq κ (fun _ ↦ false) (fun _ ↦ {true}) := by
    refine isMetastableSeq_of_return_or_hit_tail κ (fun _ ↦ false) (fun _ ↦ {true})
      (fun _ ↦ by simp) (fun _ ↦ measurableSet_singleton _) (fun _ ↦ measurableSet_singleton _)
      (.of_forall fun N ↦ by rw [hmean N]; finiteness)
      (R := fun _ ↦ 1) (r := fun _ ↦ 0) tendsto_const_nhds ?_ ?_
    · have heq : (fun N : ℕ ↦ (1 : ℝ) / ((κ N).meanSetHittingTime {true} false).toReal) =
          fun N : ℕ ↦ 1 / ((N : ℝ) + 2) := funext fun N ↦ by
        rw [hmean N, ENNReal.toReal_add (ENNReal.natCast_ne_top (n := N)) (by norm_num),
          ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
      rw [heq]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
        fun N ↦ by simp [add_assoc]; norm_num
    · refine .of_forall fun N b ↦ ?_
      have huniv : ({true} ∪ {false} : Set Bool) = univ := by ext x; cases x <;> simp
      have hempty : {ω : ℕ → Bool | ENNReal.ofReal 1 <
          ENat.toENNReal (Function.hittingAfter ω ({true} ∪ {false}) 1)} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
        have h1 : Function.hittingAfter ω ({true} ∪ {false} : Set Bool) 1 = 1 := by
          rw [huniv]
          exact Function.hittingAfter_univ ω 1
        rw [mem_ofPred_eq, h1, show (1 : WithTop ℕ) = (1 : ENat) from rfl,
          ENat.toENNReal_one, ENNReal.ofReal_one] at hω
        exact lt_irrefl 1 hω
      rw [hempty, measureReal_empty]
  exact ⟨fun N ↦ ⟨hκ_prob N, hmean N⟩, hmeta,
    fun hcut ↦ not_isMetastableSeq_and_hasHittingCutoffSeq κ _ _ ⟨hmeta, hcut⟩⟩

/-- **Genuine `[Nontrivial]` deterministic progression chain on `Fin (N + 2)`** exhibiting
`HasHittingCutoffSeq` (and hence `¬ IsMetastableSeq`) with diverging mean hitting time `N + 1`. -/
theorem exists_fin_hasHittingCutoffSeq :
    ∃ κ : ∀ N : ℕ, Kernel (Fin (N + 2)) (Fin (N + 2)),
      (∀ N, IsMarkovKernel (κ N)) ∧ ∀ [∀ N, IsMarkovKernel (κ N)],
        (∀ N, (κ N).meanSetHittingTime {Fin.last (N + 1)} 0 = (N : ℝ≥0∞) + 1) ∧
        HasHittingCutoffSeq κ (fun _ ↦ 0) (fun N ↦ {Fin.last (N + 1)}) ∧
        ¬ IsMetastableSeq κ (fun _ ↦ 0) (fun N ↦ {Fin.last (N + 1)}) := by
  let step : ∀ N : ℕ, Fin (N + 2) → Fin (N + 2) := fun N i ↦
    if h : i.val + 1 < N + 2 then ⟨i.val + 1, h⟩ else Fin.last (N + 1)
  let κ : ∀ N : ℕ, Kernel (Fin (N + 2)) (Fin (N + 2)) := fun N ↦
    Kernel.deterministic (step N) (measurable_of_countable _)
  refine ⟨κ, fun _ ↦ inferInstance, fun {_} ↦ ?_⟩
  have hiter : ∀ (N k : ℕ), (step N)^[k] 0 = ⟨min k (N + 1), by omega⟩ := fun N k ↦ by
    induction k with
    | zero => ext; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext
      by_cases hk : min k (N + 1) + 1 < N + 2
      · simp only [step, hk, ↓reduceDIte]; omega
      · simp only [step, hk, ↓reduceDIte, Fin.val_last]; omega
  have hhit_traj : ∀ N,
      Function.hittingAfter (fun k ↦ (step N)^[k] 0) {Fin.last (N + 1)} 0 =
        ((N + 1 : ℕ) : WithTop ℕ) := fun N ↦ by
    apply le_antisymm
    · refine Function.hittingAfter_le_of_mem (f := fun k ↦ (step N)^[k] 0) (Nat.zero_le _) ?_
      change (step N)^[N + 1] 0 = Fin.last (N + 1)
      rw [hiter N (N + 1)]; ext; simp
    · rw [← not_lt]
      intro hlt
      have hle : Function.hittingAfter (fun k ↦ (step N)^[k] 0) {Fin.last (N + 1)} 0 ≤
          (N : WithTop ℕ) := by
        induction h : Function.hittingAfter (fun k ↦ (step N)^[k] 0) {Fin.last (N + 1)} 0
            using WithTop.recTopCoe with
        | top => exact absurd (h ▸ hlt) not_top_lt
        | coe j =>
          exact WithTop.coe_le_coe.2 (Nat.lt_succ_iff.1 (WithTop.coe_lt_coe.1 (h ▸ hlt)))
      obtain ⟨j, ⟨_, hjN⟩, hj_mem⟩ := (Function.hittingAfter_le_iff (t := N)).1 hle
      change (step N)^[j] 0 = Fin.last (N + 1) at hj_mem
      rw [hiter N j] at hj_mem
      have := congrArg Fin.val hj_mem
      simp only [Fin.val_last] at this
      omega
  have hae_hit : ∀ N, ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : Fin (N + 2))) (κ N),
      Function.hittingAfter ω {Fin.last (N + 1)} 0 = ((N + 1 : ℕ) : WithTop ℕ) :=
    fun N ↦ (ae_trajectory_deterministic (f := step N) (measurable_of_countable _) 0).mono
      fun ω hω ↦ by rw [show ω = fun k ↦ (step N)^[k] 0 from funext hω, hhit_traj N]
  have hmean : ∀ N, (κ N).meanSetHittingTime {Fin.last (N + 1)} 0 = (N : ℝ≥0∞) + 1 := fun N ↦ by
    rw [meanSetHittingTime_def]
    have hae_enn : ∀ᵐ ω ∂markovChainLaw (Measure.dirac (0 : Fin (N + 2))) (κ N),
        ENat.toENNReal (Function.hittingAfter ω {Fin.last (N + 1)} 0) =
          (N : ℝ≥0∞) + 1 := (hae_hit N).mono fun ω hω ↦ by
      rw [hω, show ((N + 1 : ℕ) : WithTop ℕ) = ((N + 1 : ℕ) : ENat) from rfl, ENat.toENNReal_coe,
        Nat.cast_add, Nat.cast_one]
    rw [lintegral_congr_ae hae_enn, MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hcut : HasHittingCutoffSeq κ (fun _ ↦ 0) (fun N ↦ {Fin.last (N + 1)}) := by
    rw [hasHittingCutoffSeq_def]
    refine hasAsymptoticCutoff_of_tendsto_measureReal_abs_sub_ge
      (.of_forall fun N ↦ by
        rw [hmean N, ENNReal.toReal_add (ENNReal.natCast_ne_top (n := N)) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
        positivity)
      fun ε hε ↦ tendsto_const_nhds.congr' (.of_forall fun N ↦ ?_)
    have hnull : markovChainLaw (Measure.dirac (0 : Fin (N + 2))) (κ N)
        {ω | ε ≤ |(ENat.toENNReal (Function.hittingAfter ω {Fin.last (N + 1)} 0)).toReal /
          ((κ N).meanSetHittingTime {Fin.last (N + 1)} 0).toReal - 1|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_hit N] with ω hω
      simp only [hω, hmean N,
        show ((N + 1 : ℕ) : WithTop ℕ) = ((N + 1 : ℕ) : ENat) from rfl,
        Nat.cast_add, Nat.cast_one,
        ENNReal.toReal_add (ENNReal.natCast_ne_top (n := N)) ENNReal.one_ne_top,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
      have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have hcoe_top : (ENat.toENNReal ((N : ENat) + 1)).toReal = (N : ℝ) + 1 := by
        rw [show ((N : ENat) + 1) = (((N + 1 : ℕ) : ENat)) by push_cast; rfl,
          ENat.toENNReal_coe, Nat.cast_add, Nat.cast_one,
          ENNReal.toReal_add (ENNReal.natCast_ne_top (n := N)) ENNReal.one_ne_top,
          ENNReal.toReal_natCast, ENNReal.toReal_one]
      change ¬ (ε ≤ |(ENat.toENNReal ((N : ENat) + 1)).toReal / ((N : ℝ) + 1) - 1|)
      rw [hcoe_top, div_self hpos.ne', sub_self, abs_zero, not_le]
      exact hε
    change (0 : ℝ) = (markovChainLaw (Measure.dirac 0) (κ N)).real _
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  exact ⟨hmean, hcut, fun hmeta ↦ not_isMetastableSeq_and_hasHittingCutoffSeq κ _ _ ⟨hmeta, hcut⟩⟩

/-- **Sharpness of `m N → ∞` in `isMetastableSeq_of_interior_return_or_hit_tail`:** on `Bool`
with deterministic transition `b ↦ true`, origin `false`, target `{true}`, and
`R N = r N = 1 / (N + 2) > 0`, one has `R N / m N → 0`, `r N → 0`, and
`sup_x P_x(hittingAfter ... ({true} ∪ {false}) 0 > R N) = 0 ≤ r N` for all `x : Bool`, yet
`HasHittingCutoffSeq` holds and `¬ IsMetastableSeq`. -/
theorem exists_hittingAfter_zero_not_isMetastableSeq :
    ∃ (κ : ℕ → Kernel Bool Bool) (R r : ℕ → ℝ),
      (∀ N, IsMarkovKernel (κ N)) ∧ ∀ [∀ N, IsMarkovKernel (κ N)],
        (∀ N, 0 < R N ∧ (κ N).meanSetHittingTime {true} false = 1) ∧
        Tendsto r atTop (𝓝 0) ∧
        Tendsto (fun N ↦ R N / ((κ N).meanSetHittingTime {true} false).toReal) atTop (𝓝 0) ∧
        (∀ N (x : Bool),
          (markovChainLaw (Measure.dirac x) (κ N)).real
            {ω | ENNReal.ofReal (R N) <
              ENat.toENNReal (Function.hittingAfter ω ({true} ∪ {false}) 0)} ≤ r N) ∧
        HasHittingCutoffSeq κ (fun _ ↦ false) (fun _ ↦ {true}) ∧
        ¬ IsMetastableSeq κ (fun _ ↦ false) (fun _ ↦ {true}) := by
  let step : Bool → Bool := fun _ ↦ true
  let κ : ℕ → Kernel Bool Bool := fun _ ↦ Kernel.deterministic step (measurable_of_countable _)
  let R : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 2)
  refine ⟨κ, R, R, fun _ ↦ inferInstance, fun {_} ↦ ?_⟩
  have hae_hit : ∀ N, ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (κ N),
      Function.hittingAfter ω {true} 0 = 1 := fun N ↦ by
    filter_upwards [ae_trajectory_deterministic (f := step) (measurable_of_countable _) false]
      with ω hω
    have h0 : ω 0 = false := hω 0
    have h1 : ω 1 = true := hω 1
    apply le_antisymm
    · exact Function.hittingAfter_le_of_mem (Nat.zero_le 1) (mem_singleton_iff.2 h1)
    · rw [← not_lt]
      intro hlt
      have h0_le : Function.hittingAfter ω {true} 0 ≤ 0 := by
        induction h : Function.hittingAfter ω {true} 0 using WithTop.recTopCoe with
        | top => exact absurd (h ▸ hlt) not_top_lt
        | coe j =>
          exact WithTop.coe_le_coe.2 (Nat.lt_one_iff.1 (WithTop.coe_lt_coe.1 (h ▸ hlt))).le
      obtain ⟨j, ⟨_, hj0⟩, hj_mem⟩ := (Function.hittingAfter_le_iff (t := 0)).1 h0_le
      have : j = 0 := by omega
      subst this; simp [h0] at hj_mem
  have hmean : ∀ N, (κ N).meanSetHittingTime {true} false = 1 := fun N ↦ by
    rw [meanSetHittingTime_def]
    have hae_enn : ∀ᵐ ω ∂markovChainLaw (Measure.dirac false) (κ N),
        ENat.toENNReal (Function.hittingAfter ω {true} 0) = 1 :=
      (hae_hit N).mono fun ω hω ↦ by
        rw [hω, show (1 : WithTop ℕ) = (1 : ENat) from rfl, ENat.toENNReal_one]
    rw [lintegral_congr_ae hae_enn, MeasureTheory.lintegral_const, measure_univ, mul_one]
  have hR_lim : Tendsto R atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ by
      dsimp [R]; simp [add_assoc]; norm_num
  have hRm : Tendsto (fun N ↦ R N / ((κ N).meanSetHittingTime {true} false).toReal)
      atTop (𝓝 0) := by simpa [hmean] using hR_lim
  have htail : ∀ N (x : Bool),
      (markovChainLaw (Measure.dirac x) (κ N)).real
        {ω | ENNReal.ofReal (R N) <
          ENat.toENNReal (Function.hittingAfter ω ({true} ∪ {false}) 0)} ≤ R N :=
    fun N x ↦ by
    have huniv : ({true} ∪ {false} : Set Bool) = univ := by ext b; cases b <;> simp
    have hempty : {ω : ℕ → Bool | ENNReal.ofReal (R N) <
        ENat.toENNReal (Function.hittingAfter ω ({true} ∪ {false}) 0)} = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω ↦ ?_
      have h0 : Function.hittingAfter ω ({true} ∪ {false} : Set Bool) 0 = 0 := by
        rw [huniv]
        exact Function.hittingAfter_univ ω 0
      rw [mem_ofPred_eq, h0, show (0 : WithTop ℕ) = (0 : ENat) from rfl,
        ENat.toENNReal_zero] at hω
      exact not_lt_zero hω
    rw [hempty, measureReal_empty]
    exact div_nonneg zero_le_one (by positivity)
  have hcut : HasHittingCutoffSeq κ (fun _ ↦ false) (fun _ ↦ {true}) := by
    rw [hasHittingCutoffSeq_def]
    refine hasAsymptoticCutoff_of_tendsto_measureReal_abs_sub_ge
      (.of_forall fun N ↦ by simp [hmean N])
      fun ε hε ↦ tendsto_const_nhds.congr' (.of_forall fun N ↦ ?_)
    have hnull : markovChainLaw (Measure.dirac false) (κ N)
        {ω | ε ≤ |(ENat.toENNReal (Function.hittingAfter ω {true} 0)).toReal /
          ((κ N).meanSetHittingTime {true} false).toReal - 1|} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_hit N] with ω hω
      simp only [hω, hmean N, show (1 : WithTop ℕ) = (1 : ENat) from rfl,
        ENat.toENNReal_one, ENNReal.toReal_one]
      have h1 : |(1 : ℝ) / 1 - 1| = 0 := by norm_num
      change ¬ (ε ≤ |(1 : ℝ) / 1 - 1|)
      rw [h1, not_le]
      exact hε
    change (0 : ℝ) = (markovChainLaw (Measure.dirac false) (κ N)).real _
    rw [Measure.real, hnull, ENNReal.toReal_zero]
  exact ⟨fun N ↦ ⟨div_pos zero_lt_one (by positivity), hmean N⟩, hR_lim, hRm, htail, hcut,
    fun hmeta ↦ not_isMetastableSeq_and_hasHittingCutoffSeq κ _ _ ⟨hmeta, hcut⟩⟩

end WitnessesAndSharpness

end ProbabilityTheory.Kernel
