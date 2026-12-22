module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic
public import Mathlib.Topology.Order.Cadlag

import TauCeti.Probability.Distributions.Rademacher.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Etemadi Maximal Inequality for Independent Partial Sums and Right-Continuous Processes

Without assuming moment bounds or tail-probability hypotheses (unlike the Ottaviani–Skorokhod
maximal inequality), partitioning the first exceedance event of independent partial sums
`∑ j ∈ Finset.range k, X j` into a second-countable Borel seminormed additive commutative group at
threshold `3 * α` yields Etemadi's factor-of-three maximal inequality in both `≥` and `>` forms,
for `ℝ≥0∞`-valued measures and `Measure.real`, under `AEMeasurable (X k) P` (`k < m`).

For a right-continuous process `X : ℝ → Ω → G` with independent increments (`HasIndepIncrements`)
vanishing almost surely at `0` and `AEMeasurable` on `[0, T]`, enumerating a dense countable subset
of `[0, T]` containing `0` and `T` and passing to finite ordered grids gives the continuous-time
Etemadi maximal inequality for `∃ t ∈ [0, T], 3 * α < ‖X t ω‖`, `3 * α ≤ ‖X t ω‖` (against a
strictly smaller threshold `r < α`), `sSup ((fun t ↦ ‖X t ω‖) '' [0, T])`, and càdlàg
specializations. Concrete Rademacher, lazy-Rademacher, dependent-spike, and càdlàg step-process
witnesses on `Measure.infinitePi (fun _ ↦ TauCeti.Probability.rademacherMeasure)` establish
non-vacuity and sharpness of the leading factor and independence hypothesis.

## Main declarations

* `ProbabilityTheory.measure_exists_le_norm_sum_ge_three_mul_le`,
  `ProbabilityTheory.measure_exists_le_norm_sum_gt_three_mul_le`,
  `ProbabilityTheory.measureReal_exists_le_norm_sum_ge_three_mul_le`,
  `ProbabilityTheory.measureReal_exists_le_norm_sum_gt_three_mul_le`: discrete Etemadi maximal
  inequalities.
* `ProbabilityTheory.measure_exists_mem_Icc_three_mul_lt_norm_le`,
  `ProbabilityTheory.measure_exists_mem_Icc_three_mul_le_norm_le_of_lt`,
  `ProbabilityTheory.measure_sSup_Icc_gt_three_mul_le`,
  `ProbabilityTheory.measureReal_exists_mem_Icc_three_mul_lt_norm_le`,
  `ProbabilityTheory.measureReal_exists_mem_Icc_three_mul_le_norm_le_of_lt`,
  `ProbabilityTheory.measureReal_sSup_Icc_gt_three_mul_le`: continuous-time Etemadi maximal
  inequalities for right-continuous processes with independent increments.
* `ProbabilityTheory.measure_exists_mem_Icc_three_mul_lt_norm_le_of_isCadlag`,
  `ProbabilityTheory.measure_sSup_Icc_gt_three_mul_le_of_isCadlag`,
  `ProbabilityTheory.measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag`: càdlàg conveniences.
* `ProbabilityTheory.exists_iid_rademacher_etemadi_and_sharpness`,
  `ProbabilityTheory.exists_nonindep_etemadi_failure`,
  `ProbabilityTheory.exists_cadlag_step_process_etemadi`: non-vacuity and sharpness witnesses.

## References

* Viktor Khamzin, Mikhail Lifshits, *Estimates of $mm$-entropy of a stable Lévy process*,
  arXiv:2605.28204 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section DiscreteEtemadi

variable {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [SeminormedAddCommGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

omit [IsProbabilityMeasure P] [SecondCountableTopology G] [BorelSpace G] in
private lemma exists_measurable_iIndepFun_ae_eq {X : ℕ → Ω → G}
    (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ k < m, AEMeasurable (X k) P) :
    ∃ Y : ℕ → Ω → G, iIndepFun Y P ∧ (∀ k, Measurable (Y k)) ∧
      ∀ᵐ ω ∂P, ∀ j < m, X j ω = Y j ω := by
  let X' (k : ℕ) : Ω → G := if hk : k < m then (hX k hk).mk (X k) else X k
  have hXX' (k : ℕ) : X k =ᵐ[P] X' k := by
    dsimp only [X']; split_ifs with hk; exacts [(hX k hk).ae_eq_mk, EventuallyEq.rfl]
  let g (k : ℕ) : G → G := if k < m then id else 0
  have hg (k : ℕ) : Measurable (g k) := by
    dsimp only [g]; split_ifs; exacts [measurable_id, measurable_const]
  let Y (k : ℕ) : Ω → G := g k ∘ X' k
  have hindY : iIndepFun Y P := (hindep.congr hXX').comp g hg
  have hYm (k : ℕ) : Measurable (Y k) := by
    dsimp only [Y, g, X']
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte, ↓reduceIte, Function.id_comp]; exact (hX k hk).measurable_mk
    · simp only [hk, ↓reduceIte]; exact measurable_const
  have hae : ∀ᵐ ω ∂P, ∀ j < m, X j ω = Y j ω := by
    rw [ae_all_iff]; intro j
    by_cases hj : j < m
    · filter_upwards [(hX j hj).ae_eq_mk] with ω hω _
      simpa only [Y, g, X', hj, ↓reduceDIte, ↓reduceIte, Function.comp_apply, id_eq] using hω
    · exact Eventually.of_forall fun _ hlt ↦ (hj hlt).elim
  exact ⟨Y, hindY, hYm, hae⟩

private lemma measure_exists_le_norm_sum_ge_three_mul_le_of_measurable {Y : ℕ → Ω → G}
    (hindep : iIndepFun Y P) (hY : ∀ k, Measurable (Y k)) {m : ℕ} (α : ℝ) :
    P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, Y j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P {ω | α ≤ ‖∑ j ∈ Finset.range k, Y j ω‖} := by
  classical
  let S (k : ℕ) (ω : Ω) : G := ∑ j ∈ Finset.range k, Y j ω
  let R (k : ℕ) (ω : Ω) : G := ∑ j ∈ Finset.Ico k m, Y j ω
  let A : Set Ω := {ω | ∃ k ≤ m, 3 * α ≤ ‖S k ω‖}
  let E (k : ℕ) : Set Ω :=
    {ω | 3 * α ≤ ‖S k ω‖} ∩ ⋂ i ∈ Finset.range k, {ω | ‖S i ω‖ < 3 * α}
  let B (k : ℕ) : Set Ω := {ω | 2 * α ≤ ‖R k ω‖}
  let C : Set Ω := {ω | α ≤ ‖S m ω‖}
  let D : Set Ω := {ω | ‖S m ω‖ < α}
  let M : ℝ≥0∞ := ⨆ k ∈ Set.Iic m, P {ω | α ≤ ‖S k ω‖}
  have hSm (k : ℕ) : Measurable (S k) := Finset.measurable_sum _ fun j _ ↦ hY j
  have hRm (k : ℕ) : Measurable (R k) := Finset.measurable_sum _ fun j _ ↦ hY j
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_le measurable_const (continuous_norm.measurable.comp (hSm k))).inter
      (Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_lt (continuous_norm.measurable.comp (hSm i)) measurable_const)
  have hBm (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_le measurable_const (continuous_norm.measurable.comp (hRm k))
  have hUnion : (⋃ k ∈ Finset.range (m + 1), E k) = A := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_ofPred_eq, E, A, mem_inter_iff]
    refine ⟨fun ⟨k, hkm, hk, _⟩ ↦ ⟨k, hkm, hk⟩, fun h ↦
      ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, mem_iInter₂.2 fun i hi ↦
        lt_of_not_ge fun hge ↦ Nat.find_min h hi ⟨hi.le.trans (Nat.find_spec h).1, hge⟩⟩⟩
  have hDisjE : PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) E := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hge : 3 * α ≤ ‖S k₁ ω‖ := h₁.1
      exact (mem_iInter₂.1 h₂.2 k₁ (Finset.mem_range.2 hlt)).not_ge hge
    · have hge : 3 * α ≤ ‖S k₂ ω‖ := h₂.1
      exact (mem_iInter₂.1 h₁.2 k₂ (Finset.mem_range.2 hgt)).not_ge hge
  have hindEB (k : ℕ) : P (E k ∩ B k) = P (E k) * P (B k) := by
    let I₁ : Set ℕ := {j | j < k}
    let I₂ : Set ℕ := {j | k ≤ j ∧ j < m}
    have hdisjI : Disjoint I₁ I₂ := Set.disjoint_left.2 fun _ hj₁ hj₂ ↦ hj₁.not_ge hj₂.1
    have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hY hdisjI
    have hS_blk (i : ℕ) (hik : i ≤ k) :
        Measurable[TauCeti.Probability.blockSigma Y I₁] (S i) :=
      Finset.measurable_sum (m := TauCeti.Probability.blockSigma Y I₁) _ fun j hj ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (S := I₁)
          ((Finset.mem_range.1 hj).trans_le hik)
    have hE_blk : MeasurableSet[TauCeti.Probability.blockSigma Y I₁] (E k) :=
      (measurableSet_le (mδ := TauCeti.Probability.blockSigma Y I₁) measurable_const
        (continuous_norm.measurable.comp (hS_blk k le_rfl))).inter
        (Finset.measurableSet_biInter (m := TauCeti.Probability.blockSigma Y I₁) _ fun i hi ↦
          measurableSet_lt (mδ := TauCeti.Probability.blockSigma Y I₁)
            (continuous_norm.measurable.comp (hS_blk i (Finset.mem_range.1 hi).le))
            measurable_const)
    have hR_blk : Measurable[TauCeti.Probability.blockSigma Y I₂] (R k) :=
      Finset.measurable_sum (m := TauCeti.Probability.blockSigma Y I₂) _ fun j hj ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (S := I₂) (Finset.mem_Ico.1 hj)
    have hB_blk : MeasurableSet[TauCeti.Probability.blockSigma Y I₂] (B k) :=
      measurableSet_le (mδ := TauCeti.Probability.blockSigma Y I₂) measurable_const
        (continuous_norm.measurable.comp hR_blk)
    exact (Indep_iff _ _ _).1 hind_block (E k) (B k) hE_blk hB_blk
  have hB_le {k : ℕ} (hk : k ≤ m) : P (B k) ≤ 2 * M := by
    have hsub : B k ⊆ C ∪ {ω | α ≤ ‖S k ω‖} := by
      intro ω hω
      have hadd : R k ω = S m ω - S k ω :=
        eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun j ↦ Y j ω) hk)
      have htri : ‖R k ω‖ ≤ ‖S m ω‖ + ‖S k ω‖ := hadd ▸ norm_sub_le (S m ω) (S k ω)
      change 2 * α ≤ ‖R k ω‖ at hω
      change α ≤ ‖S m ω‖ ∨ α ≤ ‖S k ω‖
      by_contra hnot
      rw [not_or, not_le, not_le] at hnot
      linarith
    have hCm : P C ≤ M := le_biSup (f := fun j ↦ P {ω | α ≤ ‖S j ω‖}) (le_refl m)
    have hkm : P {ω | α ≤ ‖S k ω‖} ≤ M := le_biSup (f := fun j ↦ P {ω | α ≤ ‖S j ω‖}) hk
    calc P (B k)
        ≤ P (C ∪ {ω | α ≤ ‖S k ω‖}) := measure_mono hsub
      _ ≤ P C + P {ω | α ≤ ‖S k ω‖} := measure_union_le _ _
      _ ≤ M + M := add_le_add hCm hkm
      _ = 2 * M := (two_mul M).symm
  have hAD_sub : A ∩ D ⊆ ⋃ k ∈ Finset.range (m + 1), E k ∩ B k := by
    intro ω ⟨hAω, hDω⟩
    rw [← hUnion] at hAω
    rcases mem_iUnion₂.1 hAω with ⟨k, hk_mem, hEω⟩
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    refine mem_iUnion₂.2 ⟨k, hk_mem, hEω, ?_⟩
    have hsub : S k ω = S m ω - R k ω :=
      eq_sub_of_add_eq (Finset.sum_range_add_sum_Ico (fun j ↦ Y j ω) hkm)
    have htri : ‖S k ω‖ ≤ ‖S m ω‖ + ‖R k ω‖ := hsub ▸ norm_sub_le (S m ω) (R k ω)
    have hEk : 3 * α ≤ ‖S k ω‖ := hEω.1
    have hDm : ‖S m ω‖ < α := hDω
    change 2 * α ≤ ‖R k ω‖; linarith
  have hAD_le : P (A ∩ D) ≤ 2 * M :=
    calc P (A ∩ D)
        ≤ P (⋃ k ∈ Finset.range (m + 1), E k ∩ B k) := measure_mono hAD_sub
      _ ≤ ∑ k ∈ Finset.range (m + 1), P (E k ∩ B k) := measure_biUnion_finset_le _ _
      _ = ∑ k ∈ Finset.range (m + 1), P (E k) * P (B k) :=
          Finset.sum_congr rfl fun k _ ↦ hindEB k
      _ ≤ ∑ k ∈ Finset.range (m + 1), P (E k) * (2 * M) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_; gcongr
          exact hB_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      _ = (∑ k ∈ Finset.range (m + 1), P (E k)) * (2 * M) := (Finset.sum_mul _ _ _).symm
      _ = P A * (2 * M) := by
          rw [← measure_biUnion_finset hDisjE fun k _ ↦ hEm k, hUnion]
      _ ≤ 1 * (2 * M) := by gcongr; exact prob_le_one
      _ = 2 * M := one_mul _
  have hA_split : A ⊆ C ∪ (A ∩ D) := fun ω hω ↦ by
    by_cases hC : α ≤ ‖S m ω‖
    · exact Or.inl hC
    · exact Or.inr ⟨hω, lt_of_not_ge hC⟩
  have hCm : P C ≤ M := le_biSup (f := fun j ↦ P {ω | α ≤ ‖S j ω‖}) (le_refl m)
  calc P A
      ≤ P (C ∪ (A ∩ D)) := measure_mono hA_split
    _ ≤ P C + P (A ∩ D) := measure_union_le _ _
    _ ≤ M + 2 * M := add_le_add hCm hAD_le
    _ = 1 * M + 2 * M := by rw [one_mul]
    _ = (1 + 2) * M := (add_mul 1 2 M).symm
    _ = 3 * M := by norm_num

private lemma measure_exists_le_norm_sum_gt_three_mul_le_of_measurable {Y : ℕ → Ω → G}
    (hindep : iIndepFun Y P) (hY : ∀ k, Measurable (Y k)) {m : ℕ} (α : ℝ) :
    P {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, Y j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P {ω | α < ‖∑ j ∈ Finset.range k, Y j ω‖} := by
  classical
  let S (k : ℕ) (ω : Ω) : G := ∑ j ∈ Finset.range k, Y j ω
  let R (k : ℕ) (ω : Ω) : G := ∑ j ∈ Finset.Ico k m, Y j ω
  let A : Set Ω := {ω | ∃ k ≤ m, 3 * α < ‖S k ω‖}
  let E (k : ℕ) : Set Ω :=
    {ω | 3 * α < ‖S k ω‖} ∩ ⋂ i ∈ Finset.range k, {ω | ‖S i ω‖ ≤ 3 * α}
  let B (k : ℕ) : Set Ω := {ω | 2 * α < ‖R k ω‖}
  let C : Set Ω := {ω | α < ‖S m ω‖}
  let D : Set Ω := {ω | ‖S m ω‖ ≤ α}
  let M : ℝ≥0∞ := ⨆ k ∈ Set.Iic m, P {ω | α < ‖S k ω‖}
  have hSm (k : ℕ) : Measurable (S k) := Finset.measurable_sum _ fun j _ ↦ hY j
  have hRm (k : ℕ) : Measurable (R k) := Finset.measurable_sum _ fun j _ ↦ hY j
  have hEm (k : ℕ) : MeasurableSet (E k) :=
    (measurableSet_lt measurable_const (continuous_norm.measurable.comp (hSm k))).inter
      (Finset.measurableSet_biInter _ fun i _ ↦
        measurableSet_le (continuous_norm.measurable.comp (hSm i)) measurable_const)
  have hBm (k : ℕ) : MeasurableSet (B k) :=
    measurableSet_lt measurable_const (continuous_norm.measurable.comp (hRm k))
  have hUnion : (⋃ k ∈ Finset.range (m + 1), E k) = A := by
    ext ω
    simp only [mem_iUnion, Finset.mem_range, Nat.lt_succ_iff, mem_ofPred_eq, E, A, mem_inter_iff]
    refine ⟨fun ⟨k, hkm, hk, _⟩ ↦ ⟨k, hkm, hk⟩, fun h ↦
      ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, mem_iInter₂.2 fun i hi ↦
        le_of_not_gt fun hgt ↦ Nat.find_min h hi ⟨hi.le.trans (Nat.find_spec h).1, hgt⟩⟩⟩
  have hDisjE : PairwiseDisjoint (↑(Finset.range (m + 1)) : Set ℕ) E := by
    intro k₁ _ k₂ _ hne; rw [Function.onFun, Set.disjoint_left]; intro ω h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgt1 : 3 * α < ‖S k₁ ω‖ := h₁.1
      exact (mem_iInter₂.1 h₂.2 k₁ (Finset.mem_range.2 hlt)).not_gt hgt1
    · have hgt2 : 3 * α < ‖S k₂ ω‖ := h₂.1
      exact (mem_iInter₂.1 h₁.2 k₂ (Finset.mem_range.2 hgt)).not_gt hgt2
  have hindEB (k : ℕ) : P (E k ∩ B k) = P (E k) * P (B k) := by
    let I₁ : Set ℕ := {j | j < k}
    let I₂ : Set ℕ := {j | k ≤ j ∧ j < m}
    have hdisjI : Disjoint I₁ I₂ := Set.disjoint_left.2 fun _ hj₁ hj₂ ↦ hj₁.not_ge hj₂.1
    have hind_block := TauCeti.Probability.indep_blockSigma_of_disjoint hindep hY hdisjI
    have hS_blk (i : ℕ) (hik : i ≤ k) :
        Measurable[TauCeti.Probability.blockSigma Y I₁] (S i) :=
      Finset.measurable_sum (m := TauCeti.Probability.blockSigma Y I₁) _ fun j hj ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (S := I₁)
          ((Finset.mem_range.1 hj).trans_le hik)
    have hE_blk : MeasurableSet[TauCeti.Probability.blockSigma Y I₁] (E k) :=
      (measurableSet_lt (mδ := TauCeti.Probability.blockSigma Y I₁) measurable_const
        (continuous_norm.measurable.comp (hS_blk k le_rfl))).inter
        (Finset.measurableSet_biInter (m := TauCeti.Probability.blockSigma Y I₁) _ fun i hi ↦
          measurableSet_le (mδ := TauCeti.Probability.blockSigma Y I₁)
            (continuous_norm.measurable.comp (hS_blk i (Finset.mem_range.1 hi).le))
            measurable_const)
    have hR_blk : Measurable[TauCeti.Probability.blockSigma Y I₂] (R k) :=
      Finset.measurable_sum (m := TauCeti.Probability.blockSigma Y I₂) _ fun j hj ↦
        TauCeti.Probability.measurable_blockSigma_of_mem (S := I₂) (Finset.mem_Ico.1 hj)
    have hB_blk : MeasurableSet[TauCeti.Probability.blockSigma Y I₂] (B k) :=
      measurableSet_lt (mδ := TauCeti.Probability.blockSigma Y I₂) measurable_const
        (continuous_norm.measurable.comp hR_blk)
    exact (Indep_iff _ _ _).1 hind_block (E k) (B k) hE_blk hB_blk
  have hB_le {k : ℕ} (hk : k ≤ m) : P (B k) ≤ 2 * M := by
    have hsub : B k ⊆ C ∪ {ω | α < ‖S k ω‖} := by
      intro ω hω
      have hadd : R k ω = S m ω - S k ω :=
        eq_sub_of_add_eq' (Finset.sum_range_add_sum_Ico (fun j ↦ Y j ω) hk)
      have htri : ‖R k ω‖ ≤ ‖S m ω‖ + ‖S k ω‖ := hadd ▸ norm_sub_le (S m ω) (S k ω)
      change 2 * α < ‖R k ω‖ at hω
      change α < ‖S m ω‖ ∨ α < ‖S k ω‖
      by_contra hnot
      rw [not_or, not_lt, not_lt] at hnot
      linarith
    have hCm : P C ≤ M := le_biSup (f := fun j ↦ P {ω | α < ‖S j ω‖}) (le_refl m)
    have hkm : P {ω | α < ‖S k ω‖} ≤ M := le_biSup (f := fun j ↦ P {ω | α < ‖S j ω‖}) hk
    calc P (B k)
        ≤ P (C ∪ {ω | α < ‖S k ω‖}) := measure_mono hsub
      _ ≤ P C + P {ω | α < ‖S k ω‖} := measure_union_le _ _
      _ ≤ M + M := add_le_add hCm hkm
      _ = 2 * M := (two_mul M).symm
  have hAD_sub : A ∩ D ⊆ ⋃ k ∈ Finset.range (m + 1), E k ∩ B k := by
    intro ω ⟨hAω, hDω⟩
    rw [← hUnion] at hAω
    rcases mem_iUnion₂.1 hAω with ⟨k, hk_mem, hEω⟩
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk_mem)
    refine mem_iUnion₂.2 ⟨k, hk_mem, hEω, ?_⟩
    have hsub : S k ω = S m ω - R k ω :=
      eq_sub_of_add_eq (Finset.sum_range_add_sum_Ico (fun j ↦ Y j ω) hkm)
    have htri : ‖S k ω‖ ≤ ‖S m ω‖ + ‖R k ω‖ := hsub ▸ norm_sub_le (S m ω) (R k ω)
    have hEk : 3 * α < ‖S k ω‖ := hEω.1
    have hDm : ‖S m ω‖ ≤ α := hDω
    change 2 * α < ‖R k ω‖; linarith
  have hAD_le : P (A ∩ D) ≤ 2 * M :=
    calc P (A ∩ D)
        ≤ P (⋃ k ∈ Finset.range (m + 1), E k ∩ B k) := measure_mono hAD_sub
      _ ≤ ∑ k ∈ Finset.range (m + 1), P (E k ∩ B k) := measure_biUnion_finset_le _ _
      _ = ∑ k ∈ Finset.range (m + 1), P (E k) * P (B k) :=
          Finset.sum_congr rfl fun k _ ↦ hindEB k
      _ ≤ ∑ k ∈ Finset.range (m + 1), P (E k) * (2 * M) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_; gcongr
          exact hB_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
      _ = (∑ k ∈ Finset.range (m + 1), P (E k)) * (2 * M) := (Finset.sum_mul _ _ _).symm
      _ = P A * (2 * M) := by
          rw [← measure_biUnion_finset hDisjE fun k _ ↦ hEm k, hUnion]
      _ ≤ 1 * (2 * M) := by gcongr; exact prob_le_one
      _ = 2 * M := one_mul _
  have hA_split : A ⊆ C ∪ (A ∩ D) := fun ω hω ↦ by
    by_cases hC : α < ‖S m ω‖
    · exact Or.inl hC
    · exact Or.inr ⟨hω, le_of_not_gt hC⟩
  have hCm : P C ≤ M := le_biSup (f := fun j ↦ P {ω | α < ‖S j ω‖}) (le_refl m)
  calc P A
      ≤ P (C ∪ (A ∩ D)) := measure_mono hA_split
    _ ≤ P C + P (A ∩ D) := measure_union_le _ _
    _ ≤ M + 2 * M := add_le_add hCm hAD_le
    _ = 1 * M + 2 * M := by rw [one_mul]
    _ = (1 + 2) * M := (add_mul 1 2 M).symm
    _ = 3 * M := by norm_num

/-- **Discrete Etemadi maximal inequality (`≤`, `ℝ≥0∞` form).**
For mutually independent `X : ℕ → Ω → G` into a second-countable Borel seminormed additive
commutative group with `AEMeasurable (X k) P` (`k < m`),
`P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖}` is at most three times the supremum over
`k ≤ m` of `P {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖}`. -/
theorem measure_exists_le_norm_sum_ge_three_mul_le {X : ℕ → Ω → G}
    (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ k < m, AEMeasurable (X k) P) (α : ℝ) :
    P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} := by
  obtain ⟨Y, hindY, hYm, hae⟩ := exists_measurable_iIndepFun_ae_eq hindep hX
  have hLHS :
      P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} =
        P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, Y j ω‖} :=
    measure_congr (hae.mono fun ω hω ↦
      exists_congr fun k ↦ and_congr_right fun hk ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ hω j ((Finset.mem_range.1 hj).trans_le hk)])
  have hRHS (k : ℕ) (hk : k ∈ Set.Iic m) :
      P {ω | α ≤ ‖∑ j ∈ Finset.range k, Y j ω‖} =
        P {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} :=
    measure_congr (hae.mono fun ω hω ↦ by
      change (α ≤ ‖∑ j ∈ Finset.range k, Y j ω‖) ↔ α ≤ ‖∑ j ∈ Finset.range k, X j ω‖
      rw [Finset.sum_congr rfl fun j hj ↦ hω j ((Finset.mem_range.1 hj).trans_le hk)])
  rw [hLHS]
  refine (measure_exists_le_norm_sum_ge_three_mul_le_of_measurable hindY hYm α).trans_eq ?_
  congr 1
  exact iSup_congr fun k ↦ iSup_congr fun hk ↦ hRHS k hk

/-- **Discrete Etemadi maximal inequality (`<`, `ℝ≥0∞` form).**
For mutually independent `X : ℕ → Ω → G` into a second-countable Borel seminormed additive
commutative group with `AEMeasurable (X k) P` (`k < m`),
`P {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, X j ω‖}` is at most three times the supremum over
`k ≤ m` of `P {ω | α < ‖∑ j ∈ Finset.range k, X j ω‖}`. -/
theorem measure_exists_le_norm_sum_gt_three_mul_le {X : ℕ → Ω → G}
    (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ k < m, AEMeasurable (X k) P) (α : ℝ) :
    P {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, X j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P {ω | α < ‖∑ j ∈ Finset.range k, X j ω‖} := by
  obtain ⟨Y, hindY, hYm, hae⟩ := exists_measurable_iIndepFun_ae_eq hindep hX
  have hLHS :
      P {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, X j ω‖} =
        P {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, Y j ω‖} :=
    measure_congr (hae.mono fun ω hω ↦
      exists_congr fun k ↦ and_congr_right fun hk ↦ by
        rw [Finset.sum_congr rfl fun j hj ↦ hω j ((Finset.mem_range.1 hj).trans_le hk)])
  have hRHS (k : ℕ) (hk : k ∈ Set.Iic m) :
      P {ω | α < ‖∑ j ∈ Finset.range k, Y j ω‖} =
        P {ω | α < ‖∑ j ∈ Finset.range k, X j ω‖} :=
    measure_congr (hae.mono fun ω hω ↦ by
      change (α < ‖∑ j ∈ Finset.range k, Y j ω‖) ↔ α < ‖∑ j ∈ Finset.range k, X j ω‖
      rw [Finset.sum_congr rfl fun j hj ↦ hω j ((Finset.mem_range.1 hj).trans_le hk)])
  rw [hLHS]
  refine (measure_exists_le_norm_sum_gt_three_mul_le_of_measurable hindY hYm α).trans_eq ?_
  congr 1
  exact iSup_congr fun k ↦ iSup_congr fun hk ↦ hRHS k hk

private lemma measureReal_le_three_mul_biSup_of_measure_le {ι : Type*} {s : Set ι}
    {L : Set Ω} {R : ι → Set Ω}
    (h : P L ≤ 3 * ⨆ i ∈ s, P (R i)) :
    P.real L ≤ 3 * ⨆ i ∈ s, P.real (R i) := by
  have hsup_top : (⨆ i ∈ s, P (R i)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top P Set.univ)
      (iSup₂_le fun _ _ ↦ measure_mono (subset_univ _))
  have hfin : 3 * ⨆ i ∈ s, P (R i) ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hsup_top
  have hreal := ENNReal.toReal_mono hfin h
  have hi_top (i : ι) : (⨆ (_ : i ∈ s), P (R i)) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top P (R i)) (iSup_le fun _ ↦ le_rfl)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_iSup hi_top, ← measureReal_def]
    at hreal
  simpa only [ENNReal.toReal_iSup (fun _ ↦ measure_ne_top P _), ← measureReal_def] using hreal

/-- **Discrete Etemadi maximal inequality (`≤`, `Measure.real` form).**
For mutually independent `X : ℕ → Ω → G` with `AEMeasurable (X k) P` (`k < m`),
`P.real {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖}` is at most
`3 * ⨆ k ∈ Set.Iic m, P.real {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖}`. -/
theorem measureReal_exists_le_norm_sum_ge_three_mul_le {X : ℕ → Ω → G}
    (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ k < m, AEMeasurable (X k) P) (α : ℝ) :
    P.real {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P.real {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} :=
  measureReal_le_three_mul_biSup_of_measure_le
    (measure_exists_le_norm_sum_ge_three_mul_le hindep hX α)

/-- **Discrete Etemadi maximal inequality (`<`, `Measure.real` form).**
For mutually independent `X : ℕ → Ω → G` with `AEMeasurable (X k) P` (`k < m`),
`P.real {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, X j ω‖}` is at most
`3 * ⨆ k ∈ Set.Iic m, P.real {ω | α < ‖∑ j ∈ Finset.range k, X j ω‖}`. -/
theorem measureReal_exists_le_norm_sum_gt_three_mul_le {X : ℕ → Ω → G}
    (hindep : iIndepFun X P) {m : ℕ} (hX : ∀ k < m, AEMeasurable (X k) P) (α : ℝ) :
    P.real {ω | ∃ k ≤ m, 3 * α < ‖∑ j ∈ Finset.range k, X j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic m, P.real {ω | α < ‖∑ j ∈ Finset.range k, X j ω‖} :=
  measureReal_le_three_mul_biSup_of_measure_le
    (measure_exists_le_norm_sum_gt_three_mul_le hindep hX α)

end DiscreteEtemadi

section CadlagHelper

private lemma continuousWithinAt_Ici_of_isCadlag {G : Type*} [TopologicalSpace G] {y : ℝ → G}
    (hy : IsCadlag (fun t : ℝ≥0 ↦ y t)) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousWithinAt y (Set.Ici t) t := by
  let t₀ : ℝ≥0 := Real.toNNReal t
  have hrc : ContinuousWithinAt (fun s : ℝ≥0 ↦ y s) (Set.Ici t₀) t₀ := by
    rw [← Ioi_union_left, continuousWithinAt_union]
    exact ⟨hy.isRightContinuous t₀, continuousWithinAt_singleton⟩
  simpa [ContinuousWithinAt, t₀, Real.coe_toNNReal t ht] using (hrc.tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(continuous_real_toNNReal.tendsto t).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hs : t ≤ _) ↦ Real.toNNReal_le_toNNReal hs⟩)).congr'
    (eventually_nhdsWithin_of_forall fun s (hs : t ≤ s) ↦ by
      simp [Real.coe_toNNReal s (ht.trans hs)])

end CadlagHelper

section ContinuousEtemadi

variable {Ω G : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [SeminormedAddCommGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- **Continuous-time Etemadi maximal inequality (`<`, `ℝ≥0∞` form).**
Let `X : ℝ → Ω → G` have independent increments on `ℝ≥0`, `AEMeasurable (X t) P` for
`t ∈ [0, T]`, `X 0 = 0` a.s., and right-continuous paths on `[0, T)` a.s. Then
`P {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} ≤ 3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖X t ω‖}`. -/
theorem measure_exists_mem_Icc_three_mul_lt_norm_le {X : ℝ → Ω → G} {T : ℝ} (hT : 0 ≤ T)
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    (α : ℝ) :
    P {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖X t ω‖} := by
  let D : Set ℝ := (Set.Icc 0 T ∩ Set.range ((↑) : ℚ → ℝ)) ∪ {T}
  have hD_sub : D ⊆ Set.Icc 0 T :=
    union_subset inter_subset_left (singleton_subset_iff.mpr ⟨hT, le_rfl⟩)
  have hD_zero : (0 : ℝ) ∈ D := Or.inl ⟨⟨le_rfl, hT⟩, 0, Rat.cast_zero⟩
  have hD_count : D.Countable :=
    ((Set.countable_range _).mono inter_subset_right).union (Set.countable_singleton T)
  obtain ⟨d, hd⟩ := hD_count.exists_eq_range ⟨0, hD_zero⟩
  let tSeq (i : ℕ) : ℝ≥0 := ⟨d i, (hD_sub (hd ▸ Set.mem_range_self i)).1⟩
  let F (n : ℕ) : Finset ℝ≥0 := insert 0 ((Finset.range n).image tSeq)
  have hF_mono : Monotone F := fun m n hmn s hs ↦ by
    rcases Finset.mem_insert.1 hs with rfl | hs_img
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.1 hs_img with ⟨i, hi, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem tSeq (Finset.range_mono hmn hi))
  have hF_zero (n : ℕ) : (0 : ℝ≥0) ∈ F n := Finset.mem_insert_self _ _
  have hF_sub (n : ℕ) {s : ℝ≥0} (hs : s ∈ F n) : (s : ℝ) ∈ Set.Icc 0 T := by
    rcases Finset.mem_insert.1 hs with rfl | hs_img
    · exact ⟨le_rfl, hT⟩
    · rcases Finset.mem_image.1 hs_img with ⟨i, _, rfl⟩
      exact hD_sub (hd ▸ Set.mem_range_self i)
  have hD_iff (ω : Ω) :
      (∃ s ∈ D, 3 * α < ‖X s ω‖) ↔ ∃ n : ℕ, ∃ s ∈ F n, 3 * α < ‖X (s : ℝ) ω‖ := by
    constructor
    · rintro ⟨s, hsD, hlt⟩
      have hsr : s ∈ Set.range d := hd ▸ hsD
      rcases hsr with ⟨i, rfl⟩
      exact ⟨i + 1, tSeq i, Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem tSeq (Finset.mem_range.2 (Nat.lt_succ_self i))), hlt⟩
    · rintro ⟨n, s, hsFn, hlt⟩
      rcases Finset.mem_insert.1 hsFn with rfl | hs_img
      · exact ⟨0, hD_zero, hlt⟩
      · rcases Finset.mem_image.1 hs_img with ⟨i, _, rfl⟩
        exact ⟨d i, hd ▸ Set.mem_range_self i, hlt⟩
  have hae_ev :
      {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} =ᵐ[P]
        ⋃ n : ℕ, {ω | ∃ s ∈ F n, 3 * α < ‖X (s : ℝ) ω‖} := by
    filter_upwards [hrc] with ω hω
    simp only [mem_ofPred_eq, mem_iUnion, ← hD_iff ω]
    constructor
    · rintro ⟨t, ht, hlt⟩
      rcases eq_or_lt_of_le ht.2 with rfl | htT
      · exact ⟨t, Or.inr rfl, hlt⟩
      · have hrc_t : ContinuousWithinAt (fun s ↦ ‖X s ω‖) (Set.Ici t) t :=
          continuous_norm.continuousAt.comp_continuousWithinAt (hω t ⟨ht.1, htT⟩)
        have hε : 0 < ‖X t ω‖ - 3 * α := sub_pos.mpr hlt
        obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.1 hrc_t (‖X t ω‖ - 3 * α) hε
        obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn (lt_min htT (lt_add_of_pos_right t hδ))
        have hqIcc : (q : ℝ) ∈ Set.Icc 0 T :=
          ⟨ht.1.trans hqt.le, hq_lt.le.trans (min_le_left _ _)⟩
        have hqD : (q : ℝ) ∈ D := Or.inl ⟨hqIcc, q, rfl⟩
        have hq_dist : dist (q : ℝ) t < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqt)]
          linarith [hq_lt.trans_le (min_le_right _ _)]
        have hnorm_dist : dist ‖X (q : ℝ) ω‖ ‖X t ω‖ < ‖X t ω‖ - 3 * α :=
          hdist hqt.le hq_dist
        rw [Real.dist_eq, abs_sub_lt_iff] at hnorm_dist
        exact ⟨q, hqD, by linarith⟩
    · rintro ⟨s, hsD, hlt⟩
      exact ⟨s, hD_sub hsD, hlt⟩
  let E (n : ℕ) : Set Ω := {ω | ∃ s ∈ F n, 3 * α < ‖X (s : ℝ) ω‖}
  have hE_mono : Monotone E := fun m n hmn ω ⟨s, hs, hlt⟩ ↦ ⟨s, hF_mono hmn hs, hlt⟩
  rw [measure_congr hae_ev, hE_mono.measure_iUnion]
  refine iSup_le fun n ↦ ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨0, hF_zero n⟩).ne'
  let g : Fin (k + 1) ↪o ℝ≥0 := (F n).orderEmbOfFin hk
  have hg0 : g 0 = 0 := by
    have h0_mem : (0 : ℝ≥0) ∈ Set.range g := by
      dsimp only [g]
      rw [(F n).range_orderEmbOfFin hk]
      exact hF_zero n
    obtain ⟨j, hj⟩ := h0_mem
    exact le_antisymm ((g.monotone (Fin.zero_le j)).trans_eq hj) bot_le
  let u (j : ℕ) : ℝ≥0 := g ⟨min j k, Nat.lt_succ_of_le (min_le_right j k)⟩
  have hu_mono : Monotone u := fun a b hab ↦
    g.monotone (Fin.mk_le_mk.mpr (min_le_min_right k hab))
  have hu_mem (j : ℕ) : (u j : ℝ) ∈ Set.Icc 0 T :=
    hF_sub n ((F n).orderEmbOfFin_mem hk _)
  have hu_zero : (u 0 : ℝ) = 0 := by
    simp only [u, Nat.zero_min, Fin.zero_eta, hg0, NNReal.coe_zero]
  let Y (j : ℕ) (ω : Ω) : G := X (u (j + 1) : ℝ) ω - X (u j : ℝ) ω
  have hindY : iIndepFun Y P := hind.nat hu_mono
  have hYm (j : ℕ) (_ : j < k) : AEMeasurable (Y j) P :=
    (hX _ (hu_mem (j + 1))).sub (hX _ (hu_mem j))
  have hdisc := measure_exists_le_norm_sum_gt_three_mul_le hindY hYm α
  have hsum_ae : ∀ᵐ ω ∂P, ∀ r ≤ k, ∑ j ∈ Finset.range r, Y j ω = X (u r : ℝ) ω := by
    filter_upwards [h0] with ω hω r _
    change ∑ j ∈ Finset.range r, (X (u (j + 1) : ℝ) ω - X (u j : ℝ) ω) = X (u r : ℝ) ω
    rw [Finset.sum_range_sub (fun j ↦ X (u j : ℝ) ω) r, hu_zero, hω, sub_zero]
  have hEn_eq :
      P (E n) = P {ω | ∃ r ≤ k, 3 * α < ‖∑ j ∈ Finset.range r, Y j ω‖} := by
    refine measure_congr (hsum_ae.mono fun ω hω ↦ ?_)
    simp only [E, mem_ofPred_eq]
    constructor
    · rintro ⟨s, hsFn, hlt⟩
      have hsr : s ∈ Set.range g := by
        dsimp only [g]
        rwa [(F n).range_orderEmbOfFin hk]
      rcases hsr with ⟨⟨r, hr⟩, rfl⟩
      have hrk : r ≤ k := Nat.lt_succ_iff.1 hr
      have hur : u r = g ⟨r, hr⟩ := by simp [u, min_eq_left hrk]
      exact ⟨r, hrk, by rwa [hω r hrk, hur]⟩
    · rintro ⟨r, hrk, hlt⟩
      refine ⟨u r, (F n).orderEmbOfFin_mem hk _, ?_⟩
      rwa [← hω r hrk]
  rw [hEn_eq]
  refine hdisc.trans ?_
  gcongr
  refine iSup₂_le fun r hrk ↦ ?_
  have hterm :
      P {ω | α < ‖∑ j ∈ Finset.range r, Y j ω‖} = P {ω | α < ‖X (u r : ℝ) ω‖} :=
    measure_congr (hsum_ae.mono fun ω hω ↦ by
      change (α < ‖∑ j ∈ Finset.range r, Y j ω‖) ↔ α < ‖X (u r : ℝ) ω‖
      rw [hω r hrk])
  rw [hterm]
  exact le_biSup (f := fun t ↦ P {ω | α < ‖X t ω‖}) (hu_mem r)

/-- **Continuous-time Etemadi maximal inequality (`≤` via strict `r < α`, `ℝ≥0∞` form).**
For `r < α`, `P {ω | ∃ t ∈ Set.Icc 0 T, 3 * α ≤ ‖X t ω‖}` is at most
`3 * ⨆ t ∈ Set.Icc 0 T, P {ω | r < ‖X t ω‖}`. -/
theorem measure_exists_mem_Icc_three_mul_le_norm_le_of_lt {X : ℝ → Ω → G} {T : ℝ}
    (hT : 0 ≤ T) (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    {r α : ℝ} (hr : r < α) :
    P {ω | ∃ t ∈ Set.Icc 0 T, 3 * α ≤ ‖X t ω‖} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P {ω | r < ‖X t ω‖} := by
  have hsub : {ω | ∃ t ∈ Set.Icc 0 T, 3 * α ≤ ‖X t ω‖} ⊆
      {ω | ∃ t ∈ Set.Icc 0 T, 3 * r < ‖X t ω‖} :=
    fun _ ⟨t, ht, hle⟩ ↦ ⟨t, ht, (mul_lt_mul_of_pos_left hr (by norm_num)).trans_le hle⟩
  exact (measure_mono hsub).trans
    (measure_exists_mem_Icc_three_mul_lt_norm_le hT hind hX h0 hrc r)

/-- **Continuous-time Etemadi maximal inequality for `sSup` (`ℝ≥0∞` form, `0 ≤ α`).**
Since `Real.sSup` defaults to `0` on sets not bounded above, `0 ≤ α` and `3 * α < sSup S` force
`0 < sSup S` and hence `BddAbove S`, yielding `∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖` without any
extra `BddAbove` hypothesis. -/
theorem measure_sSup_Icc_gt_three_mul_le {X : ℝ → Ω → G} {T : ℝ} (hT : 0 ≤ T)
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    {α : ℝ} (hα : 0 ≤ α) :
    P {ω | 3 * α < sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖X t ω‖} := by
  have hsub : {ω | 3 * α < sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)} ⊆
      {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} := by
    intro ω hω
    let S : Set ℝ := (fun t ↦ ‖X t ω‖) '' Set.Icc 0 T
    have hpos : 0 < sSup S := lt_of_le_of_lt (mul_nonneg (by norm_num) hα) hω
    have hbdd : BddAbove S := by
      by_contra hnot
      rw [Real.sSup_of_not_bddAbove hnot] at hpos
      exact lt_irrefl 0 hpos
    have hne : S.Nonempty := ⟨‖X 0 ω‖, 0, ⟨le_rfl, hT⟩, rfl⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hlt⟩ := (lt_csSup_iff hbdd hne).1 hω
    exact ⟨t, ht, hlt⟩
  exact (measure_mono hsub).trans
    (measure_exists_mem_Icc_three_mul_lt_norm_le hT hind hX h0 hrc α)

/-- **Continuous-time Etemadi maximal inequality (`<`, `Measure.real` form).** -/
theorem measureReal_exists_mem_Icc_three_mul_lt_norm_le {X : ℝ → Ω → G} {T : ℝ} (hT : 0 ≤ T)
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    (α : ℝ) :
    P.real {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P.real {ω | α < ‖X t ω‖} :=
  measureReal_le_three_mul_biSup_of_measure_le
    (measure_exists_mem_Icc_three_mul_lt_norm_le hT hind hX h0 hrc α)

/-- **Continuous-time Etemadi maximal inequality (`≤` via strict `r < α`, `Measure.real`).** -/
theorem measureReal_exists_mem_Icc_three_mul_le_norm_le_of_lt {X : ℝ → Ω → G} {T : ℝ}
    (hT : 0 ≤ T) (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    {r α : ℝ} (hr : r < α) :
    P.real {ω | ∃ t ∈ Set.Icc 0 T, 3 * α ≤ ‖X t ω‖} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P.real {ω | r < ‖X t ω‖} :=
  measureReal_le_three_mul_biSup_of_measure_le
    (measure_exists_mem_Icc_three_mul_le_norm_le_of_lt hT hind hX h0 hrc hr)

/-- **Continuous-time Etemadi maximal inequality for `sSup` (`Measure.real`, `0 ≤ α`).** -/
theorem measureReal_sSup_Icc_gt_three_mul_le {X : ℝ → Ω → G} {T : ℝ} (hT : 0 ≤ T)
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ᵐ ω ∂P, X 0 ω = 0)
    (hrc : ∀ᵐ ω ∂P, ∀ t ∈ Set.Ico 0 T, ContinuousWithinAt (fun s ↦ X s ω) (Set.Ici t) t)
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | 3 * α < sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P.real {ω | α < ‖X t ω‖} :=
  measureReal_le_three_mul_biSup_of_measure_le
    (measure_sSup_Icc_gt_three_mul_le hT hind hX h0 hrc hα)

/-- **Càdlàg Etemadi maximal inequality (`<`, `ℝ≥0∞` form).** -/
theorem measure_exists_mem_Icc_three_mul_lt_norm_le_of_isCadlag {X : ℝ → Ω → G} {T : ℝ}
    (hT : 0 ≤ T) (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ ω, X 0 ω = 0)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) (α : ℝ) :
    P {ω | ∃ t ∈ Set.Icc 0 T, 3 * α < ‖X t ω‖} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖X t ω‖} :=
  measure_exists_mem_Icc_three_mul_lt_norm_le hT hind hX (Eventually.of_forall h0)
    (Eventually.of_forall fun ω _ ht ↦ continuousWithinAt_Ici_of_isCadlag (hcad ω) ht.1) α

/-- **Càdlàg Etemadi maximal inequality for `sSup` (`ℝ≥0∞` form, `0 ≤ α`).** -/
theorem measure_sSup_Icc_gt_three_mul_le_of_isCadlag {X : ℝ → Ω → G} {T : ℝ}
    (hT : 0 ≤ T) (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ ω, X 0 ω = 0)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) {α : ℝ} (hα : 0 ≤ α) :
    P {ω | 3 * α < sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖X t ω‖} :=
  measure_sSup_Icc_gt_three_mul_le hT hind hX (Eventually.of_forall h0)
    (Eventually.of_forall fun ω _ ht ↦ continuousWithinAt_Ici_of_isCadlag (hcad ω) ht.1) hα

/-- **Càdlàg Etemadi maximal inequality for `sSup` (`Measure.real` form, `0 ≤ α`).** -/
theorem measureReal_sSup_Icc_gt_three_mul_le_of_isCadlag {X : ℝ → Ω → G} {T : ℝ}
    (hT : 0 ≤ T) (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hX : ∀ t ∈ Set.Icc 0 T, AEMeasurable (X t) P)
    (h0 : ∀ ω, X 0 ω = 0)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω | 3 * α < sSup ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T)} ≤
      3 * ⨆ t ∈ Set.Icc 0 T, P.real {ω | α < ‖X t ω‖} :=
  measureReal_sSup_Icc_gt_three_mul_le hT hind hX (Eventually.of_forall h0)
    (Eventually.of_forall fun ω _ ht ↦ continuousWithinAt_Ici_of_isCadlag (hcad ω) ht.1) hα

end ContinuousEtemadi

section Witnesses

private noncomputable def radProb : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

private def radSign (b : Bool) : ℤ := if b then 1 else -1

private def radCyl {m : ℕ} (c : Fin m → Bool) : Set (ℕ → ℝ) :=
  {ω | ∀ j : Fin m, ω j.val = (radSign (c j) : ℝ)}

private lemma radCyl_measurable {m : ℕ} (c : Fin m → Bool) : MeasurableSet (radCyl c) := by
  have heq : radCyl c =
      ⋂ j : Fin m, (fun ω : ℕ → ℝ ↦ ω j.val) ⁻¹' {(radSign (c j) : ℝ)} := by
    ext ω; simp [radCyl]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j.val) (MeasurableSet.singleton _)

private lemma radCyl_disjoint {m : ℕ} :
    PairwiseDisjoint (Set.univ : Set (Fin m → Bool)) radCyl := by
  intro c₁ _ c₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  have hj : ∃ j : Fin m, c₁ j ≠ c₂ j := by
    by_contra hall
    exact hne (funext fun j ↦ not_ne_iff.mp fun hnj ↦ hall ⟨j, hnj⟩)
  rcases hj with ⟨j, hnj⟩
  have hEq : (radSign (c₁ j) : ℝ) = (radSign (c₂ j) : ℝ) := (h₁ j).symm.trans (h₂ j)
  cases hc₁ : c₁ j <;> cases hc₂ : c₂ j <;> simp [hc₁, hc₂, radSign] at hnj hEq <;> norm_num at hEq

private lemma measure_radCyl {m : ℕ} (c : Fin m → Bool) :
    radProb (radCyl c) = (1 / 2 : ℝ≥0∞) ^ m := by
  have hind : iIndepFun (fun (j : Fin m) (ω : ℕ → ℝ) ↦ ω j.val) radProb :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)).precomp Fin.val_injective
  have heq : radCyl c =
      ⋂ j : Fin m, (fun ω : ℕ → ℝ ↦ ω j.val) ⁻¹' {(radSign (c j) : ℝ)} := by
    ext ω; simp [radCyl]
  rw [heq, hind.meas_iInter]
  · calc
      ∏ j : Fin m, radProb ((fun ω : ℕ → ℝ ↦ ω j.val) ⁻¹' {(radSign (c j) : ℝ)})
          = ∏ _ : Fin m, (1 / 2 : ℝ≥0∞) := by
              refine Finset.prod_congr rfl fun j _ ↦ ?_
              rw [← Measure.map_apply (measurable_pi_apply j.val) (MeasurableSet.singleton _),
                radProb, (measurePreserving_eval_infinitePi
                  (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j.val).map_eq]
              cases c j <;> simp [radSign]
      _ = (1 / 2 : ℝ≥0∞) ^ m := by simp
  · intro j
    exact ⟨{(radSign (c j) : ℝ)}, MeasurableSet.singleton _, rfl⟩

private lemma ae_mem_radCyl (m : ℕ) :
    ∀ᵐ ω ∂radProb, ∃ c : Fin m → Bool, ω ∈ radCyl c := by
  have hae (j : Fin m) :
      ∀ᵐ ω ∂radProb, ω j.val = 1 ∨ ω j.val = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (measurePreserving_eval_infinitePi
        (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) j.val).map_eq
  rw [← ae_all_iff] at hae
  filter_upwards [hae] with ω hω
  classical
  let c (j : Fin m) : Bool := decide (ω j.val = 1)
  refine ⟨c, fun j ↦ ?_⟩
  rcases hω j with h1 | hm1
  · simp [c, h1, radSign]
  · have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
    simp [c, hm1, hne1, radSign]

private lemma measure_eq_card_radCyl {m : ℕ} {A : Set (ℕ → ℝ)} (P : (Fin m → Bool) → Prop)
    [DecidablePred P]
    (hAE : ∀ c : Fin m → Bool, ∀ ω ∈ radCyl c, (ω ∈ A ↔ P c)) :
    radProb A = ((Finset.univ.filter P).card : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ m := by
  have hcongr : A =ᵐ[radProb] ⋃ c ∈ Finset.univ.filter P, radCyl c := by
    filter_upwards [ae_mem_radCyl m] with ω ⟨c, hc⟩
    rw [mem_iUnion₂]
    constructor
    · intro hA
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, (hAE c ω hc).1 hA⟩, hc⟩
    · rintro ⟨c', hc', hc'ω⟩
      have hcc : c = c' := by
        by_contra hne
        exact (Set.disjoint_left.1
          (radCyl_disjoint (Set.mem_univ c) (Set.mem_univ c') hne)) hc hc'ω
      subst hcc
      exact (hAE c ω hc).2 (Finset.mem_filter.1 hc').2
  rw [measure_congr hcongr,
    measure_biUnion_finset (radCyl_disjoint.subset (Set.subset_univ _))
      (fun c _ ↦ radCyl_measurable c)]
  simp [measure_radCyl]

private lemma iIndepFun_of_measurable_blockSigma {Ω ι κ G' : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : κ → Ω → ℝ}
    (hZ : iIndepFun Z P) (hZm : ∀ n, Measurable (Z n))
    {S : ι → Set κ} (hdisj : Pairwise (Disjoint on S))
    {f : ι → Ω → G'} [MeasurableSpace G']
    (hf : ∀ i, Measurable[TauCeti.Probability.blockSigma Z (S i)] (f i)) :
    iIndepFun f P := by
  classical
  have : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hind_blk : iIndep (fun i ↦ TauCeti.Probability.blockSigma Z (S i)) P := by
    rw [iIndep_iff]
    intro s A hA
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hdisj_union : Disjoint (S i) (⋃ j ∈ s, S j) :=
        Set.disjoint_iUnion₂_right.2 fun j hj ↦ hdisj (ne_of_mem_of_not_mem hj hi).symm
      have hind_pair := TauCeti.Probability.indep_blockSigma_of_disjoint hZ hZm hdisj_union
      have hAi : MeasurableSet[TauCeti.Probability.blockSigma Z (S i)] (A i) :=
        hA i (Finset.mem_insert_self i s)
      have hAs : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ j ∈ s, S j)] (⋂ j ∈ s, A j) :=
        Finset.measurableSet_biInter _ fun j hj ↦
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hj) _
            (hA j (Finset.mem_insert_of_mem hj))
      rw [Finset.set_biInter_insert, (Indep_iff _ _ _).1 hind_pair _ _ hAi hAs,
        ih (fun j hj ↦ hA j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]
  exact iIndep_of_iIndep_of_le hind_blk fun i ↦ (hf i).comap_le

private lemma isCadlag_ite_le (c : ℝ≥0) (a : ℝ) :
    IsCadlag (fun t : ℝ≥0 ↦ if (c : ℝ) ≤ (t : ℝ) then a else 0) := by
  refine ⟨fun t₀ ↦ ?_, fun t₀ ↦ ?_⟩
  · by_cases ht : (c : ℝ) ≤ (t₀ : ℝ)
    · have hev : ∀ᶠ (t : ℝ≥0) in 𝓝[>] t₀, (if (c : ℝ) ≤ (t : ℝ) then a else 0) =
          if (c : ℝ) ≤ (t₀ : ℝ) then a else 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (hgt : t₀ < t)
        have hct : (c : ℝ) ≤ (t : ℝ) := ht.trans (NNReal.coe_le_coe.mpr hgt.le)
        simp [ht, hct]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
    · have hc_lt : t₀ < c := NNReal.coe_lt_coe.mp (lt_of_not_ge ht)
      have hmem : Set.Iio c ∈ 𝓝[>] t₀ := nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hc_lt)
      have hev : ∀ᶠ (t : ℝ≥0) in 𝓝[>] t₀, (if (c : ℝ) ≤ (t : ℝ) then a else 0) =
          if (c : ℝ) ≤ (t₀ : ℝ) then a else 0 := by
        filter_upwards [hmem] with t (hlt : t < c)
        have hnot : ¬ (c : ℝ) ≤ (t : ℝ) := not_le.mpr (NNReal.coe_lt_coe.mpr hlt)
        simp [ht, hnot]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · by_cases ht : (t₀ : ℝ) ≤ (c : ℝ)
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (hlt : t < t₀)
      have hnot : ¬ (c : ℝ) ≤ (t : ℝ) :=
        not_le.mpr ((NNReal.coe_lt_coe.mpr hlt).trans_le ht)
      simp [hnot]
    · have hc_lt : c < t₀ := NNReal.coe_lt_coe.mp (lt_of_not_ge ht)
      have hmem : Set.Ioi c ∈ 𝓝[<] t₀ := nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hc_lt)
      refine ⟨a, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hmem] with t (hgt : c < t)
      have hle : (c : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hgt.le
      simp [hle]

private lemma int_abs_ge_one_iff_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (z : ℤ) :
    r ≤ |(z : ℝ)| ↔ (1 : ℤ) ≤ |z| := by
  constructor
  · intro h
    have hne : z ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, abs_zero] at h
      linarith
    exact Int.one_le_abs hne
  · intro h
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
    exact hr1.trans h1

private lemma int_abs_ge_one_iff_lt {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (z : ℤ) :
    r < |(z : ℝ)| ↔ (1 : ℤ) ≤ |z| := by
  constructor
  · intro h
    have hne : z ≠ 0 := by
      rintro rfl
      simp only [Int.cast_zero, abs_zero] at h
      linarith
    exact Int.one_le_abs hne
  · intro h
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast h
    exact hr1.trans_le h1

private lemma iIndepFun_paired_rad :
    iIndepFun (fun (k : ℕ) (ω : ℕ → ℝ) ↦ (ω (2 * k) + ω (2 * k + 1)) / 2) radProb := by
  let X (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k
  have hindX : iIndepFun X radProb :=
    TauCeti.Probability.iIndepFun_eval_infinitePi
      fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  let S (k : ℕ) : Set ℕ := {2 * k, 2 * k + 1}
  have hdisj : Pairwise (Disjoint on S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro n hni hnj
    simp only [S, mem_insert_iff, mem_singleton_iff] at hni hnj
    omega
  refine iIndepFun_of_measurable_blockSigma hindX measurable_pi_apply hdisj fun k ↦ ?_
  have hm0 : Measurable[TauCeti.Probability.blockSigma X (S k)] (fun ω : ℕ → ℝ ↦ ω (2 * k)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := X) (S := S k) (i := 2 * k) (by simp [S])
  have hm1 : Measurable[TauCeti.Probability.blockSigma X (S k)]
      (fun ω : ℕ → ℝ ↦ ω (2 * k + 1)) :=
    TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := X) (S := S k) (i := 2 * k + 1) (by simp [S])
  exact (hm0.add hm1).div_const 2

private lemma radPair_eq_int (c : Fin 4 → Bool) (ω : ℕ → ℝ) (hc : ω ∈ radCyl c) :
    (ω 0 + ω 1) / 2 =
      (((radSign (c ⟨0, by decide⟩) + radSign (c ⟨1, by decide⟩)) / 2 : ℤ) : ℝ) ∧
    (ω 2 + ω 3) / 2 =
      (((radSign (c ⟨2, by decide⟩) + radSign (c ⟨3, by decide⟩)) / 2 : ℤ) : ℝ) := by
  have h0 : ω 0 = (radSign (c ⟨0, by decide⟩) : ℝ) := hc ⟨0, by decide⟩
  have h1 : ω 1 = (radSign (c ⟨1, by decide⟩) : ℝ) := hc ⟨1, by decide⟩
  have h2 : ω 2 = (radSign (c ⟨2, by decide⟩) : ℝ) := hc ⟨2, by decide⟩
  have h3 : ω 3 = (radSign (c ⟨3, by decide⟩) : ℝ) := hc ⟨3, by decide⟩
  constructor
  · rw [h0, h1]
    cases c ⟨0, by decide⟩ <;> cases c ⟨1, by decide⟩ <;> norm_num [radSign]
  · rw [h2, h3]
    cases c ⟨2, by decide⟩ <;> cases c ⟨3, by decide⟩ <;> norm_num [radSign]

/-- **Symmetric Rademacher i.i.d. witness and leading-constant sharpness for discrete Etemadi.**
On the product space `(ℕ → ℝ, radProb)` of i.i.d. Rademacher laws:
1. the coordinate sequence `X k ω = ω k` is i.i.d., satisfies discrete Etemadi for every `m, α`, and
   at `m = 2, α = 1 / 3` satisfies
   `P {∃ k ≤ 2, 3 * (1 / 3) ≤ |S_k|} = 1 > 1 / 2 = P {1 / 3 ≤ |S_2|}`;
2. the paired lazy-Rademacher sequence `Z k ω = (ω (2 * k) + ω (2 * k + 1)) / 2` is i.i.d.,
   satisfies discrete Etemadi for every `m, α`, and at `m = 2, α = 1 / 3` satisfies
   `P {∃ k ≤ 2, 3 * (1 / 3) ≤ |S_k|} = 3 / 4` while
   `⨆ k ∈ Set.Iic 2, P {1 / 3 ≤ |S_k|} = 5 / 8`, so no constant `c < 6 / 5` (in particular no
   `c ≤ 1`) can replace `3` in Etemadi's inequality. -/
theorem exists_iid_rademacher_etemadi_and_sharpness :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P)
      (X Z : ℕ → (ℕ → ℝ) → ℝ),
      iIndepFun X P ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
      iIndepFun Z P ∧ (∀ k, IdentDistrib (Z k) (Z 0) P P) ∧
      (∀ m α, P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, X j ω‖} ≤
        3 * ⨆ k ∈ Set.Iic m, P {ω | α ≤ ‖∑ j ∈ Finset.range k, X j ω‖}) ∧
      P {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, X j ω‖} = 1 ∧
      P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 2, X j ω‖} = 1 / 2 ∧
      (∀ m α, P {ω | ∃ k ≤ m, 3 * α ≤ ‖∑ j ∈ Finset.range k, Z j ω‖} ≤
        3 * ⨆ k ∈ Set.Iic m, P {ω | α ≤ ‖∑ j ∈ Finset.range k, Z j ω‖}) ∧
      P {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖} = 3 / 4 ∧
      (⨆ k ∈ Set.Iic 2, P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖}) = 5 / 8 ∧
      ∀ c : ℝ≥0∞, c < 6 / 5 →
        ¬ (P {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖} ≤
          c * ⨆ k ∈ Set.Iic 2, P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖}) := by
  let P : Measure (ℕ → ℝ) := radProb
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let X (k : ℕ) (ω : ℕ → ℝ) : ℝ := ω k
  let Z (k : ℕ) (ω : ℕ → ℝ) : ℝ := (ω (2 * k) + ω (2 * k + 1)) / 2
  have hindX : iIndepFun X P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure
  have hidentX (k : ℕ) : IdentDistrib (X k) (X 0) P P :=
    TauCeti.Probability.rademacherMeasure.identDistrib_eval_infinitePi k 0
  have hXm (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  have hZm (k : ℕ) : Measurable (Z k) :=
    ((measurable_pi_apply (2 * k)).add (measurable_pi_apply (2 * k + 1))).div_const 2
  have hindZ : iIndepFun Z P := iIndepFun_paired_rad
  have hidentZ (k : ℕ) : IdentDistrib (Z k) (Z 0) P P := by
    refine ⟨(hZm k).aemeasurable, (hZm 0).aemeasurable, ?_⟩
    have hmap (j : ℕ) :
        P.map (Z j) =
          (TauCeti.Probability.rademacherMeasure.prod
            TauCeti.Probability.rademacherMeasure).map (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) := by
      have hm_pair : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) :=
        Measurable.div_const (measurable_fst.add measurable_snd) 2
      have hcomp : Z j = (fun p : ℝ × ℝ ↦ (p.1 + p.2) / 2) ∘
          (fun ω : ℕ → ℝ ↦ (ω (2 * j), ω (2 * j + 1))) := rfl
      rw [hcomp, ← Measure.map_map hm_pair ((measurable_pi_apply _).prodMk (measurable_pi_apply _))]
      dsimp only [P, radProb]
      rw [Measure.infinitePi_map_eval_prod (by omega : 2 * j ≠ 2 * j + 1)]
    rw [hmap k, hmap 0]
  have hX_max2 : P {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, X j ω‖} = 1 := by
    have hcalc := measure_eq_card_radCyl (m := 2)
      (A := {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, X j ω‖})
      (fun c ↦ (1 : ℤ) ≤ |radSign (c 0)| ∨ (1 : ℤ) ≤ |radSign (c 0) + radSign (c 1)|)
      fun c ω hc ↦ by
      simp only [mem_ofPred_eq, Real.norm_eq_abs, X]
      have h0 : ω 0 = (radSign (c 0) : ℝ) := hc ⟨0, by decide⟩
      have h1 : ω 1 = (radSign (c 1) : ℝ) := hc ⟨1, by decide⟩
      constructor
      · rintro ⟨k, hk2, hle⟩
        interval_cases k
        · norm_num at hle
        · left; simp only [Finset.sum_range_one, h0] at hle
          exact (int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).1 (by linarith)
        · right; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1] at hle
          rw [← Int.cast_add] at hle
          exact (int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).1 (by linarith)
      · rintro (h | h)
        · refine ⟨1, by decide, ?_⟩
          simp only [Finset.sum_range_one, h0]
          exact le_trans (by norm_num)
            ((int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).2 h)
        · refine ⟨2, by decide, ?_⟩
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, h1]
          rw [← Int.cast_add]
          exact le_trans (by norm_num)
            ((int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).2 h)
    rw [hcalc]
    have hcard : (Finset.univ.filter (fun c : Fin 2 → Bool ↦
        (1 : ℤ) ≤ |radSign (c 0)| ∨ (1 : ℤ) ≤ |radSign (c 0) + radSign (c 1)|)).card = 4 := by
      decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hX_end2 : P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 2, X j ω‖} = 1 / 2 := by
    have hcalc := measure_eq_card_radCyl (m := 2)
      (A := {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 2, X j ω‖})
      (fun c ↦ (1 : ℤ) ≤ |radSign (c 0) + radSign (c 1)|) fun c ω hc ↦ by
      simp only [mem_ofPred_eq, Real.norm_eq_abs, X, Finset.sum_range_succ, Finset.sum_range_zero,
        zero_add, hc ⟨0, by decide⟩, hc ⟨1, by decide⟩]
      rw [← Int.cast_add]
      exact int_abs_ge_one_iff_le (r := 1 / 3) (by norm_num) (by norm_num) _
    rw [hcalc]
    have hcard : (Finset.univ.filter (fun c : Fin 2 → Bool ↦
        (1 : ℤ) ≤ |radSign (c 0) + radSign (c 1)|)).card = 2 := by
      decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  let zq (c : Fin 4 → Bool) (k : Fin 2) : ℤ :=
    (radSign (c ⟨2 * k.val, by omega⟩) + radSign (c ⟨2 * k.val + 1, by omega⟩)) / 2
  have hZ_max2 : P {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖} = 3 / 4 := by
    have hcalc := measure_eq_card_radCyl (m := 4)
      (A := {ω | ∃ k ≤ 2, 3 * (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖})
      (fun c ↦ (1 : ℤ) ≤ |zq c 0| ∨ (1 : ℤ) ≤ |zq c 0 + zq c 1|) fun c ω hc ↦ by
      obtain ⟨hz0, hz1⟩ := radPair_eq_int c ω hc
      change Z 0 ω = (zq c 0 : ℝ) at hz0
      change Z 1 ω = (zq c 1 : ℝ) at hz1
      simp only [mem_ofPred_eq, Real.norm_eq_abs]
      constructor
      · rintro ⟨k, hk2, hle⟩
        interval_cases k
        · norm_num at hle
        · left; simp only [Finset.sum_range_one, hz0] at hle
          exact (int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).1 (by linarith)
        · right; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz0, hz1]
            at hle
          rw [← Int.cast_add] at hle
          exact (int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).1 (by linarith)
      · rintro (h | h)
        · refine ⟨1, by decide, ?_⟩
          simp only [Finset.sum_range_one, hz0]
          exact le_trans (by norm_num)
            ((int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).2 h)
        · refine ⟨2, by decide, ?_⟩
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz0, hz1]
          rw [← Int.cast_add]
          exact le_trans (by norm_num)
            ((int_abs_ge_one_iff_le (r := 1) (by norm_num) (by norm_num) _).2 h)
    rw [hcalc]
    have hcard : (Finset.univ.filter
        (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0| ∨ (1 : ℤ) ≤ |zq c 0 + zq c 1|)).card =
        12 := by decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hZ_sup2 :
      (⨆ k ∈ Set.Iic 2, P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖}) = 5 / 8 := by
    have hZ0 : P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 0, Z j ω‖} = 0 := by
      have hempty : {ω : ℕ → ℝ | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 0, Z j ω‖} = ∅ := by
        ext; simp
      rw [hempty, measure_empty]
    have hZ1 : P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 1, Z j ω‖} = 1 / 2 := by
      have hcalc := measure_eq_card_radCyl (m := 4)
        (A := {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 1, Z j ω‖})
        (fun c ↦ (1 : ℤ) ≤ |zq c 0|) fun c ω hc ↦ by
        obtain ⟨hz0, _⟩ := radPair_eq_int c ω hc
        change Z 0 ω = (zq c 0 : ℝ) at hz0
        simp only [mem_ofPred_eq, Real.norm_eq_abs, Finset.sum_range_one, hz0]
        exact int_abs_ge_one_iff_le (r := 1 / 3) (by norm_num) (by norm_num) _
      rw [hcalc]
      have hcard : (Finset.univ.filter (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0|)).card = 8 := by
        decide
      rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    have hZ2 : P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 2, Z j ω‖} = 5 / 8 := by
      have hcalc := measure_eq_card_radCyl (m := 4)
        (A := {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range 2, Z j ω‖})
        (fun c ↦ (1 : ℤ) ≤ |zq c 0 + zq c 1|) fun c ω hc ↦ by
        obtain ⟨hz0, hz1⟩ := radPair_eq_int c ω hc
        change Z 0 ω = (zq c 0 : ℝ) at hz0
        change Z 1 ω = (zq c 1 : ℝ) at hz1
        simp only [mem_ofPred_eq, Real.norm_eq_abs, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, hz0, hz1]
        rw [← Int.cast_add]
        exact int_abs_ge_one_iff_le (r := 1 / 3) (by norm_num) (by norm_num) _
      rw [hcalc]
      have hcard : (Finset.univ.filter
          (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0 + zq c 1|)).card = 10 := by decide
      rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun k hk ↦ ?_
      rw [Set.mem_Iic] at hk
      interval_cases k
      · rw [hZ0]; exact bot_le
      · rw [hZ1, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
        norm_num
      · rw [hZ2]
    · rw [← hZ2]
      exact le_biSup (f := fun k ↦ P {ω | (1 / 3 : ℝ) ≤ ‖∑ j ∈ Finset.range k, Z j ω‖}) (le_refl 2)
  refine ⟨P, ‹_›, X, Z, hindX, hidentX, hindZ, hidentZ,
    fun m α ↦ measure_exists_le_norm_sum_ge_three_mul_le hindX (fun k _ ↦ (hXm k).aemeasurable) α,
    hX_max2, hX_end2,
    fun m α ↦ measure_exists_le_norm_sum_ge_three_mul_le hindZ (fun k _ ↦ (hZm k).aemeasurable) α,
    hZ_max2, hZ_sup2, fun c hc hle ↦ ?_⟩
  rw [hZ_max2, hZ_sup2] at hle
  have h58_ne0 : (5 / 8 : ℝ≥0∞) ≠ 0 := (ENNReal.div_pos (by norm_num) (by finiteness)).ne'
  have hmul : c * (5 / 8 : ℝ≥0∞) < (6 / 5 : ℝ≥0∞) * (5 / 8 : ℝ≥0∞) := by
    rw [mul_comm c (5 / 8), mul_comm (6 / 5) (5 / 8)]
    exact ENNReal.mul_lt_mul_right h58_ne0 (by finiteness) hc
  have hprod : (6 / 5 : ℝ≥0∞) * (5 / 8 : ℝ≥0∞) = (3 / 4 : ℝ≥0∞) := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  exact (hle.trans_lt (hmul.trans_eq hprod)).false

/-- **Sharpness of independence for discrete Etemadi.**
On `(ℕ → ℝ, radProb)`, there is a measurable sequence `W : ℕ → (ℕ → ℝ) → ℝ` failing
`iIndepFun W P` for which `P {∃ k ≤ 4, 3 * 1 ≤ |∑_{j < k} W j|} = 1` exceeds
`3 * ⨆ k ∈ Set.Iic 4, P {1 ≤ |∑_{j < k} W j|} = 3 / 4`. -/
theorem exists_nonindep_etemadi_failure :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (W : ℕ → (ℕ → ℝ) → ℝ),
      (∀ k, Measurable (W k)) ∧ ¬ iIndepFun W P ∧
      P {ω | ∃ k ≤ 4, 3 * (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖} = 1 ∧
      (3 * ⨆ k ∈ Set.Iic 4, P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖}) = 3 / 4 ∧
      ¬ (P {ω | ∃ k ≤ 4, 3 * (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖} ≤
        3 * ⨆ k ∈ Set.Iic 4, P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖}) := by
  let P : Measure (ℕ → ℝ) := radProb
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let U : ℕ → (ℕ → ℝ) → ℝ
    | 0, ω => if ω 0 = 1 ∧ ω 1 = 1 then 3 else 0
    | 1, ω => if ω 0 = 1 ∧ ω 1 = -1 then 3 else 0
    | 2, ω => if ω 0 = -1 ∧ ω 1 = 1 then 3 else 0
    | 3, ω => if ω 0 = -1 ∧ ω 1 = -1 then 3 else 0
    | _, _ => 0
  let W : ℕ → (ℕ → ℝ) → ℝ
    | 0, ω => U 0 ω
    | k + 1, ω => U (k + 1) ω - U k ω
  have hUm (k : ℕ) : Measurable (U k) := by
    have heq (a b : ℝ) : MeasurableSet {ω : ℕ → ℝ | ω 0 = a ∧ ω 1 = b} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).inter
        (measurableSet_eq_fun (measurable_pi_apply 1) measurable_const)
    rcases k with _ | _ | _ | _ | k
    · exact Measurable.ite (heq 1 1) measurable_const measurable_const
    · exact Measurable.ite (heq 1 (-1)) measurable_const measurable_const
    · exact Measurable.ite (heq (-1) 1) measurable_const measurable_const
    · exact Measurable.ite (heq (-1) (-1)) measurable_const measurable_const
    · exact measurable_const
  have hWm (k : ℕ) : Measurable (W k) := by
    rcases k with _ | k
    · exact hUm 0
    · exact (hUm (k + 1)).sub (hUm k)
  have hsum (k : ℕ) (ω : ℕ → ℝ) : ∑ j ∈ Finset.range (k + 1), W j ω = U k ω := by
    induction k with
    | zero => simp [W]
    | succ k ih => rw [Finset.sum_range_succ, ih]; simp [W]
  have hU_prob (k : ℕ) (hk : k < 4) : P {ω | (1 : ℝ) ≤ |U k ω|} = 1 / 4 := by
    have hr (b₀ b₁ : Bool) :
        P {ω | (1 : ℝ) ≤ |if ω 0 = (radSign b₀ : ℝ) ∧ ω 1 = (radSign b₁ : ℝ)
          then (3 : ℝ) else 0|} = 1 / 4 := by
      have hcalc := measure_eq_card_radCyl (m := 2)
        (A := {ω | (1 : ℝ) ≤ |if ω 0 = (radSign b₀ : ℝ) ∧ ω 1 = (radSign b₁ : ℝ)
          then (3 : ℝ) else 0|})
        (fun c ↦ c 0 = b₀ ∧ c 1 = b₁) fun c ω hc ↦ by
        simp only [mem_ofPred_eq, hc ⟨0, by decide⟩, hc ⟨1, by decide⟩]
        by_cases h0 : c 0 = b₀ <;> by_cases h1 : c 1 = b₁
        · simp [h0, h1]
        · have hne : (radSign (c 1) : ℝ) ≠ (radSign b₁ : ℝ) := by
            cases hc1 : c 1 <;> cases hb1 : b₁ <;> simp [hc1, hb1, radSign] at h1 ⊢ <;> norm_num
          simp [h0, h1, hne, show ¬ (1 : ℝ) ≤ 0 by norm_num]
        · have hne : (radSign (c 0) : ℝ) ≠ (radSign b₀ : ℝ) := by
            cases hc0 : c 0 <;> cases hb0 : b₀ <;> simp [hc0, hb0, radSign] at h0 ⊢ <;> norm_num
          simp [h0, hne, show ¬ (1 : ℝ) ≤ 0 by norm_num]
        · have hne : (radSign (c 0) : ℝ) ≠ (radSign b₀ : ℝ) := by
            cases hc0 : c 0 <;> cases hb0 : b₀ <;> simp [hc0, hb0, radSign] at h0 ⊢ <;> norm_num
          simp [h0, hne, show ¬ (1 : ℝ) ≤ 0 by norm_num]
      rw [hcalc]
      have hcard : (Finset.univ.filter (fun c : Fin 2 → Bool ↦ c 0 = b₀ ∧ c 1 = b₁)).card = 1 := by
        cases b₀ <;> cases b₁ <;> decide
      rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
      norm_num
    interval_cases k
    · simpa [U, radSign] using hr true true
    · simpa [U, radSign] using hr true false
    · simpa [U, radSign] using hr false true
    · simpa [U, radSign] using hr false false
  have hsup : (3 * ⨆ k ∈ Set.Iic 4, P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖}) = 3 / 4 := by
    have h0 : P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range 0, W j ω‖} = 0 := by
      have hempty : {ω : ℕ → ℝ | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range 0, W j ω‖} = ∅ := by
        ext; simp
      rw [hempty, measure_empty]
    have hk_eq (k : ℕ) (hk1 : 1 ≤ k) (hk4 : k ≤ 4) :
        P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖} = 1 / 4 := by
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨j, rfl⟩
      simp_rw [hsum j, Real.norm_eq_abs]
      exact hU_prob j (by omega)
    have hbi : (⨆ k ∈ Set.Iic 4, P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖}) = 1 / 4 := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun k hk ↦ ?_
        rw [Set.mem_Iic] at hk
        rcases eq_or_ne k 0 with rfl | hne
        · rw [h0]; exact bot_le
        · rw [hk_eq k (Nat.pos_of_ne_zero hne) hk]
      · rw [← hk_eq 1 (le_refl 1) (by decide)]
        exact le_biSup (f := fun k ↦ P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖})
          (by decide : 1 ≤ 4)
    rw [hbi, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hmax : P {ω | ∃ k ≤ 4, 3 * (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖} = 1 := by
    have hcalc := measure_eq_card_radCyl (m := 2)
      (A := {ω | ∃ k ≤ 4, 3 * (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖})
      (fun _ ↦ True) fun c ω hc ↦ by
      simp only [mem_ofPred_eq, Real.norm_eq_abs, iff_true]
      have h0 : ω 0 = (radSign (c 0) : ℝ) := hc ⟨0, by decide⟩
      have h1 : ω 1 = (radSign (c 1) : ℝ) := hc ⟨1, by decide⟩
      cases hc0 : c 0 <;> cases hc1 : c 1
      · refine ⟨4, by decide, ?_⟩
        rw [hsum 3 ω]; simp [U, h0, h1, hc0, hc1, radSign]
      · refine ⟨3, by decide, ?_⟩
        rw [hsum 2 ω]; simp [U, h0, h1, hc0, hc1, radSign]
      · refine ⟨2, by decide, ?_⟩
        rw [hsum 1 ω]; simp [U, h0, h1, hc0, hc1, radSign]
      · refine ⟨1, by decide, ?_⟩
        rw [hsum 0 ω]; simp [U, h0, h1, hc0, hc1, radSign]
    rw [hcalc]
    simp only [Finset.filter_true, Finset.card_univ, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const]
    rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hnot_le : ¬ (P {ω | ∃ k ≤ 4, 3 * (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖} ≤
      3 * ⨆ k ∈ Set.Iic 4, P {ω | (1 : ℝ) ≤ ‖∑ j ∈ Finset.range k, W j ω‖}) := by
    rw [hmax, hsup, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
    norm_num
  have hnot_ind : ¬ iIndepFun W P := fun hindW ↦
    hnot_le (measure_exists_le_norm_sum_ge_three_mul_le hindW (fun k _ ↦ (hWm k).aemeasurable) 1)
  exact ⟨P, ‹_›, W, hWm, hnot_ind, hmax, hsup, hnot_le⟩

/-- **Continuous-time càdlàg step-process witness for Etemadi's inequality.**
On `(ℕ → ℝ, radProb)`, the two-jump process
`Y t ω = (if 1 ≤ t then Z 0 ω else 0) + (if 2 ≤ t then Z 1 ω else 0)` with
`Z k ω = (ω (2 * k) + ω (2 * k + 1)) / 2` vanishes at `0`, is everywhere càdlàg on `ℝ≥0`, has
independent increments (`HasIndepIncrements`), satisfies the continuous-time Etemadi maximal
inequality for every `T ≥ 0` and `α ≥ 0`, and at `T = 2, α = 1 / 4` exhibits the nontrivial gap
`⨆ t ∈ Set.Icc 0 2, P {1 / 4 < ‖Y t‖} = 5 / 8 < 3 / 4 = P {3 * (1 / 4) < sSup ...} < 15 / 8`. -/
theorem exists_cadlag_step_process_etemadi :
    ∃ (P : Measure (ℕ → ℝ)) (_ : IsProbabilityMeasure P) (Y : ℝ → (ℕ → ℝ) → ℝ),
      (∀ ω, Y 0 ω = 0) ∧ (∀ ω, IsCadlag (fun t : ℝ≥0 ↦ Y (t : ℝ) ω)) ∧
      (∀ t : ℝ, 0 ≤ t → Measurable (Y t)) ∧
      HasIndepIncrements (fun t : ℝ≥0 ↦ Y (t : ℝ)) P ∧
      (∀ {T : ℝ}, 0 ≤ T → ∀ {α : ℝ}, 0 ≤ α →
        P {ω | 3 * α < sSup ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 T)} ≤
          3 * ⨆ t ∈ Set.Icc 0 T, P {ω | α < ‖Y t ω‖}) ∧
      P {ω | 3 * (1 / 4 : ℝ) < sSup ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 2)} = 3 / 4 ∧
      (⨆ t ∈ Set.Icc 0 2, P {ω | (1 / 4 : ℝ) < ‖Y t ω‖}) = 5 / 8 := by
  let P : Measure (ℕ → ℝ) := radProb
  have : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  let Z (k : ℕ) (ω : ℕ → ℝ) : ℝ := (ω (2 * k) + ω (2 * k + 1)) / 2
  let Y (t : ℝ) (ω : ℕ → ℝ) : ℝ := (if 1 ≤ t then Z 0 ω else 0) + (if 2 ≤ t then Z 1 ω else 0)
  have hZm (k : ℕ) : Measurable (Z k) :=
    ((measurable_pi_apply (2 * k)).add (measurable_pi_apply (2 * k + 1))).div_const 2
  have hindZ : iIndepFun Z P := iIndepFun_paired_rad
  have hY0 (ω : ℕ → ℝ) : Y 0 ω = 0 := by simp only [Y]; norm_num
  have hYcad (ω : ℕ → ℝ) : IsCadlag (fun t : ℝ≥0 ↦ Y (t : ℝ) ω) :=
    (isCadlag_ite_le 1 (Z 0 ω)).add (isCadlag_ite_le 2 (Z 1 ω))
  have hYm (t : ℝ) (_ : 0 ≤ t) : Measurable (Y t) := by
    dsimp only [Y]
    split_ifs <;> measurability
  have hYind : HasIndepIncrements (fun t : ℝ≥0 ↦ Y (t : ℝ)) P := by
    intro n t ht
    let S (i : Fin n) : Set ℕ :=
      {k | (k = 0 ∧ (t i.castSucc : ℝ) < 1 ∧ 1 ≤ (t i.succ : ℝ)) ∨
        (k = 1 ∧ (t i.castSucc : ℝ) < 2 ∧ 2 ≤ (t i.succ : ℝ))}
    have hdisj : Pairwise (Disjoint on S) := by
      intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      intro k hki hkj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : (t i.succ : ℝ) ≤ (t j.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt)))
        rcases hki with ⟨rfl, _, h1⟩ | ⟨rfl, _, h2⟩ <;>
          rcases hkj with ⟨_, h1', _⟩ | ⟨_, h2', _⟩ <;> linarith
      · have hle : (t j.succ : ℝ) ≤ (t i.castSucc : ℝ) :=
          NNReal.coe_le_coe.mpr (ht (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hgt)))
        rcases hki with ⟨rfl, h1', _⟩ | ⟨rfl, h2', _⟩ <;>
          rcases hkj with ⟨_, _, h1⟩ | ⟨_, _, h2⟩ <;> linarith
    refine iIndepFun_of_measurable_blockSigma hindZ hZm hdisj fun i ↦ ?_
    have hle : (t i.castSucc : ℝ) ≤ (t i.succ : ℝ) :=
      NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))
    have heq : (fun ω ↦ Y (t i.succ : ℝ) ω - Y (t i.castSucc : ℝ) ω) =
        fun ω ↦
          (if (t i.castSucc : ℝ) < 1 ∧ 1 ≤ (t i.succ : ℝ) then Z 0 ω else 0) +
          (if (t i.castSucc : ℝ) < 2 ∧ 2 ≤ (t i.succ : ℝ) then Z 1 ω else 0) := by
      have hstep (c x : ℝ) :
          (if c ≤ (t i.succ : ℝ) then x else 0) - (if c ≤ (t i.castSucc : ℝ) then x else 0) =
            if (t i.castSucc : ℝ) < c ∧ c ≤ (t i.succ : ℝ) then x else 0 := by
        by_cases ha : c ≤ (t i.castSucc : ℝ) <;> by_cases hb : c ≤ (t i.succ : ℝ)
        · simp [ha, hb]
        · exact (hb (ha.trans hle)).elim
        · simp [ha, hb, lt_of_not_ge ha]
        · simp [ha, hb]
      ext ω
      dsimp only [Y]
      rw [add_sub_add_comm, hstep 1 (Z 0 ω), hstep 2 (Z 1 ω)]
    rw [heq]
    have hm0 : Measurable[TauCeti.Probability.blockSigma Z (S i)]
        (fun ω ↦ if (t i.castSucc : ℝ) < 1 ∧ 1 ≤ (t i.succ : ℝ) then Z 0 ω else 0) := by
      by_cases h1 : (t i.castSucc : ℝ) < 1 ∧ 1 ≤ (t i.succ : ℝ)
      · simp only [h1, and_self, ↓reduceIte]
        exact TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := Z) (S := S i) (i := 0) (Or.inl ⟨rfl, h1.1, h1.2⟩)
      · simp only [h1, ↓reduceIte]
        exact measurable_const
    have hm1 : Measurable[TauCeti.Probability.blockSigma Z (S i)]
        (fun ω ↦ if (t i.castSucc : ℝ) < 2 ∧ 2 ≤ (t i.succ : ℝ) then Z 1 ω else 0) := by
      by_cases h2 : (t i.castSucc : ℝ) < 2 ∧ 2 ≤ (t i.succ : ℝ)
      · simp only [h2, and_self, ↓reduceIte]
        exact TauCeti.Probability.measurable_blockSigma_of_mem
          (Z := Z) (S := S i) (i := 1) (Or.inr ⟨rfl, h2.1, h2.2⟩)
      · simp only [h2, ↓reduceIte]
        exact measurable_const
    exact hm0.add hm1
  have hsSup_eq (ω : ℕ → ℝ) :
      sSup ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 2) = max |Z 0 ω| |Z 0 ω + Z 1 ω| := by
    let M : ℝ := max |Z 0 ω| |Z 0 ω + Z 1 ω|
    have hbdd : BddAbove ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 2) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      dsimp only [Y]
      rw [Real.norm_eq_abs]
      split_ifs with h1 h2
      · exact le_max_right _ _
      · simp only [add_zero]; exact le_max_left _ _
      · linarith
      · simp only [add_zero, abs_zero]; exact le_trans (abs_nonneg _) (le_max_left _ _)
    have hne : ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 2).Nonempty :=
      ⟨‖Y 0 ω‖, 0, ⟨le_rfl, by norm_num⟩, rfl⟩
    refine le_antisymm (csSup_le hne ?_) (max_le ?_ ?_)
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only [Y]
      rw [Real.norm_eq_abs]
      split_ifs with h1 h2
      · exact le_max_right _ _
      · simp only [add_zero]; exact le_max_left _ _
      · linarith
      · simp only [add_zero, abs_zero]; exact le_trans (abs_nonneg _) (le_max_left _ _)
    · have h1 : ‖Y 1 ω‖ = |Z 0 ω| := by simp [Y, Real.norm_eq_abs]
      rw [← h1]
      exact le_csSup hbdd ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    · have h2 : ‖Y 2 ω‖ = |Z 0 ω + Z 1 ω| := by simp [Y, Real.norm_eq_abs]
      rw [← h2]
      exact le_csSup hbdd ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩
  let zq (c : Fin 4 → Bool) (k : Fin 2) : ℤ :=
    (radSign (c ⟨2 * k.val, by omega⟩) + radSign (c ⟨2 * k.val + 1, by omega⟩)) / 2
  have hsSup_prob :
      P {ω | 3 * (1 / 4 : ℝ) < sSup ((fun t ↦ ‖Y t ω‖) '' Set.Icc 0 2)} = 3 / 4 := by
    simp_rw [hsSup_eq]
    have hcalc := measure_eq_card_radCyl (m := 4)
      (A := {ω | 3 * (1 / 4 : ℝ) < max |Z 0 ω| |Z 0 ω + Z 1 ω|})
      (fun c ↦ (1 : ℤ) ≤ |zq c 0| ∨ (1 : ℤ) ≤ |zq c 0 + zq c 1|) fun c ω hc ↦ by
      obtain ⟨hz0, hz1⟩ := radPair_eq_int c ω hc
      change Z 0 ω = (zq c 0 : ℝ) at hz0
      change Z 1 ω = (zq c 1 : ℝ) at hz1
      simp only [mem_ofPred_eq, hz0, hz1, lt_max_iff]
      rw [← Int.cast_add, int_abs_ge_one_iff_lt (by norm_num) (by norm_num) (zq c 0),
        int_abs_ge_one_iff_lt (by norm_num) (by norm_num) (zq c 0 + zq c 1)]
    rw [hcalc]
    have hcard : (Finset.univ.filter
        (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0| ∨ (1 : ℤ) ≤ |zq c 0 + zq c 1|)).card =
        12 := by decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hY1_prob : P {ω | (1 / 4 : ℝ) < ‖Y 1 ω‖} = 1 / 2 := by
    have hcalc := measure_eq_card_radCyl (m := 4)
      (A := {ω | (1 / 4 : ℝ) < ‖Y 1 ω‖})
      (fun c ↦ (1 : ℤ) ≤ |zq c 0|) fun c ω hc ↦ by
      obtain ⟨hz0, _⟩ := radPair_eq_int c ω hc
      change Z 0 ω = (zq c 0 : ℝ) at hz0
      simp only [mem_ofPred_eq, Real.norm_eq_abs, Y, le_refl, ↓reduceIte,
        show ¬ ((2 : ℝ) ≤ 1) by norm_num, add_zero, hz0]
      exact int_abs_ge_one_iff_lt (by norm_num) (by norm_num) (zq c 0)
    rw [hcalc]
    have hcard : (Finset.univ.filter (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0|)).card = 8 := by
      decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hY2_prob : P {ω | (1 / 4 : ℝ) < ‖Y 2 ω‖} = 5 / 8 := by
    have hcalc := measure_eq_card_radCyl (m := 4)
      (A := {ω | (1 / 4 : ℝ) < ‖Y 2 ω‖})
      (fun c ↦ (1 : ℤ) ≤ |zq c 0 + zq c 1|) fun c ω hc ↦ by
      obtain ⟨hz0, hz1⟩ := radPair_eq_int c ω hc
      change Z 0 ω = (zq c 0 : ℝ) at hz0
      change Z 1 ω = (zq c 1 : ℝ) at hz1
      simp only [mem_ofPred_eq, Real.norm_eq_abs, Y,
        show (1 : ℝ) ≤ 2 by norm_num, ↓reduceIte, le_refl, hz0, hz1]
      rw [← Int.cast_add]
      exact int_abs_ge_one_iff_lt (by norm_num) (by norm_num) (zq c 0 + zq c 1)
    rw [hcalc]
    have hcard : (Finset.univ.filter
        (fun c : Fin 4 → Bool ↦ (1 : ℤ) ≤ |zq c 0 + zq c 1|)).card = 10 := by decide
    rw [hcard, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)]
    norm_num
  have hsup_prob : (⨆ t ∈ Set.Icc 0 2, P {ω | (1 / 4 : ℝ) < ‖Y t ω‖}) = 5 / 8 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun t ht ↦ ?_
      by_cases h1 : 1 ≤ t
      · by_cases h2 : 2 ≤ t
        · have ht2 : t = 2 := le_antisymm ht.2 h2
          rw [ht2, hY2_prob]
        · have heq : {ω | (1 / 4 : ℝ) < ‖Y t ω‖} = {ω | (1 / 4 : ℝ) < ‖Y 1 ω‖} := by
            ext ω; simp [Y, h1, h2]
          rw [heq, hY1_prob, ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
          norm_num
      · have heq : {ω | (1 / 4 : ℝ) < ‖Y t ω‖} = ∅ := by
          ext ω; have h2 : ¬ (2 : ℝ) ≤ t := by linarith
          simp [Y, h1, h2]
        rw [heq, measure_empty]; exact bot_le
    · rw [← hY2_prob]
      exact le_biSup (f := fun t ↦ P {ω | (1 / 4 : ℝ) < ‖Y t ω‖}) ⟨by norm_num, le_rfl⟩
  refine ⟨P, ‹_›, Y, hY0, hYcad, hYm, hYind, ?_, hsSup_prob, hsup_prob⟩
  intro T hT α hα
  exact measure_sSup_Icc_gt_three_mul_le_of_isCadlag hT hYind
    (fun t ht ↦ (hYm t ht.1).aemeasurable) hY0 hYcad hα

end Witnesses

end ProbabilityTheory
