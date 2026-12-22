/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedJoin

import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
import PaperLib.Dynamics.Ergodic.KolmogorovSinai.WeightedBlock
import TauCeti.Probability.Ergodic.Bernoulli.Action
import TauCeti.Probability.Ergodic.Bernoulli.Shift

/-!
# Weighted Shannon–McMillan–Breiman Theorem

This module proves Feng–Huang's weighted Shannon–McMillan–Breiman (weighted equipartition) theorem
for finitely many nonnegative weights on an arbitrary probability-preserving dynamical system
`(Ω, m₀, μ, T)` under standard Lean axioms, building on `Finpartition.weightedDynJoin` and
`MeasureTheory.weightedTailCondInfo`:

- `MeasureTheory.MeasurePreserving.ae_tendsto_infoFun_weightedDynJoin_div`: almost-everywhere
  convergence of $\frac{1}{N} I_\mu(\mathrm{weightedDynJoin}\, T\, a\, P\, N)$ to
  $\sum_{i=0}^{k-1} a_i \mu[F_i \mid \mathcal{I}_T]$.
- `Ergodic.ae_tendsto_infoFun_weightedDynJoin_div`: ergodic specialization to
  $\sum_{i=0}^{k-1} a_i h_\mu(T, \mathrm{tailJoin}\, P\, i)$.
- `MeasureTheory.MeasurePreserving.tendsto_partitionEntropy_weightedDynJoin_div`: convergence of
  $\frac{1}{N} H_\mu(\mathrm{weightedDynJoin}\, T\, a\, P\, N)$ to
  $\sum_{i=0}^{k-1} a_i h_\mu(T, \mathrm{tailJoin}\, P\, i)$ via Fatou's lemma and blockwise
  subadditivity.
- `MeasureTheory.exists_nontrivial_weightedDynJoin_pos`: concrete `[Nontrivial]` two-weight
  witness on `(ℕ → Bool)` with the fair Bernoulli shift.

## Main results

* `MeasureTheory.MeasurePreserving.ae_tendsto_infoFun_weightedDynJoin_div`
* `Ergodic.ae_tendsto_infoFun_weightedDynJoin_div`
* `MeasureTheory.MeasurePreserving.tendsto_partitionEntropy_weightedDynJoin_div`
* `MeasureTheory.exists_nontrivial_weightedDynJoin_pos`

## References

* D.-J. Feng and W. Huang, *Variational principle for weighted topological pressure*, J. Math.
  Pures Appl. **106** (2016), 411–452, `doi:10.1016/j.matpur.2016.02.016`.
* T. Downarowicz, *Entropy in Dynamical Systems*, Cambridge University Press, 2011,
  `doi:10.1017/cbo9780511976155`.
* P. C. Shields, *The Ergodic Theory of Discrete Sample Paths*, Graduate Studies in Mathematics,
  Vol. 13, Amer. Math. Soc., 1996, `doi:10.1090/gsm/013`.
* Fangzhou Cai, *Local weighted topological pressure*, arXiv:2307.08021 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Finset Function Set
open scoped ENNReal MeasureTheory Topology

namespace MeasureTheory

section WeightedSMBProof

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma measurableSet_of_mem_finsetInf {ι : Type*}
    {S : Finset ι} {f : ι → Finpartition (Set.univ : Set Ω)}
    (hf : ∀ i ∈ S, ∀ A ∈ (f i).parts, MeasurableSet A) {B : Set Ω}
    (hB : B ∈ (S.inf f).parts) : MeasurableSet B := by
  classical
  induction S using Finset.induction generalizing B with
  | empty =>
    rw [Finset.inf_empty] at hB
    exact (Finset.mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB)) ▸ MeasurableSet.univ
  | @insert i S _ ih =>
    rw [Finset.inf_insert] at hB
    exact Finpartition.measurableSet_of_mem_inf (hf i (Finset.mem_insert_self i S))
      (fun _ hC ↦ ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hC) hB

omit [MeasurableSpace Ω] in
private lemma generateFrom_parts_finsetInf_le {ι : Type*} (S : Finset ι)
    (f : ι → Finpartition (Set.univ : Set Ω)) :
    MeasurableSpace.generateFrom ((S.inf f).parts : Set (Set Ω)) ≤
      ⨆ i ∈ S, MeasurableSpace.generateFrom ((f i).parts : Set (Set Ω)) := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.inf_empty, generateFrom_parts_top_eq_bot]
    exact bot_le
  | @insert i S _ ih =>
    rw [Finset.inf_insert, generateFrom_parts_inf_eq_sup, Finset.iSup_insert]
    exact sup_le le_sup_left (ih.trans le_sup_right)

private lemma sum_filter_lt_le_filter_le {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : Fin k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val), a j ≤
      ∑ j ∈ Finset.univ.filter (· ≤ i), a j :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
      have := (Finset.mem_filter.mp hj).2
      simp only [Fin.le_def]
      omega⟩)
    fun j _ _ ↦ ha j

private lemma sum_filter_le_sub_lt {k : ℕ} (a : Fin k → ℝ) (i : Fin k) :
    (∑ j ∈ Finset.univ.filter (· ≤ i), a j) -
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val), a j = a i := by
  have hf : Finset.univ.filter (· ≤ i) =
      insert i (Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.le_def]
    omega
  have hnot : i ∉ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_irrefl, not_false_eq_true]
  rw [hf, Finset.sum_insert hnot]
  ring

private noncomputable def tailBlock {k : ℕ} (T : Ω → Ω) (a : Fin k → ℝ)
    (P : Fin k → Finpartition (Set.univ : Set Ω)) (i : Fin k) (N : ℕ) :
    Finpartition (Set.univ : Set Ω) :=
  ((Finpartition.tailJoin P i).dynamicalRefinement T
    (⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
      if (i : ℕ) = 0 then 0
      else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊)).preimage
    (T^[if (i : ℕ) = 0 then 0
      else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊])

private lemma measurableSet_of_mem_tailBlock {k : ℕ} {T : Ω → Ω} (hT : Measurable T)
    (a : Fin k → ℝ) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ j, ∀ A ∈ (P j).parts, MeasurableSet A) (i : Fin k) (N : ℕ) {A : Set Ω}
    (hA : A ∈ (tailBlock T a P i N).parts) : MeasurableSet A :=
  Finpartition.measurableSet_of_mem_preimage
    (fun _ hB ↦ (Finpartition.tailJoin P i).measurableSet_of_mem_dynamicalRefinement
      (fun _ hC ↦ Finpartition.measurableSet_of_mem_tailJoin hP i hC) hT _ hB)
    (hT.iterate _) hA

private lemma ae_tendsto_tailBlocks_infoFun_div {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    ∀ (m : ℕ), m ≤ k → ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * infoFun μ
        ((Finset.univ.filter (fun i : Fin k ↦ k - m ≤ (i : ℕ))).inf
          fun i : Fin k ↦ tailBlock T a P i N) ω) atTop
      (𝓝 (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ k - m ≤ (i : ℕ)),
        a i * μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have hfilt : Finset.univ.filter (fun i : Fin k ↦ k - 0 ≤ (i : ℕ)) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.sub_zero,
        Finset.notMem_empty, iff_false, not_le]
      exact i.isLt
    simp only [hfilt, Finset.inf_empty, Finset.sum_empty]
    have htop : infoFun μ (⊤ : Finpartition (Set.univ : Set Ω)) =ᵐ[μ] fun _ ↦ 0 := by
      have huniv : (Set.univ : Set Ω) ≠ ⊥ := fun h ↦
        one_ne_zero ((measure_univ (μ := μ)).symm.trans
          (by rw [h, Set.bot_eq_empty, measure_empty]))
      filter_upwards with ω
      rw [infoFun_apply_of_mem μ
        (by rw [Finpartition.parts_top huniv]; exact Finset.mem_singleton_self _)
        (Set.mem_univ ω), probReal_univ, Real.log_one, neg_zero]
    filter_upwards [htop] with ω hω
    simpa only [hω, mul_zero] using tendsto_const_nhds (x := (0 : ℝ))
  | succ m ih =>
    intro hm
    have hm_le : m ≤ k := Nat.le_of_succ_le hm
    let idx : Fin k := ⟨k - (m + 1), by omega⟩
    let S_tail : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ k - m ≤ (i : ℕ))
    let S_new : Finset (Fin k) := Finset.univ.filter (fun i : Fin k ↦ k - (m + 1) ≤ (i : ℕ))
    have hS_eq : S_new = insert idx S_tail := by
      ext i
      simp only [S_new, S_tail, idx, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hidx_notMem : idx ∉ S_tail := by
      simp only [S_tail, idx, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    let c₁ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < idx.val), a j
    let c₂ : ℝ := ∑ j ∈ Finset.univ.filter (· ≤ idx), a j
    have hc₁ : 0 ≤ c₁ := Finset.sum_nonneg fun j _ ↦ ha j
    have hc : c₁ ≤ c₂ := sum_filter_lt_le_filter_le ha idx
    have hc_diff : c₂ - c₁ = a idx := sum_filter_le_sub_lt a idx
    let R (N : ℕ) : Finpartition (Set.univ : Set Ω) := S_tail.inf fun i ↦ tailBlock T a P i N
    have hR_meas (N : ℕ) : ∀ C ∈ (R N).parts, MeasurableSet C :=
      fun _ hC ↦ measurableSet_of_mem_finsetInf
        (fun i _ _ hA ↦ measurableSet_of_mem_tailBlock hT.measurable a hP i N hA) hC
    have hblk_idx (N : ℕ) : tailBlock T a P idx N =
        ((Finpartition.tailJoin P idx).dynamicalRefinement T
          (⌈c₂ * (N : ℝ)⌉₊ - ⌈c₁ * (N : ℝ)⌉₊)).preimage (T^[⌈c₁ * (N : ℝ)⌉₊]) := by
      dsimp only [tailBlock, c₁, c₂]
      by_cases h0 : (idx : ℕ) = 0 <;> simp [h0]
    have hR_future (N : ℕ) (hlt : ⌈c₁ * (N : ℝ)⌉₊ < ⌈c₂ * (N : ℝ)⌉₊) :
        MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω)) ≤
          (⨆ n : ℕ, futureSigma T (Finpartition.tailJoin P idx) n).comap
            (T^[⌈c₂ * (N : ℝ)⌉₊ - 1]) := by
      refine (generateFrom_parts_finsetInf_le S_tail _).trans (iSup₂_le fun i hi ↦ ?_)
      have hi_gt : idx < i := by
        have := (Finset.mem_filter.mp hi).2
        simp only [Fin.lt_def, idx]
        omega
      have hti0 : (i : ℕ) ≠ 0 := by simp only [Fin.lt_def, idx] at hi_gt; omega
      let aᵢ : ℕ :=
        ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊
      let bᵢ : ℕ := ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊
      have haᵢ_ge : ⌈c₂ * (N : ℝ)⌉₊ ≤ aᵢ := Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, by
            have := (Finset.mem_filter.mp hj).2
            simp only [Fin.le_def] at this
            omega⟩)
          fun j _ _ ↦ ha j) (Nat.cast_nonneg N))
      have haᵢ_le_bᵢ : aᵢ ≤ bᵢ := Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right
        (sum_filter_lt_le_filter_le ha i) (Nat.cast_nonneg N))
      have hblk_i : tailBlock T a P i N = (Finset.range (bᵢ - aᵢ)).inf fun r ↦
          (Finpartition.tailJoin P i).preimage (T^[aᵢ + r]) := by
        dsimp only [tailBlock]
        simp only [hti0, ↓reduceIte]
        exact (Finpartition.inf_range_preimage_add_eq_preimage_dynamicalRefinement T
          (Finpartition.tailJoin P i) haᵢ_le_bᵢ).symm
      rw [hblk_i]
      refine (generateFrom_parts_finsetInf_le (Finset.range (bᵢ - aᵢ)) _).trans
        (iSup₂_le fun r hr ↦ ?_)
      rw [generateFrom_parts_preimage_eq_comap]
      have hpos_shift : 0 < aᵢ + r - (⌈c₂ * (N : ℝ)⌉₊ - 1) := by omega
      rw [show aᵢ + r = (aᵢ + r - (⌈c₂ * (N : ℝ)⌉₊ - 1)) + (⌈c₂ * (N : ℝ)⌉₊ - 1) by omega,
        Function.iterate_add, ← MeasurableSpace.comap_comp]
      refine MeasurableSpace.comap_mono ((MeasurableSpace.comap_mono
        (generateFrom_parts_le_of_le (Finpartition.tailJoin_anti P hi_gt.le))).trans
        (le_trans ?_ (le_iSup (futureSigma T (Finpartition.tailJoin P idx))
          (aᵢ + r - (⌈c₂ * (N : ℝ)⌉₊ - 1)))))
      rw [futureSigma_def]
      exact (le_iSup₂ (f := fun j (_ : j ∈ Finset.range (aᵢ + r - (⌈c₂ * (N : ℝ)⌉₊ - 1))) ↦
        (MeasurableSpace.generateFrom ((Finpartition.tailJoin P idx).parts : Set (Set Ω))).comap
          (T^[j + 1])) (aᵢ + r - (⌈c₂ * (N : ℝ)⌉₊ - 1) - 1)
        (Finset.mem_range.mpr (by omega))).trans_eq' (by congr 2; omega)
    have hchain (N : ℕ) : infoFun μ (S_new.inf fun i ↦ tailBlock T a P i N) =ᵐ[μ] fun ω ↦
        infoFun μ (R N) ω +
          condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω)))
            μ (tailBlock T a P idx N) ω := by
      rw [show S_new.inf (fun i ↦ tailBlock T a P i N) = tailBlock T a P idx N ⊓ R N by
        rw [hS_eq, Finset.inf_insert]]
      exact infoFun_inf_ae_eq μ
        (fun _ hA ↦ measurableSet_of_mem_tailBlock hT.measurable a hP idx N hA) (hR_meas N)
    filter_upwards [ih hm_le,
      ae_eventually_condInfoFun_singleBlock_le hT hc₁ hc
        (fun _ hA ↦ Finpartition.measurableSet_of_mem_tailJoin hP idx hA) R hR_meas,
      ae_eventually_condInfoFun_singleBlock_ge hT hc₁ hc
        (fun _ hA ↦ Finpartition.measurableSet_of_mem_tailJoin hP idx hA) R hR_meas hR_future,
      ae_all_iff.mpr hchain] with ω htailω huppω hlowω hchainω
    have hblk_conv : Tendsto (fun N : ℕ ↦
        (1 / (N : ℝ)) * condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
          (tailBlock T a P idx N) ω) atTop
        (𝓝 (a idx * μ[weightedTailCondInfo T μ P idx | MeasurableSpace.invariants T] ω)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (huppω (ε / 2) (half_pos hε))
      obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlowω (ε / 2) (half_pos hε))
      refine ⟨max 1 (max N₁ N₂), fun N hN ↦ ?_⟩
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
      have h1 := hN₁ N (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
      have h2 := hN₂ N (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
      rw [← hblk_idx N, hc_diff] at h1 h2
      rw [weightedTailCondInfo_def, Real.dist_eq, abs_lt]
      have h1' : (1 / (N : ℝ)) *
          condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω)))
            μ (tailBlock T a P idx N) ω ≤ a idx *
            μ[condInfoFun (⨆ n, futureSigma T (Finpartition.tailJoin P idx) n)
              μ (Finpartition.tailJoin P idx) | MeasurableSpace.invariants T] ω + ε / 2 := by
        rw [one_div, inv_mul_le_iff₀ hN_pos]
        nlinarith
      have h2' : a idx * μ[condInfoFun (⨆ n, futureSigma T (Finpartition.tailJoin P idx) n) μ
            (Finpartition.tailJoin P idx) | MeasurableSpace.invariants T] ω - ε / 2 ≤
          (1 / (N : ℝ)) * condInfoFun (MeasurableSpace.generateFrom ((R N).parts : Set (Set Ω))) μ
            (tailBlock T a P idx N) ω := by
        rw [one_div, le_inv_mul_iff₀ hN_pos]
        nlinarith
      constructor <;> linarith
    change Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * infoFun μ (S_new.inf fun i ↦ tailBlock T a P i N) ω)
      atTop (𝓝 (∑ i ∈ S_new, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω))
    rw [hS_eq, Finset.sum_insert hidx_notMem]
    refine (hblk_conv.add htailω).congr fun N ↦ ?_
    have hch := hchainω N
    dsimp only [S_new, S_tail, R] at hch ⊢
    rw [← hS_eq, hch, mul_add, add_comm]

private lemma partitionEntropy_finsetInf_le_sum {ι : Type*} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (S : Finset ι) (f : ι → Finpartition (Set.univ : Set Ω))
    (hf : ∀ i ∈ S, ∀ A ∈ (f i).parts, MeasurableSet A) :
    partitionEntropy μ (S.inf f) ≤ ∑ i ∈ S, partitionEntropy μ (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [partitionEntropy_top]
  | @insert i S hi ihS =>
    rw [Finset.inf_insert, Finset.sum_insert hi]
    have h1 := partitionEntropy_inf_le_add (μ := μ) (P := f i) (R := S.inf f)
      (hf i (Finset.mem_insert_self i S))
      (fun _ hB ↦ measurableSet_of_mem_finsetInf
        (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hB)
    exact h1.trans (add_le_add le_rfl (ihS fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma partitionEntropy_dynamicalRefinement_mul_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ A ∈ Q.parts, MeasurableSet A)
    (q M : ℕ) :
    partitionEntropy μ (Q.dynamicalRefinement T (q * M)) ≤
      (q : ℝ) * partitionEntropy μ (Q.dynamicalRefinement T M) := by
  induction q with
  | zero => simp [Finpartition.dynamicalRefinement_zero, partitionEntropy_top]
  | succ q ihq =>
    rw [Nat.succ_mul, Finpartition.dynamicalRefinement_add]
    have hadd := partitionEntropy_inf_le_add (μ := μ)
      (P := Q.dynamicalRefinement T (q * M))
      (R := (Q.dynamicalRefinement T M).preimage (T^[q * M]))
      (fun _ hA ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable _ hA)
      (fun _ hB ↦ Finpartition.measurableSet_of_mem_preimage
        (fun _ hC ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable _ hC)
        (hT.measurable.iterate (q * M)) hB)
    rw [(hT.iterate (q * M)).partitionEntropy_preimage
      (fun _ hC ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable _ hC)] at hadd
    push_cast
    linarith

private lemma partitionEntropy_dynamicalRefinement_le {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {Q : Finpartition (Set.univ : Set Ω)} (hQ : ∀ A ∈ Q.parts, MeasurableSet A) (M : ℕ) :
    partitionEntropy μ (Q.dynamicalRefinement T M) ≤ (M : ℝ) * partitionEntropy μ Q := by
  simpa only [mul_one, Finpartition.dynamicalRefinement_one] using
    partitionEntropy_dynamicalRefinement_mul_le hT hQ M 1

private lemma tendsto_div_sub_ceil_div {k : ℕ} {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : Fin k) {M : ℕ} (hM : 0 < M) :
    Tendsto (fun N : ℕ ↦
      ((((⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
        if (i : ℕ) = 0 then 0
        else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊) /
        M : ℕ) : ℝ) / (N : ℝ))) atTop (𝓝 (a i / (M : ℝ))) := by
  let c₁ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i.val), a j
  let c₂ : ℝ := ∑ j ∈ Finset.univ.filter (· ≤ i), a j
  have hc₁ : 0 ≤ c₁ := Finset.sum_nonneg fun j _ ↦ ha j
  have hc₂ : 0 ≤ c₂ := Finset.sum_nonneg fun j _ ↦ ha j
  have hc12 : c₁ ≤ c₂ := sum_filter_lt_le_filter_le ha i
  have hc_diff : c₂ - c₁ = a i := sum_filter_le_sub_lt a i
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hceil_diff : Tendsto (fun N : ℕ ↦
      ((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊ : ℕ) : ℝ) /
        (N : ℝ)) atTop (𝓝 (a i)) := by
    rw [← hc_diff]
    refine ((tendsto_natCeil_mul_div hc₂).sub (tendsto_natCeil_mul_div hc₁)).congr'
      ((eventually_ge_atTop 1).mono fun N _ ↦ ?_)
    by_cases hi0 : (i : ℕ) = 0
    · have hc10 : c₁ = 0 := by
        dsimp only [c₁]
        rw [Finset.filter_eq_empty_iff.mpr (fun j _ ↦ by omega), Finset.sum_empty]
      simp [hi0, hc10]
    · simp only [hi0, ↓reduceIte]
      have hle_ceil : ⌈c₁ * (N : ℝ)⌉₊ ≤ ⌈c₂ * (N : ℝ)⌉₊ :=
        Nat.ceil_le_ceil (mul_le_mul_of_nonneg_right hc12 (Nat.cast_nonneg N))
      rw [Nat.cast_sub hle_ceil, sub_div]
  have hlo : Tendsto (fun N : ℕ ↦
      (((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊ : ℕ) : ℝ) /
        (N : ℝ) - (M : ℝ) / (N : ℝ)) / (M : ℝ)) atTop (𝓝 ((a i - 0) / (M : ℝ))) :=
    (hceil_diff.sub ((tendsto_const_nhds (x := (M : ℝ))).div_atTop
      tendsto_natCast_atTop_atTop)).div_const (M : ℝ)
  have hhi : Tendsto (fun N : ℕ ↦
      (((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊ : ℕ) : ℝ) /
        (N : ℝ)) / (M : ℝ)) atTop (𝓝 (a i / (M : ℝ))) :=
    hceil_diff.div_const (M : ℝ)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_le_iff₀ hM_pos, div_mul_eq_mul_div, ← sub_div, div_le_div_iff_of_pos_right hN_pos]
    have hm : (⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) <
        ((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) / M) * M + M := by
      have hdiv := Nat.div_add_mod
        (⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) M
      have hmod := Nat.mod_lt
        (⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) hM
      linarith
    have hm' : ((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊ : ℕ) : ℝ) <
        (((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) / M : ℕ) : ℝ) *
          (M : ℝ) + (M : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [div_div, div_le_div_iff₀ hN_pos (mul_pos hN_pos hM_pos)]
    have hm' : (((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊) / M : ℕ) :
        ℝ) * (M : ℝ) ≤
        ((⌈c₂ * (N : ℝ)⌉₊ - if (i : ℕ) = 0 then 0 else ⌈c₁ * (N : ℝ)⌉₊ : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self _ M
    nlinarith

end WeightedSMBProof

section WeightedSMBMain

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Weighted Shannon–McMillan–Breiman theorem (Feng–Huang)**:
For a probability-preserving transformation $T : \Omega \to \Omega$, nonnegative weights
$a_0, \dots, a_{k-1} \ge 0$, and finite measurable partitions $P_0, \dots, P_{k-1}$ of $\Omega$,
$$\frac{1}{N} I_\mu\bigl(\mathrm{weightedDynJoin}\, T\, a\, P\, N\bigr)(\omega)
\xrightarrow{N \to \infty} \sum_{i=0}^{k-1} a_i \mu\bigl[F_i \mid \mathcal{I}_T\bigr](\omega)
\qquad \text{for }\mu\text{-a.e. }\omega,$$
where $F_i = \mathrm{weightedTailCondInfo}\, T\, \mu\, P\, i$ is the limiting conditional
information of the tail join $\bigvee_{j \ge i} P_j$. -/
theorem MeasurePreserving.ae_tendsto_infoFun_weightedDynJoin_div {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {k : ℕ}
    {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω) atTop
      (𝓝 (∑ i : Fin k, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω)) := by
  have hall := ae_tendsto_tailBlocks_infoFun_div hT ha hP k le_rfl
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ k - k ≤ (i : ℕ)) = Finset.univ := by
    ext i; simp
  rw [hfilt] at hall
  filter_upwards [hall] with ω hω
  refine hω.congr fun N ↦ ?_
  rw [Finpartition.weightedDynJoin_eq_inf_tailJoin_interval T ha P N]
  rfl

/-- **Ergodic weighted Shannon–McMillan–Breiman theorem**: under an ergodic transformation $T$,
the normalized weighted information converges $\mu$-almost everywhere to the constant
$\sum_{i=0}^{k-1} a_i h_\mu(T, \mathrm{tailJoin}\, P\, i)$. -/
theorem _root_.Ergodic.ae_tendsto_infoFun_weightedDynJoin_div {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ) {k : ℕ} {a : Fin k → ℝ}
    (ha : ∀ i, 0 ≤ a i) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω) atTop
      (𝓝 (∑ i : Fin k, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) := by
  have hce_eq : ∀ i : Fin k, μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] =ᵐ[μ]
      fun _ ↦ dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i) := fun i ↦ by
    have hf := integrable_weightedTailCondInfo (μ := μ) hT.measurable hP i
    have hconst : ∀ᵐ ω ∂μ, μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω =
        ∫ y, weightedTailCondInfo T μ P i y ∂μ := by
      have hce_avg := hT.ae_tendsto_birkhoffAverage_integral hf
      filter_upwards [hT.toMeasurePreserving.ae_tendsto_birkhoffAverage_condExp hf, hce_avg]
        with ω h1 h2
      exact tendsto_nhds_unique h1 h2
    filter_upwards [hconst] with ω hω
    rwa [integral_weightedTailCondInfo_eq_dynamicalPartitionEntropy
      hT.toMeasurePreserving hP i] at hω
  filter_upwards [hT.toMeasurePreserving.ae_tendsto_infoFun_weightedDynJoin_div ha hP,
    ae_all_iff.mpr hce_eq] with ω hω hceω
  simpa only [fun i ↦ hceω i] using hω

/-- **Weighted partition entropy convergence**: for any probability-preserving transformation $T$,
nonnegative weights $a_i \ge 0$, and finite measurable partitions $P_i$,
$$\frac{1}{N} H_\mu\bigl(\mathrm{weightedDynJoin}\, T\, a\, P\, N\bigr) \xrightarrow{N \to \infty}
\sum_{i=0}^{k-1} a_i h_\mu\bigl(T, \bigvee_{j \ge i} P_j\bigr).$$ -/
theorem MeasurePreserving.tendsto_partitionEntropy_weightedDynJoin_div {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {k : ℕ}
    {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) {P : Fin k → Finpartition (Set.univ : Set Ω)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) * partitionEntropy μ (Finpartition.weightedDynJoin T a P N)) atTop
      (𝓝 (∑ i : Fin k, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) := by
  let L : ℝ := ∑ i : Fin k, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i)
  let hfun (N : ℕ) : ℝ := (1 / (N : ℝ)) * partitionEntropy μ (Finpartition.weightedDynJoin T a P N)
  have hmeas_W (N : ℕ) : ∀ A ∈ (Finpartition.weightedDynJoin T a P N).parts, MeasurableSet A :=
    fun _ hA ↦ Finpartition.measurableSet_of_mem_weightedDynJoin hT.measurable a hP N hA
  -- Step 1: Uniform lower and upper bounds on `hfun N`.
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop hfun :=
    ⟨0, eventually_atTop.mpr ⟨0, fun N _ ↦ mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
      (partitionEntropy_nonneg _)⟩⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop hfun := by
    have hcrude (N : ℕ) : partitionEntropy μ (Finpartition.weightedDynJoin T a P N) ≤
        ∑ i : Fin k, (⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ : ℝ) *
          partitionEntropy μ (P i) := by
      rw [Finpartition.weightedDynJoin_def]
      refine (partitionEntropy_finsetInf_le_sum Finset.univ _ fun i _ _ hC ↦
        (P i).measurableSet_of_mem_dynamicalRefinement (hP i) hT.measurable _ hC).trans ?_
      exact Finset.sum_le_sum fun i _ ↦
        partitionEntropy_dynamicalRefinement_le hT (hP i) _
    let B : ℝ := ∑ i : Fin k, ((∑ j ∈ Finset.univ.filter (· ≤ i), a j) + 1) *
      partitionEntropy μ (P i)
    refine ⟨B, (eventually_ge_atTop 1).mono fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    dsimp only [hfun]
    refine (mul_le_mul_of_nonneg_left (hcrude N) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hs_nn : 0 ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), a j := Finset.sum_nonneg fun j _ ↦ ha j
    have hceil : (1 / (N : ℝ)) * (⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ : ℝ) ≤
        (∑ j ∈ Finset.univ.filter (· ≤ i), a j) + 1 := by
      rw [one_div, inv_mul_le_iff₀ hN_pos, mul_add, mul_one]
      have hlt := (Nat.ceil_lt_add_one (mul_nonneg hs_nn hN_pos.le)).le
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hceil (partitionEntropy_nonneg (P i))
  -- Step 2: Lower bound `L ≤ liminf hfun atTop` via Fatou's lemma and part (i).
  have hliminf : L ≤ liminf hfun atTop := by
    have hfatou : ∫⁻ ω, liminf (fun N : ℕ ↦ ENNReal.ofReal
        ((1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω)) atTop ∂μ ≤
        liminf (fun N : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
          ((1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω) ∂μ) atTop :=
      lintegral_liminf_le fun N ↦ ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_infoFun μ (hmeas_W N)))
    have hL_ae : (fun ω ↦ ENNReal.ofReal (∑ i : Fin k, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω)) =ᵐ[μ]
        (fun ω ↦ liminf (fun N : ℕ ↦ ENNReal.ofReal
          ((1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω)) atTop) := by
      filter_upwards [hT.ae_tendsto_infoFun_weightedDynJoin_div ha hP] with ω hω
      exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
    have hL_int : Integrable (fun ω ↦ ∑ i : Fin k, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω) μ :=
      integrable_finsetSum Finset.univ fun i _ ↦
        (integrable_condExp (m := MeasurableSpace.invariants T) (μ := μ)
          (f := weightedTailCondInfo T μ P i)).const_mul (a i)
    have hL_nn : 0 ≤ᵐ[μ] fun ω ↦ ∑ i : Fin k, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω := by
      have hce_nn (i : Fin k) : 0 ≤ᵐ[μ]
          μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] :=
        condExp_nonneg (Eventually.of_forall (weightedTailCondInfo_nonneg T μ P i))
      filter_upwards [ae_all_iff.mpr hce_nn] with ω hω
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i) (hω i)
    have hL_eq : ∫⁻ ω, ENNReal.ofReal (∑ i : Fin k, a i *
        μ[weightedTailCondInfo T μ P i | MeasurableSpace.invariants T] ω) ∂μ =
        ENNReal.ofReal L := by
      rw [← ofReal_integral_eq_lintegral_ofReal hL_int hL_nn,
        integral_finsetSum Finset.univ fun i _ ↦
          (integrable_condExp (m := MeasurableSpace.invariants T) (μ := μ)
            (f := weightedTailCondInfo T μ P i)).const_mul (a i)]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, integral_condExp (MeasurableSpace.invariants_le T),
        integral_weightedTailCondInfo_eq_dynamicalPartitionEntropy hT hP i]
    have hN_eq (N : ℕ) : ∫⁻ ω, ENNReal.ofReal
        ((1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω) ∂μ =
        ENNReal.ofReal (hfun N) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_infoFun μ (hmeas_W N)).const_mul _)
        (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (infoFun_nonneg μ _ _))]
      dsimp only [hfun]; rw [integral_const_mul, integral_infoFun_eq_partitionEntropy μ (hmeas_W N)]
    rw [← lintegral_congr_ae hL_ae, hL_eq] at hfatou
    simp_rw [hN_eq] at hfatou
    have h_ev : ∀ c < L, ∀ᶠ N : ℕ in atTop, c < hfun N := fun c hc ↦ by
      rcases lt_or_ge c 0 with hc_neg | hc_nn
      · exact Eventually.of_forall fun N ↦ hc_neg.trans_le
          (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N)) (partitionEntropy_nonneg _))
      · by_contra hnot
        rw [Filter.not_eventually] at hnot
        have hfreq : ∃ᶠ N : ℕ in atTop, hfun N ≤ c := hnot.mono fun _ h ↦ not_lt.mp h
        have hlim_le : liminf (fun N ↦ ENNReal.ofReal (hfun N)) atTop ≤ ENNReal.ofReal c :=
          liminf_le_of_frequently_le (hfreq.mono fun N hN ↦ ENNReal.ofReal_le_ofReal hN)
            ⟨0, Eventually.of_forall fun _ ↦ bot_le⟩
        have hc' : ENNReal.ofReal c < ENNReal.ofReal L :=
          (ENNReal.ofReal_lt_ofReal_iff (hc_nn.trans_lt hc)).mpr hc
        exact hc'.not_ge (hfatou.trans hlim_le)
    refine le_of_forall_lt fun c hc ↦ ?_
    have hmid_lt : (c + L) / 2 < L := by linarith
    exact (by linarith : c < (c + L) / 2).trans_le (le_liminf_of_le hbdd_above.isCoboundedUnder_ge
      ((h_ev _ hmid_lt).mono fun _ h ↦ h.le))
  -- Step 3: Upper bound `limsup hfun atTop ≤ L` via fixed-$M$ block subadditivity.
  have hlimsup : limsup hfun atTop ≤ L := by
    have hM_bound : ∀ M : ℕ, 0 < M → limsup hfun atTop ≤
        ∑ i : Fin k, a i * ((1 / (M : ℝ)) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M)) := by
      intro M hM
      have hblock_le (i : Fin k) (N : ℕ) :
          partitionEntropy μ (tailBlock T a P i N) ≤
            ((((⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
              if (i : ℕ) = 0 then 0
              else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) *
                (N : ℝ)⌉₊) / M : ℕ) : ℝ) *
              partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M) +
              (M : ℝ) * partitionEntropy μ (Finpartition.tailJoin P i)) := by
        have hQi : ∀ A ∈ (Finpartition.tailJoin P i).parts, MeasurableSet A :=
          fun _ hA ↦ Finpartition.measurableSet_of_mem_tailJoin hP i hA
        dsimp only [tailBlock]
        rw [(hT.iterate _).partitionEntropy_preimage
          (fun _ hA ↦ (Finpartition.tailJoin P i).measurableSet_of_mem_dynamicalRefinement hQi
            hT.measurable _ hA)]
        let n := ⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
          if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) * (N : ℝ)⌉₊
        have h1 : partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T n) ≤
            partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T ((n / M) * M)) +
            partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T (n % M)) := by
          conv_lhs => rw [show n = (n / M) * M + n % M from
            (Nat.div_add_mod n M).symm.trans (by rw [mul_comm]),
            Finpartition.dynamicalRefinement_add]
          have hadd := partitionEntropy_inf_le_add (μ := μ)
            (P := (Finpartition.tailJoin P i).dynamicalRefinement T ((n / M) * M))
            (R := ((Finpartition.tailJoin P i).dynamicalRefinement T (n % M)).preimage
              (T^[(n / M) * M]))
            (fun _ hA ↦ (Finpartition.tailJoin P i).measurableSet_of_mem_dynamicalRefinement hQi
              hT.measurable _ hA)
            (fun _ hB ↦ Finpartition.measurableSet_of_mem_preimage
              (fun _ hC ↦ (Finpartition.tailJoin P i).measurableSet_of_mem_dynamicalRefinement hQi
                hT.measurable _ hC) (hT.measurable.iterate ((n / M) * M)) hB)
          rwa [(hT.iterate ((n / M) * M)).partitionEntropy_preimage
            (fun _ hC ↦ (Finpartition.tailJoin P i).measurableSet_of_mem_dynamicalRefinement hQi
              hT.measurable _ hC)] at hadd
        have hqM := partitionEntropy_dynamicalRefinement_mul_le hT hQi (n / M) M
        have hrM := partitionEntropy_dynamicalRefinement_le hT hQi (n % M)
        have hmod : ((n % M : ℕ) : ℝ) * partitionEntropy μ (Finpartition.tailJoin P i) ≤
            (M : ℝ) * partitionEntropy μ (Finpartition.tailJoin P i) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.mod_lt n hM).le)
            (partitionEntropy_nonneg _)
        linarith
      let g (i : Fin k) (N : ℕ) : ℝ := (1 / (N : ℝ)) *
        ((((⌈(∑ j ∈ Finset.univ.filter (· ≤ i), a j) * (N : ℝ)⌉₊ -
          if (i : ℕ) = 0 then 0
          else ⌈(∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ (j : ℕ) < i), a j) *
            (N : ℝ)⌉₊) / M : ℕ) : ℝ) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M) +
          (M : ℝ) * partitionEntropy μ (Finpartition.tailJoin P i))
      have hjoin_le (N : ℕ) : hfun N ≤ ∑ i : Fin k, g i N := by
        dsimp only [hfun, g]
        rw [Finpartition.weightedDynJoin_eq_inf_tailJoin_interval T ha P N, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (partitionEntropy_finsetInf_le_sum Finset.univ _ fun i _ _ hA ↦
          measurableSet_of_mem_tailBlock hT.measurable a hP i N hA).trans
          (Finset.sum_le_sum fun i _ ↦ hblock_le i N)
      have hrhs_tend : Tendsto (fun N : ℕ ↦ ∑ i : Fin k, g i N) atTop
          (𝓝 (∑ i : Fin k, a i * ((1 / (M : ℝ)) *
            partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M)))) := by
        classical
        let ℓ (i : Fin k) : ℝ := a i * ((1 / (M : ℝ)) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M))
        suffices hpt : ∀ i : Fin k, Tendsto (g i) atTop (𝓝 (ℓ i)) by
          have hsum : ∀ S : Finset (Fin k),
              Tendsto (fun N ↦ ∑ i ∈ S, g i N) atTop (𝓝 (∑ i ∈ S, ℓ i)) :=
            fun S ↦ Finset.induction_on S (by simp)
              fun i S hi ihS ↦ by simpa only [Finset.sum_insert hi] using (hpt i).add ihS
          exact hsum Finset.univ
        intro i
        have hterm := ((tendsto_div_sub_ceil_div ha i hM).mul_const
            (partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M))).add
          ((tendsto_const_nhds
            (x := (M : ℝ) * partitionEntropy μ (Finpartition.tailJoin P i))).div_atTop
            tendsto_natCast_atTop_atTop)
        rw [add_zero] at hterm
        rw [show ℓ i = (a i / (M : ℝ)) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M) from by
            dsimp only [ℓ]; ring]
        refine hterm.congr fun N ↦ ?_
        dsimp only [g]
        ring
      exact (limsup_le_limsup (Eventually.of_forall hjoin_le) hbdd_below.isCoboundedUnder_le
        hrhs_tend.isBoundedUnder_le).trans_eq hrhs_tend.limsup_eq
    have hlim_M : Tendsto (fun M : ℕ ↦ ∑ i : Fin k, a i * ((1 / (M : ℝ)) *
        partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M))) atTop (𝓝 L) := by
      have hpt (i : Fin k) : Tendsto (fun M : ℕ ↦ a i * ((1 / (M : ℝ)) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M))) atTop
          (𝓝 (a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) := by
        refine tendsto_const_nhds.mul ?_
        have hsub := hT.tendsto_partitionEntropy_div
          (fun _ hA ↦ Finpartition.measurableSet_of_mem_tailJoin hP i hA)
        exact hsub.congr fun M ↦ by simp [div_eq_inv_mul, mul_comm]
      have hsum : ∀ S : Finset (Fin k), Tendsto (fun M : ℕ ↦ ∑ i ∈ S, a i * ((1 / (M : ℝ)) *
          partitionEntropy μ ((Finpartition.tailJoin P i).dynamicalRefinement T M))) atTop
          (𝓝 (∑ i ∈ S, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) :=
        fun S ↦ Finset.induction_on S (by simp)
          fun i S hi ihS ↦ by simpa only [Finset.sum_insert hi] using (hpt i).add ihS
      exact hsum Finset.univ
    exact ge_of_tendsto hlim_M ((eventually_ge_atTop (1 : ℕ)).mono fun (M : ℕ) hM ↦
      hM_bound M hM)
  -- Step 4: Conclude convergence from `L ≤ liminf ≤ limsup ≤ L`.
  exact tendsto_of_le_liminf_of_limsup_le hliminf hlimsup hbdd_above hbdd_below

/-- **Concrete nontrivial witness for `ae_tendsto_infoFun_weightedDynJoin_div`**:
on the fair Bernoulli shift `(ℕ → Bool)` with `Measure.infinitePi`, two weights `(1/2, 1/2)`,
and coordinate-zero cylinder partitions, the normalized weighted information converges almost
surely to a strictly positive limit. -/
theorem exists_nontrivial_weightedDynJoin_pos :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (T : Ω → Ω) (_ : MeasurePreserving T μ μ) (k : ℕ)
      (a : Fin k → ℝ) (_ : ∀ i, 0 ≤ a i) (P : Fin k → Finpartition (Set.univ : Set Ω))
      (_ : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A),
      0 < ∑ i : Fin k, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i) ∧
        ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦
          (1 / (N : ℝ)) * infoFun μ (Finpartition.weightedDynJoin T a P N) ω) atTop
          (𝓝 (∑ i : Fin k, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i))) := by
  let Ω := ℕ → Bool
  let μ : Measure Ω :=
    Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set Bool)
  let T : Ω → Ω := TauCeti.Probability.shift Bool
  have hT : MeasurePreserving T μ μ := measurePreserving_shift_infinitePi _
  let P₀ : Finpartition (Set.univ : Set Ω) := Finpartition.ofFibers fun ω : Ω ↦ ω 0
  have hP₀ : ∀ A ∈ P₀.parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply 0)
  let a : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have ha : ∀ i : Fin 2, 0 ≤ a i := fun _ ↦ by positivity
  let P : Fin 2 → Finpartition (Set.univ : Set Ω) := fun _ ↦ P₀
  have hP : ∀ i A, A ∈ (P i).parts → MeasurableSet A := fun _ ↦ hP₀
  have htail_eq (i : Fin 2) : Finpartition.tailJoin P i = P₀ := by
    rw [Finpartition.tailJoin_def]
    exact le_antisymm (Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))
      (Finset.le_inf fun _ _ ↦ le_rfl)
  have hpos_ent : 0 < dynamicalPartitionEntropy T μ P₀ := by
    have hgen : MeasurableSpace.pi =
        MeasurableSpace.generateFrom (⋃ j : ℕ, ((P₀.preimage (T^[j])).parts : Set (Set Ω))) := by
      have hPj (j : ℕ) : P₀.preimage (T^[j]) = Finpartition.ofFibers fun ω : Ω ↦ ω j := by
        have hs (x : Ω) : (T^[j] x) 0 = x j := by
          change (TauCeti.Probability.shift Bool)^[j] x 0 = x j; simp
        ext B; simp only [Finpartition.mem_parts_preimage_iff, Finpartition.mem_ofFibers_parts, P₀]
        refine ⟨?_, fun ⟨ω, hω⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨ω, hω ▸ rfl⟩,
          _, ⟨T^[j] ω, rfl⟩, ?_⟩⟩
        · rintro ⟨hB, -, ⟨ω, rfl⟩, rfl⟩
          obtain ⟨η, hη⟩ := Set.ne_empty_iff_nonempty.mp hB
          exact ⟨η, by
            ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff] at hη ⊢
            rw [hs η] at hη; rw [hη, hs z]⟩
        · ext η; simp only [Set.mem_preimage, Set.mem_singleton_iff, hs η, hs ω]
          rw [← hω]; rfl
      refine le_antisymm (iSup_le fun j E ⟨S, _, hS⟩ ↦ ?_)
        (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
      · rw [← hS, show (fun ω : Ω ↦ ω j) ⁻¹' S = ⋃ a ∈ S, (fun ω : Ω ↦ ω j) ⁻¹' {a} by ext; simp]
        refine (Set.toFinite S).measurableSet_biUnion fun a _ ↦
          MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
        rw [hPj j, Finset.mem_coe, Finpartition.mem_ofFibers_parts]; exact ⟨fun _ ↦ a, rfl⟩
      · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
        exact Finpartition.measurableSet_of_mem_ofFibers (measurable_pi_apply j) (hPj j ▸ hj)
    have hks : ENNReal.ofReal (dynamicalPartitionEntropy T μ P₀) = kolmogorovSinaiEntropy T μ :=
      (hT.kolmogorovSinaiEntropy_eq_of_generateFrom_eq hgen).symm
    have h1 := kolmogorovSinaiEntropy_shift_bool_uniform_pos
    rw [← hks, ENNReal.ofReal_pos] at h1
    exact h1
  have hsum_pos :
      0 < ∑ i : Fin 2, a i * dynamicalPartitionEntropy T μ (Finpartition.tailJoin P i) := by
    simp only [htail_eq, a, Fin.sum_univ_two]
    linarith
  have hconv := (Measure.ergodic_shift_infinitePi_const
    (ProbabilityTheory.uniformOn
      (Set.univ : Set Bool))).ae_tendsto_infoFun_weightedDynJoin_div ha hP
  exact ⟨Ω, inferInstance, ⟨fun _ ↦ false, fun _ ↦ true, fun h ↦
    Bool.false_ne_true (congrFun h 0)⟩, μ, inferInstance, T, hT, 2, a, ha, P, hP, hsum_pos, hconv⟩

end WeightedSMBMain

end MeasureTheory
