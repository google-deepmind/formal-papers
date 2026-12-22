/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.HarrisErgodic

import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.NumberTheory.FrobeniusNumber
import TauCeti.Probability.MarkovChain.Recurrence

/-!
# General-State-Space Nummelin–Orey Total-Variation Convergence Without Explicit Small Sets

Jain–Jamison / Nummelin $m$-step minorized small-set existence on countably generated measurable
spaces, semigroup saturation from general-state-space aperiodicity `Kernel.IsAperiodicGeneral`,
power Harris recurrence, and the full general-state-space Nummelin–Orey total-variation convergence
theorem without assuming an explicit 1-step small set or `0 < ν C`
(Nummelin 1984; Tierney 1994; Robert–Casella 2004).

## Main declarations

* `exists_smallSet_pow_of_isIrreducible`: Jain–Jamison / Nummelin $m$-step small-set existence on a
  countably generated measurable space under `Kernel.IsIrreducible π κ`, yielding `1 ≤ M`,
  measurable `C` (`0 < π C`), `0 < δ ≤ 1`, and probability measure `ν` (`ν C = 1`) with
  `IsSmallSetDoeblinMinorized (κ ^ M) C δ ν`.
* `exists_eventually_smallSet_pow_of_isAperiodicGeneral`: under `κ.Invariant π`,
  `Kernel.IsIrreducible π κ`, and `κ.IsAperiodicGeneral`, every sufficiently large power `n ≥ L`
  satisfies `IsSmallSetDoeblinMinorized (κ ^ n) C δ ν` for a common `(C, ν)` (`ν C = 1`) and
  `Kernel.IsIrreducible π (κ ^ L)`.
* `Kernel.IsHarrisRecurrent.pow_of_isIrreducible`: `κ.IsHarrisRecurrent π` and `κ.Invariant π`
  descend to `(κ ^ L).IsHarrisRecurrent π` whenever `1 ≤ L` and `Kernel.IsIrreducible π (κ ^ L)`.
* `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp`, `Kernel.IsHarrisRecurrent.tendsto_tvDist_pow`:
  general-state-space Nummelin–Orey total-variation convergence from arbitrary initial probability
  measures `μ` and points `x` assuming only `CountablyGenerated E`, `IsHarrisRecurrent`,
  `Invariant`, and `IsAperiodicGeneral`.
* `exists_fin3_zero_diag_harris_aperiodic_not_oneStep_smallSet_pos`: `[Nontrivial (Fin 3)]`
  zero-diagonal witness that is Harris recurrent, invariant, aperiodic, and TV-convergent yet admits
  no 1-step minorized small set with `0 < ν C`.

## References

* Heiko Gimperlein, Michael Oberguggenberger, *A pedestrian's approach to Bayesian methods for
  inverse problems*, arXiv:2610.18468 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter TauCeti TauCeti.Probability
open scoped symmDiff ENNReal BigOperators Topology

namespace ProbabilityTheory

/-! ### 1. Three-Factor Measurable Box Algebra and Measure Approximation -/

section BoxApprox

private def IsBoxUnion {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (R : Set ((α × β) × γ)) : Prop :=
  ∃ (n : ℕ) (A : Fin n → Set α) (B : Fin n → Set β) (C : Fin n → Set γ),
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ MeasurableSet (C i)) ∧
    Pairwise (fun i j ↦ Disjoint ((A i ×ˢ B i) ×ˢ C i) ((A j ×ˢ B j) ×ˢ C j)) ∧
    R = ⋃ i, (A i ×ˢ B i) ×ˢ C i

private lemma isBoxUnion_box {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {A : Set α} {B : Set β} {C : Set γ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) :
    IsBoxUnion ((A ×ˢ B) ×ˢ C) :=
  ⟨1, fun _ ↦ A, fun _ ↦ B, fun _ ↦ C, fun _ ↦ ⟨hA, hB, hC⟩,
    fun i j h ↦ absurd (Subsingleton.elim i j) h, by ext; simp⟩

private lemma isBoxUnion_inter {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {R₁ R₂ : Set ((α × β) × γ)}
    (h₁ : IsBoxUnion R₁) (h₂ : IsBoxUnion R₂) : IsBoxUnion (R₁ ∩ R₂) := by
  obtain ⟨m, A₁, B₁, C₁, hm₁, hd₁, rfl⟩ := h₁; obtain ⟨n, A₂, B₂, C₂, hm₂, hd₂, rfl⟩ := h₂
  refine ⟨m * n, fun k ↦ A₁ (finProdFinEquiv.symm k).1 ∩ A₂ (finProdFinEquiv.symm k).2,
    fun k ↦ B₁ (finProdFinEquiv.symm k).1 ∩ B₂ (finProdFinEquiv.symm k).2,
    fun k ↦ C₁ (finProdFinEquiv.symm k).1 ∩ C₂ (finProdFinEquiv.symm k).2,
    fun k ↦ ⟨(hm₁ _).1.inter (hm₂ _).1, (hm₁ _).2.1.inter (hm₂ _).2.1,
      (hm₁ _).2.2.inter (hm₂ _).2.2⟩,
    fun k₁ k₂ hne ↦ Set.disjoint_left.mpr fun ⟨⟨x, y⟩, z⟩ h₁' h₂' ↦ ?_, ?_⟩
  · have hp : finProdFinEquiv.symm k₁ ≠ finProdFinEquiv.symm k₂ :=
      fun h ↦ hne (finProdFinEquiv.symm.injective h)
    simp only [mem_prod, mem_inter_iff] at h₁' h₂'
    rcases ne_or_eq (finProdFinEquiv.symm k₁).1 (finProdFinEquiv.symm k₂).1 with h | h
    · exact Set.disjoint_left.mp (hd₁ h)
        (show ((x, y), z) ∈ _ from ⟨⟨h₁'.1.1.1, h₁'.1.2.1⟩, h₁'.2.1⟩)
        ⟨⟨h₂'.1.1.1, h₂'.1.2.1⟩, h₂'.2.1⟩
    · exact Set.disjoint_left.mp (hd₂ fun h' ↦ hp (Prod.ext h h'))
        (show ((x, y), z) ∈ _ from ⟨⟨h₁'.1.1.2, h₁'.1.2.2⟩, h₁'.2.2⟩)
        ⟨⟨h₂'.1.1.2, h₂'.1.2.2⟩, h₂'.2.2⟩
  · ext ⟨⟨x, y⟩, z⟩; simp only [mem_inter_iff, mem_iUnion, mem_prod]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨finProdFinEquiv (i, j), by simp [hi, hj]⟩,
      fun ⟨k, hk⟩ ↦ ⟨⟨(finProdFinEquiv.symm k).1, ⟨⟨hk.1.1.1, hk.1.2.1⟩, hk.2.1⟩⟩,
        ⟨(finProdFinEquiv.symm k).2, ⟨⟨hk.1.1.2, hk.1.2.2⟩, hk.2.2⟩⟩⟩⟩

private lemma isBoxUnion_compl {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {R : Set ((α × β) × γ)} (hR : IsBoxUnion R) : IsBoxUnion Rᶜ := by
  have hbox {A : Set α} {B : Set β} {C : Set γ} (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hC : MeasurableSet C) : IsBoxUnion (((A ×ˢ B) ×ˢ C)ᶜ) := by
    let A' : Fin 3 → Set α := ![Aᶜ, A, A]; let B' : Fin 3 → Set β := ![univ, Bᶜ, B]
    let C' : Fin 3 → Set γ := ![univ, univ, Cᶜ]
    refine ⟨3, A', B', C', fun i ↦ by
        fin_cases i <;> simp [A', B', C', hA, hB, hA.compl, hB.compl, hC.compl],
      fun i j hne ↦ by fin_cases i <;> fin_cases j <;> simp_all [Set.disjoint_left, A', B', C'], ?_⟩
    ext ⟨⟨x, y⟩, z⟩; simp only [mem_compl_iff, mem_prod, mem_iUnion, not_and]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp_all [A', B', C']⟩
    by_cases hx : x ∈ A
    · by_cases hy : y ∈ B
      · exact ⟨2, by simp [A', B', C', hx, hy, h ⟨hx, hy⟩]⟩
      · exact ⟨1, by simp [A', B', C', hx, hy]⟩
    · exact ⟨0, by simp [A', B', C', hx]⟩
  obtain ⟨n, A, B, C, hm, _, rfl⟩ := hR; rw [compl_iUnion]
  let rec aux : ∀ (m : ℕ) (f : Fin m → Set ((α × β) × γ)),
      (∀ i, IsBoxUnion (f i)) → IsBoxUnion (⋂ i, f i)
    | 0, _, _ => by
      simpa using isBoxUnion_box MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    | m + 1, f, hf => by
      rw [show (⋂ i : Fin (m + 1), f i) = f 0 ∩ ⋂ i : Fin m, f i.succ by
        ext x; simp [Fin.forall_fin_succ]]
      exact isBoxUnion_inter (hf 0) (aux m (fun i ↦ f i.succ) fun i ↦ hf i.succ)
  exact aux n _ fun i ↦ hbox (hm i).1 (hm i).2.1 (hm i).2.2

private lemma isSetRing_isBoxUnion (α β γ : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] : IsSetRing {R : Set ((α × β) × γ) | IsBoxUnion R} where
  empty_mem := ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, by simp⟩
  union_mem {h₁ h₂} hh₁ hh₂ := by
    change IsBoxUnion (h₁ ∪ h₂)
    rw [show h₁ ∪ h₂ = (h₁ᶜ ∩ h₂ᶜ)ᶜ by ext; simp [or_iff_not_and_not]]
    exact isBoxUnion_compl (isBoxUnion_inter (isBoxUnion_compl hh₁) (isBoxUnion_compl hh₂))
  sdiff_mem {_ _} hh₁ hh₂ := isBoxUnion_inter hh₁ (isBoxUnion_compl hh₂)

private lemma exists_isBoxUnion_symmDiff_lt {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure ((α × β) × γ)) [IsFiniteMeasure μ]
    {W : Set ((α × β) × γ)} (hW : MeasurableSet W) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (n : ℕ) (A : Fin n → Set α) (B : Fin n → Set β) (C : Fin n → Set γ),
      (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ MeasurableSet (C i)) ∧
      Pairwise (fun i j ↦ Disjoint ((A i ×ˢ B i) ×ˢ C i) ((A j ×ˢ B j) ×ˢ C j)) ∧
      μ ((⋃ i, (A i ×ˢ B i) ×ˢ C i) ∆ W) < ε := by
  let S₀ : Set (Set ((α × β) × γ)) := {R | IsBoxUnion R}
  let m₀ : MeasurableSpace ((α × β) × γ) := inferInstance
  let mBox : MeasurableSpace ((α × β) × γ) := MeasurableSpace.generateFrom S₀
  have hgen1 : mBox ≤ m₀ := MeasurableSpace.generateFrom_le fun _ ⟨_, _, _, _, hm, _, hR⟩ ↦
    hR ▸ MeasurableSet.iUnion fun i ↦ ((hm i).1.prod (hm i).2.1).prod (hm i).2.2
  have hgen2 : m₀ ≤ mBox := by
    change Prod.instMeasurableSpace ≤ mBox
    rw [← generateFrom_prod]; refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨U, hU, V, hV, rfl⟩
    have huniv : MeasurableSet[mBox] ((univ : Set (α × β)) ×ˢ V) :=
      MeasurableSpace.measurableSet_generateFrom (s := S₀)
        (by rw [← univ_prod_univ]; exact isBoxUnion_box MeasurableSet.univ MeasurableSet.univ hV)
    let m₁ : MeasurableSpace (α × β) :=
      { MeasurableSet' := fun T ↦ MeasurableSet[mBox] (T ×ˢ V)
        measurableSet_empty := by simp
        measurableSet_compl := fun T hT ↦ by
          rw [show Tᶜ ×ˢ V = (univ ×ˢ V) \ (T ×ˢ V) by ext ⟨p, z⟩; simp; tauto]
          exact huniv.diff hT
        measurableSet_iUnion := fun f hf ↦ by
          rw [iUnion_prod_const]; exact MeasurableSet.iUnion (m := mBox) hf }
    have hle : (Prod.instMeasurableSpace : MeasurableSpace (α × β)) ≤ m₁ := by
      rw [← generateFrom_prod]; refine MeasurableSpace.generateFrom_le ?_
      rintro T ⟨A, hA, B, hB, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom (s := S₀) (isBoxUnion_box hA hB hV)
    exact hle U (by exact hU)
  obtain ⟨R, ⟨n, A, B, C, hm, hd, hR⟩, hlt⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (mα := m₀) (μ := μ)
      (isSetRing_isBoxUnion α β γ) ⟨{univ}, countable_singleton _, singleton_subset_iff.mpr (by
        rw [← univ_prod_univ, ← univ_prod_univ]
        exact isBoxUnion_box MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ), by simp⟩
      (le_antisymm hgen1 hgen2).symm hW hε
  exact ⟨n, A, B, C, hm, hd, hR ▸ hlt⟩

end BoxApprox

/-! ### 2. Jain–Jamison / Nummelin $m$-Step Small-Set Existence -/

section JainJamison

private def invSucc (k : ℕ) : ℝ≥0∞ := ((k + 1 : ℕ) : ℝ≥0∞)⁻¹

private lemma invSucc_pos (k : ℕ) : 0 < invSucc k := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)

private lemma invSucc_ne_top (k : ℕ) : invSucc k ≠ ⊤ := ENNReal.inv_lt_top.mpr (by positivity) |>.ne

private lemma exists_invSucc_le {a : ℝ≥0∞} (ha : 0 < a) : ∃ k : ℕ, invSucc k ≤ a := by
  by_cases htop : a = ⊤
  · exact ⟨0, htop ▸ le_top⟩
  · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos ha.ne' htop)
    refine ⟨k, ?_⟩
    rw [invSucc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (by simpa [one_div] using hk.le)).trans_eq
      (ENNReal.ofReal_toReal htop)

private lemma exists_invSucc_level_pos {E : Type*} [MeasurableSpace E] (π : Measure E)
    {f : E → ℝ≥0∞} (hf : 0 < π {x | 0 < f x}) : ∃ k : ℕ, 0 < π {x | invSucc k ≤ f x} := by
  rw [show {x | 0 < f x} = ⋃ k : ℕ, {x | invSucc k ≤ f x} by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨exists_invSucc_le, fun ⟨k, hk⟩ ↦ (invSucc_pos k).trans_le hk⟩] at hf
  by_contra! hall; exact hf.ne' (measure_iUnion_null fun k ↦ le_antisymm (hall k) bot_le)

private lemma exists_pos_comp_succ_of_isIrreducible {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [hirr : Kernel.IsIrreducible π κ]
    (ν : Measure E) [IsProbabilityMeasure ν] {A : Set E} (hA : MeasurableSet A) (hπA : 0 < π A) :
    ∃ k : ℕ, 0 < ((κ ^ (k + 1)) ∘ₘ ν) A := by
  by_contra! hall
  have hae : ∀ᵐ x ∂ν, ∀ k : ℕ, (κ ^ (k + 1)) x A = 0 := ae_all_iff.mpr fun k ↦
    (lintegral_eq_zero_iff ((κ ^ (k + 1)).measurable_coe hA)).mp (by
      rw [← Measure.bind_apply hA (κ ^ (k + 1)).aemeasurable]; exact le_antisymm (hall k) bot_le)
  have hfalse : ∀ᵐ x ∂ν, False := hae.mono fun x hx ↦ by
    have hpos := (Kernel.isIrreducible_iff_lintegral_visitCount_pos.mp hirr) hA hπA x
    rw [Kernel.lintegral_visitCount_dirac κ x hA, tsum_eq_zero_iff.mpr hx] at hpos
    exact lt_irrefl 0 hpos
  have h1 : ν univ = 0 := by simpa using ae_iff.mp hfalse
  simp at h1

private lemma exists_good_box_of_pos {E : Type*} [MeasurableSpace E]
    (π : Measure E) [IsProbabilityMeasure π] {W : Set ((E × E) × E)} (hW : MeasurableSet W)
    (hW_pos : 0 < ((π.prod π).prod π) W) :
    ∃ (B₁ B₂ B₃ : Set E), MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ MeasurableSet B₃ ∧
      0 < π B₁ ∧ 0 < π B₂ ∧ 0 < π B₃ ∧
      8 * ((π.prod π).prod π) (Wᶜ ∩ ((B₁ ×ˢ B₂) ×ˢ B₃)) < π B₁ * π B₂ * π B₃ := by
  let μ₃ := (π.prod π).prod π
  obtain ⟨n, A, B, C, hm, hd, hsym⟩ := exists_isBoxUnion_symmDiff_lt μ₃ hW
    (ENNReal.mul_pos (ENNReal.inv_pos.mpr (by norm_num : (10 : ℝ≥0∞) ≠ ⊤)).ne' hW_pos.ne')
  let Q (i : Fin n) : Set ((E × E) × E) := (A i ×ˢ B i) ×ˢ C i
  let R : Set ((E × E) × E) := ⋃ i, Q i
  have hQ_m (i : Fin n) : MeasurableSet (Q i) := ((hm i).1.prod (hm i).2.1).prod (hm i).2.2
  have h10 : (10 : ℝ≥0∞) * μ₃ (R ∆ W) < μ₃ W := by
    by_contra! hle
    have hle' := mul_le_mul_right hle (10⁻¹ : ℝ≥0∞)
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul] at hle'
    exact hsym.not_ge hle'
  have hW_le : μ₃ W ≤ μ₃ R + μ₃ (R ∆ W) :=
    (measure_mono fun x hx ↦ by by_cases hxR : x ∈ R <;> [exact Or.inl hxR; exact Or.inr ⟨hx, hxR⟩]
      : μ₃ W ≤ μ₃ (R ∪ (W \ R))).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_mono subset_union_right)))
  have h9 : (9 : ℝ≥0∞) * μ₃ (R ∆ W) + μ₃ (R ∆ W) < μ₃ R + μ₃ (R ∆ W) := by
    have : (9 : ℝ≥0∞) * μ₃ (R ∆ W) + μ₃ (R ∆ W) = 10 * μ₃ (R ∆ W) := by
      conv_lhs => rhs; rw [← one_mul (μ₃ (R ∆ W))]
      rw [← add_mul]; norm_num
    exact this ▸ h10.trans_le hW_le
  have h8 : (8 : ℝ≥0∞) * μ₃ (R ∆ W) < μ₃ R :=
    (mul_le_mul' (by norm_num : (8 : ℝ≥0∞) ≤ 9) le_rfl).trans_lt
      ((ENNReal.add_lt_add_iff_right (measure_ne_top μ₃ _)).mp h9)
  have hsum_lt : ∑ i : Fin n, (8 : ℝ≥0∞) * μ₃ (Wᶜ ∩ Q i) < ∑ i : Fin n, μ₃ (Q i) := by
    have hLHS : ∑ i : Fin n, (8 : ℝ≥0∞) * μ₃ (Wᶜ ∩ Q i) = 8 * μ₃ (Wᶜ ∩ R) := by
      rw [← Finset.mul_sum, show Wᶜ ∩ R = ⋃ i : Fin n, Wᶜ ∩ Q i by simp [R, inter_iUnion],
        measure_iUnion (fun _ _ hij ↦ (hd hij).mono inter_subset_right inter_subset_right)
          fun i ↦ hW.compl.inter (hQ_m i), tsum_fintype]
    rw [hLHS, show ∑ i : Fin n, μ₃ (Q i) = μ₃ R by
      rw [show R = ⋃ i : Fin n, Q i from rfl, measure_iUnion hd hQ_m, tsum_fintype]]
    exact (mul_le_mul' le_rfl (measure_mono fun _ hx ↦ Or.inl ⟨hx.2, hx.1⟩)).trans_lt h8
  obtain ⟨i, _, hi⟩ := Finset.exists_lt_of_sum_lt hsum_lt
  have hQi_eq : μ₃ (Q i) = π (A i) * π (B i) * π (C i) := by simp [μ₃, Q, Measure.prod_prod]
  have hQi_pos : 0 < π (A i) * π (B i) * π (C i) := hQi_eq ▸ lt_of_le_of_lt bot_le hi
  exact ⟨A i, B i, C i, (hm i).1, (hm i).2.1, (hm i).2.2,
    pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hQi_pos,
    pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hQi_pos,
    pos_iff_ne_zero.mpr fun h ↦ by simp [h] at hQi_pos, hQi_eq ▸ hi⟩

private lemma markov_subset_pos {E : Type*} [MeasurableSpace E] (π : Measure E)
    {B : Set E} (hB : MeasurableSet B) {f : E → ℝ≥0∞} (hf : Measurable f)
    {M : ℝ≥0∞} (hlt : 8 * ∫⁻ x in B, f x ∂π < π B * M) : 0 < π {x ∈ B | 4 * f x ≤ M} := by
  let C : Set E := {x ∈ B | 4 * f x ≤ M}
  have hC_m : MeasurableSet C :=
    hB.inter (measurableSet_le (measurable_const.mul hf) measurable_const)
  have hcompl : 2 * π (B \ C) < π B := by
    by_contra! hle
    refine hlt.not_ge <| calc π B * M ≤ (2 * π (B \ C)) * M := mul_le_mul' hle le_rfl
      _ = 2 * ∫⁻ _ in B \ C, M ∂π := by rw [setLIntegral_const, mul_assoc, mul_comm (π (B \ C))]
      _ ≤ 2 * ∫⁻ x in B \ C, 4 * f x ∂π := mul_le_mul' le_rfl
          (setLIntegral_mono' (hB.diff hC_m) fun x hx ↦ (not_le.mp fun h ↦ hx.2 ⟨hx.1, h⟩).le)
      _ ≤ 2 * ∫⁻ x in B, 4 * f x ∂π := mul_le_mul' le_rfl (lintegral_mono_set sdiff_subset)
      _ = 8 * ∫⁻ x in B, f x ∂π := by rw [lintegral_const_mul _ hf, ← mul_assoc]; norm_num
  by_contra! h0
  have hBeq : π B = π (B \ C) := by
    conv_lhs => rw [← inter_union_sdiff B C]
    rw [measure_union (disjoint_sdiff_self_right.mono_left inter_subset_right) (hB.diff hC_m),
      measure_mono_null inter_subset_right (le_antisymm h0 bot_le), zero_add]
  exact (hBeq ▸ le_mul_of_one_le_left' (by norm_num) : π B ≤ 2 * π (B \ C)).not_gt hcompl

private lemma exists_rnDeriv_lower_at {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hirr : Kernel.IsIrreducible π κ) (x : E) :
    ∃ m k : ℕ, invSucc k ≤
      π {y : E | invSucc k ≤ Kernel.rnDeriv (κ ^ (m + 1)) (Kernel.const E π) x y} := by
  let η : Kernel E E := Kernel.const E π
  have hm_pos : ∃ m : ℕ, 0 < π {y : E | 0 < Kernel.rnDeriv (κ ^ (m + 1)) η x y} := by
    by_contra! hall
    have hms (m : ℕ) : (κ ^ (m + 1)) x ⟂ₘ π := by
      rw [← Kernel.const_apply π x, ← Kernel.withDensity_rnDeriv_eq_zero_iff_mutuallySingular,
        Kernel.withDensity_apply η (Kernel.measurable_rnDeriv (κ ^ (m + 1)) η)]
      exact (withDensity_eq_zero_iff
        ((Kernel.measurable_rnDeriv (κ ^ (m + 1)) η).comp measurable_prodMk_left).aemeasurable
        ).mpr <| ae_iff.mpr (by simpa [η, pos_iff_ne_zero] using le_antisymm (hall m) bot_le)
    choose S hSm hSκ hSπ using hms
    have hAm : MeasurableSet (⋂ m : ℕ, S m) := MeasurableSet.iInter hSm
    have hπA : 0 < π (⋂ m : ℕ, S m) := by
      rw [(prob_compl_eq_zero_iff hAm).mp (by rw [compl_iInter]; exact measure_iUnion_null hSπ)]
      exact zero_lt_one
    have h0 : ∫⁻ ω, Kernel.visitCount (⋂ m : ℕ, S m) ω ∂markovChainLaw (Measure.dirac x) κ = 0 := by
      rw [Kernel.lintegral_visitCount_dirac κ x hAm, tsum_eq_zero_iff.mpr]
      exact fun m ↦ measure_mono_null (iInter_subset S m) (hSκ m)
    exact h0.not_gt ((Kernel.isIrreducible_iff_lintegral_visitCount_pos.mp hirr) hAm hπA x)
  obtain ⟨m, hm⟩ := hm_pos; obtain ⟨k₁, hk₁⟩ := exists_invSucc_level_pos π hm
  obtain ⟨k₂, hk₂⟩ := exists_invSucc_le hk₁
  have hanti {a b : ℕ} (h : a ≤ b) : invSucc b ≤ invSucc a :=
    ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.add_le_add_right h 1))
  exact ⟨m, max k₁ k₂, (hanti (le_max_right k₁ k₂)).trans (hk₂.trans (measure_mono
    fun _ hy ↦ (hanti (le_max_left k₁ k₂)).trans hy))⟩

private lemma exists_rnDeriv_good_box {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hirr : Kernel.IsIrreducible π κ) :
    ∃ (m₁ m₂ : ℕ) (ε₁ ε₂ : ℝ≥0∞) (B₁ B₂ B₃ : Set E),
      0 < ε₁ ∧ ε₁ ≠ ⊤ ∧ 0 < ε₂ ∧ ε₂ ≠ ⊤ ∧
      MeasurableSet B₁ ∧ MeasurableSet B₂ ∧ MeasurableSet B₃ ∧
      0 < π B₁ ∧ 0 < π B₂ ∧ 0 < π B₃ ∧
      8 * (π.prod π) {p ∈ B₁ ×ˢ B₂ |
        Kernel.rnDeriv (κ ^ (m₁ + 1)) (Kernel.const E π) p.1 p.2 < ε₁} < π B₁ * π B₂ ∧
      8 * (π.prod π) {q ∈ B₂ ×ˢ B₃ |
        Kernel.rnDeriv (κ ^ (m₂ + 1)) (Kernel.const E π) q.1 q.2 < ε₂} < π B₂ * π B₃ := by
  let r (m : ℕ) := Kernel.rnDeriv (κ ^ m) (Kernel.const E π)
  have hr_m (m : ℕ) : Measurable (Function.uncurry (r m)) :=
    Kernel.measurable_rnDeriv (κ ^ m) (Kernel.const E π)
  have hex_x (x : E) := exists_rnDeriv_lower_at hirr x
  obtain ⟨m₁, k₁, hA₀_pos⟩ : ∃ m₁ k₁ : ℕ,
      0 < π {x : E | invSucc k₁ ≤ π {y : E | invSucc k₁ ≤ r (m₁ + 1) x y}} := by
    by_contra! hall
    have h0 : π (univ : Set E) = 0 := by
      rw [show (univ : Set E) = ⋃ m : ℕ, ⋃ k : ℕ,
          {x : E | invSucc k ≤ π {y : E | invSucc k ≤ r (m + 1) x y}} by ext x; simpa using hex_x x]
      exact measure_iUnion_null fun m ↦ measure_iUnion_null fun k ↦ le_antisymm (hall m k) bot_le
    simp at h0
  let ε₁ := invSucc k₁; let H₁ : Set (E × E) := {p : E × E | ε₁ ≤ r (m₁ + 1) p.1 p.2}
  have hH₁_m : MeasurableSet H₁ := measurableSet_le measurable_const (hr_m (m₁ + 1))
  let g₂ (y : E) : ℝ≥0∞ := π ((fun x ↦ (x, y)) ⁻¹' H₁)
  have hH₁_pos : 0 < (π.prod π) H₁ := by
    rw [Measure.prod_apply hH₁_m]
    refine (ENNReal.mul_pos (invSucc_pos k₁).ne' hA₀_pos.ne').trans_le ?_
    rw [← setLIntegral_const]
    exact (setLIntegral_mono'
      (measurableSet_le measurable_const (measurable_measure_prodMk_left hH₁_m))
      fun _ hx ↦ hx).trans (setLIntegral_le_lintegral _ _)
  obtain ⟨k_u, hU_pos⟩ : ∃ k_u : ℕ, 0 < π {y : E | invSucc k_u ≤ g₂ y} := by
    refine exists_invSucc_level_pos π (pos_iff_ne_zero.mpr fun h0 ↦ ?_)
    have hswap : 0 < ∫⁻ y, g₂ y ∂π := by
      change 0 < ∫⁻ y, π ((fun x ↦ (x, y)) ⁻¹' H₁) ∂π
      rw [← Measure.prod_apply_symm hH₁_m]; exact hH₁_pos
    exact hswap.ne' ((lintegral_congr_ae (ae_iff.mpr (by
      simpa [g₂, pos_iff_ne_zero] using h0))).trans lintegral_zero)
  let U : Set E := {y : E | invSucc k_u ≤ g₂ y}
  have hU_m : MeasurableSet U :=
    measurableSet_le measurable_const (measurable_measure_prodMk_right hH₁_m)
  obtain ⟨m₂, k₂, hU'_pos⟩ : ∃ m₂ k₂ : ℕ,
      0 < π {y ∈ U | invSucc k₂ ≤ π {z : E | invSucc k₂ ≤ r (m₂ + 1) y z}} := by
    by_contra! hall
    refine hU_pos.ne' (show π U = 0 from ?_)
    rw [show U = ⋃ m : ℕ, ⋃ k : ℕ, {y ∈ U | invSucc k ≤ π {z : E | invSucc k ≤ r (m + 1) y z}} by
      ext y; simp only [mem_iUnion, mem_sep_iff]
      exact ⟨fun hy ↦ let ⟨m, k, hk⟩ := hex_x y; ⟨m, k, hy, hk⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩]
    exact measure_iUnion_null fun m ↦ measure_iUnion_null fun k ↦ le_antisymm (hall m k) bot_le
  let ε₂ := invSucc k₂; let U' : Set E := {y ∈ U | ε₂ ≤ π {z : E | ε₂ ≤ r (m₂ + 1) y z}}
  have hg₃_m : Measurable (fun y ↦ π {z : E | ε₂ ≤ r (m₂ + 1) y z}) :=
    measurable_measure_prodMk_left (measurableSet_le measurable_const (hr_m (m₂ + 1)))
  have hU'_m : MeasurableSet U' := hU_m.inter (measurableSet_le measurable_const hg₃_m)
  let W : Set ((E × E) × E) :=
    {q : (E × E) × E | ε₁ ≤ r (m₁ + 1) q.1.1 q.1.2 ∧ ε₂ ≤ r (m₂ + 1) q.1.2 q.2}
  have hW_m : MeasurableSet W :=
    (measurableSet_le measurable_const ((hr_m (m₁ + 1)).comp measurable_fst)).inter
      (measurableSet_le measurable_const
        ((hr_m (m₂ + 1)).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  have hW_pos : 0 < ((π.prod π).prod π) W := by
    rw [Measure.prod_apply hW_m]
    let φ : E × E → ℝ≥0∞ := H₁.indicator (fun q ↦ π {z : E | ε₂ ≤ r (m₂ + 1) q.2 z})
    have hslice (p : E × E) : π (Prod.mk p ⁻¹' W) = φ p := by
      dsimp only [φ]; by_cases hp : p ∈ H₁
      · rw [indicator_of_mem hp]; congr 1; ext z; simp [W, show ε₁ ≤ r (m₁ + 1) p.1 p.2 from hp]
      · rw [indicator_of_notMem hp,
          show Prod.mk p ⁻¹' W = ∅ by
            ext z; simp only [mem_preimage, mem_empty_iff_false, iff_false]
            intro h1; exact absurd h1.1 hp, measure_empty]
    simp_rw [hslice]
    rw [lintegral_prod_symm φ ((hg₃_m.comp measurable_snd).indicator hH₁_m).aemeasurable]
    refine (ENNReal.mul_pos (ENNReal.mul_pos (invSucc_pos k_u).ne' (invSucc_pos k₂).ne').ne'
      hU'_pos.ne').trans_le ?_
    rw [← setLIntegral_const]
    refine (setLIntegral_mono' hU'_m fun y hy ↦ ?_).trans (setLIntegral_le_lintegral U' _)
    have hsec : ∫⁻ x, φ (x, y) ∂π = g₂ y * π {z : E | ε₂ ≤ r (m₂ + 1) y z} := by
      simp_rw [show ∀ x, φ (x, y) =
          ((fun x ↦ (x, y)) ⁻¹' H₁).indicator (fun _ ↦ π {z : E | ε₂ ≤ r (m₂ + 1) y z}) x from
        fun x ↦ by by_cases hx : (x, y) ∈ H₁ <;> simp [φ, hx]]
      exact (lintegral_indicator_const (measurable_prodMk_right hH₁_m) _).trans (mul_comm _ _)
    rw [hsec]; exact mul_le_mul' hy.1 hy.2
  obtain ⟨B₁, B₂, B₃, hB₁_m, hB₂_m, hB₃_m, hB₁_pos, hB₂_pos, hB₃_pos, hbox⟩ :=
    exists_good_box_of_pos π hW_m hW_pos
  let F₁ : Set (E × E) := {p ∈ B₁ ×ˢ B₂ | r (m₁ + 1) p.1 p.2 < ε₁}
  let F₂ : Set (E × E) := {q ∈ B₂ ×ˢ B₃ | r (m₂ + 1) q.1 q.2 < ε₂}
  have hF₂_m : MeasurableSet F₂ :=
    (hB₂_m.prod hB₃_m).inter (measurableSet_lt (hr_m (m₂ + 1)) measurable_const)
  refine ⟨m₁, m₂, ε₁, ε₂, B₁, B₂, B₃, invSucc_pos k₁, invSucc_ne_top k₁, invSucc_pos k₂,
    invSucc_ne_top k₂, hB₁_m, hB₂_m, hB₃_m, hB₁_pos, hB₂_pos, hB₃_pos, ?_, ?_⟩
  · by_contra! hle
    refine hbox.not_ge ?_
    calc π B₁ * π B₂ * π B₃ ≤ (8 * (π.prod π) F₁) * π B₃ := mul_le_mul' hle le_rfl
      _ = 8 * ((π.prod π).prod π) (F₁ ×ˢ B₃) := by rw [Measure.prod_prod, mul_assoc]
      _ ≤ 8 * ((π.prod π).prod π) (Wᶜ ∩ ((B₁ ×ˢ B₂) ×ˢ B₃)) := mul_le_mul' le_rfl <| measure_mono
          fun ⟨⟨_, _⟩, _⟩ ⟨⟨⟨hx, hy⟩, hlt⟩, hz⟩ ↦ ⟨fun hW' ↦ hlt.not_ge hW'.1, ⟨⟨hx, hy⟩, hz⟩⟩
  · let E₂ : Set ((E × E) × E) := {q : (E × E) × E | q.1.1 ∈ B₁ ∧ (q.1.2, q.2) ∈ F₂}
    have hE₂_m : MeasurableSet E₂ := (hB₁_m.preimage measurable_fst.fst).inter
      (hF₂_m.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have hE₂_eq : ((π.prod π).prod π) E₂ = π B₁ * (π.prod π) F₂ := by
      rw [Measure.prod_apply hE₂_m]
      have hslice (p : E × E) : π (Prod.mk p ⁻¹' E₂) =
          B₁.indicator (fun _ ↦ π (Prod.mk p.2 ⁻¹' F₂)) p.1 := by
        by_cases hp : p.1 ∈ B₁
        · rw [indicator_of_mem hp]; congr 1; ext z; simp [E₂, hp]
        · rw [indicator_of_notMem hp,
            show Prod.mk p ⁻¹' E₂ = ∅ by ext z; simp [E₂, hp], measure_empty]
      simp_rw [hslice]
      rw [lintegral_prod (fun p ↦ B₁.indicator (fun _ ↦ π (Prod.mk p.2 ⁻¹' F₂)) p.1)
        ((measurable_measure_prodMk_left hF₂_m).comp measurable_snd |>.indicator
          (hB₁_m.preimage measurable_fst)).aemeasurable]
      simp_rw [show ∀ x : E, ∫⁻ y, B₁.indicator (fun _ ↦ π (Prod.mk y ⁻¹' F₂)) x ∂π =
          B₁.indicator (fun _ ↦ (π.prod π) F₂) x from fun x ↦ by
        by_cases hx : x ∈ B₁ <;> simp [hx, Measure.prod_apply hF₂_m],
        lintegral_indicator_const hB₁_m, mul_comm]
    by_contra! hle
    refine hbox.not_ge ?_
    calc π B₁ * π B₂ * π B₃ = (π B₂ * π B₃) * π B₁ := by ring
      _ ≤ (8 * (π.prod π) F₂) * π B₁ := mul_le_mul' hle le_rfl
      _ = 8 * ((π.prod π).prod π) E₂ := by rw [hE₂_eq]; ring
      _ ≤ 8 * ((π.prod π).prod π) (Wᶜ ∩ ((B₁ ×ˢ B₂) ×ˢ B₃)) := mul_le_mul' le_rfl <| measure_mono
          fun ⟨⟨_, _⟩, _⟩ ⟨hx, ⟨hy, hz⟩, hlt⟩ ↦ ⟨fun hW' ↦ hlt.not_ge hW'.2, ⟨⟨hx, hy⟩, hz⟩⟩

private lemma exists_two_step_smallSet {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hirr : Kernel.IsIrreducible π κ) :
    ∃ (M₀ : ℕ) (C : Set E) (δ₀ : ℝ) (ν₀ : Measure E),
      1 ≤ M₀ ∧ MeasurableSet C ∧ 0 < π C ∧ 0 < δ₀ ∧
      IsProbabilityMeasure ν₀ ∧ IsSmallSetDoeblinMinorized (κ ^ M₀) C δ₀ ν₀ := by
  obtain ⟨m₁, m₂, ε₁, ε₂, B₁, B₂, B₃, hε₁_pos, hε₁_top, hε₂_pos, hε₂_top, hB₁_m, hB₂_m, hB₃_m,
    _, hB₂_pos, _, hF₁_lt, hF₂_lt⟩ := exists_rnDeriv_good_box hirr
  let η : Kernel E E := Kernel.const E π; let r (m : ℕ) := Kernel.rnDeriv (κ ^ m) η
  have hr_m (m : ℕ) : Measurable (Function.uncurry (r m)) := Kernel.measurable_rnDeriv (κ ^ m) η
  have hr_mr (m : ℕ) (x : E) : Measurable (r m x) := (hr_m m).comp measurable_prodMk_left
  let F₁ : Set (E × E) := {p ∈ B₁ ×ˢ B₂ | r (m₁ + 1) p.1 p.2 < ε₁}
  let F₂ : Set (E × E) := {q ∈ B₂ ×ˢ B₃ | r (m₂ + 1) q.1 q.2 < ε₂}
  have hF₁_m : MeasurableSet F₁ :=
    (hB₁_m.prod hB₂_m).inter (measurableSet_lt (hr_m (m₁ + 1)) measurable_const)
  have hF₂_m : MeasurableSet F₂ :=
    (hB₂_m.prod hB₃_m).inter (measurableSet_lt (hr_m (m₂ + 1)) measurable_const)
  let f₁ (x : E) : ℝ≥0∞ := π {y ∈ B₂ | r (m₁ + 1) x y < ε₁}
  let f₂ (z : E) : ℝ≥0∞ := π {y ∈ B₂ | r (m₂ + 1) y z < ε₂}
  have hf₁_m : Measurable f₁ := measurable_measure_prodMk_left
    ((hB₂_m.preimage measurable_snd).inter (measurableSet_lt (hr_m (m₁ + 1)) measurable_const))
  have hf₂_m : Measurable f₂ := measurable_measure_prodMk_right
    ((hB₂_m.preimage measurable_fst).inter (measurableSet_lt (hr_m (m₂ + 1)) measurable_const))
  have hprod_f₁ : (π.prod π) F₁ = ∫⁻ x in B₁, f₁ x ∂π := by
    rw [Measure.prod_apply hF₁_m, ← lintegral_indicator hB₁_m]; refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ B₁
    · rw [indicator_of_mem hx]; congr 1; ext y; simp [F₁, hx]
    · rw [indicator_of_notMem hx, show Prod.mk x ⁻¹' F₁ = ∅ by ext y; simp [F₁, hx], measure_empty]
  have hprod_f₂ : (π.prod π) F₂ = ∫⁻ z in B₃, f₂ z ∂π := by
    rw [Measure.prod_apply_symm hF₂_m, ← lintegral_indicator hB₃_m]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ B₃
    · rw [indicator_of_mem hz]; congr 1; ext y; simp [F₂, hz]
    · rw [indicator_of_notMem hz,
        show (fun y ↦ (y, z)) ⁻¹' F₂ = ∅ by ext y; simp [F₂, hz], measure_empty]
  let C : Set E := {x ∈ B₁ | 4 * f₁ x ≤ π B₂}; let D : Set E := {z ∈ B₃ | 4 * f₂ z ≤ π B₂}
  have hC_m : MeasurableSet C :=
    hB₁_m.inter (measurableSet_le (measurable_const.mul hf₁_m) measurable_const)
  have hD_m : MeasurableSet D :=
    hB₃_m.inter (measurableSet_le (measurable_const.mul hf₂_m) measurable_const)
  have hC_pos : 0 < π C := markov_subset_pos π hB₁_m hf₁_m (hprod_f₁ ▸ hF₁_lt)
  have hD_pos : 0 < π D :=
    markov_subset_pos π hB₃_m hf₂_m (hprod_f₂ ▸ mul_comm (π B₂) (π B₃) ▸ hF₂_lt)
  let ν₀ : Measure E := (π D)⁻¹ • π.restrict D
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    simp [ν₀, Measure.restrict_apply MeasurableSet.univ,
      ENNReal.inv_mul_cancel hD_pos.ne' (measure_ne_top π D)]⟩
  let δ₀_enn : ℝ≥0∞ := ε₁ * ε₂ * ((2 : ℝ≥0∞)⁻¹ * π B₂) * π D
  have hδ₀_pos : 0 < δ₀_enn := ENNReal.mul_pos (ENNReal.mul_pos
    (ENNReal.mul_pos hε₁_pos.ne' hε₂_pos.ne').ne'
    (ENNReal.mul_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top).ne' hB₂_pos.ne').ne').ne' hD_pos.ne'
  have hδ₀_top : δ₀_enn ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hε₁_top hε₂_top)
    (ENNReal.mul_ne_top (ENNReal.inv_lt_top.mpr two_pos).ne (measure_ne_top π B₂)))
    (measure_ne_top π D)
  have hδ₀_real_pos : 0 < δ₀_enn.toReal := ENNReal.toReal_pos hδ₀_pos.ne' hδ₀_top
  refine ⟨m₁ + 1 + (m₂ + 1), C, δ₀_enn.toReal, ν₀, by omega, hC_m, hC_pos, hδ₀_real_pos,
    hν₀_prob, isSmallSetDoeblinMinorized_iff.mpr ⟨hδ₀_real_pos.le, hν₀_prob, fun x hx A hA ↦ ?_⟩⟩
  rw [ENNReal.ofReal_toReal hδ₀_top]
  have hB₂_half (z : E) (hz : z ∈ D) :
      (2 : ℝ≥0∞)⁻¹ * π B₂ ≤ π {y ∈ B₂ | ε₁ ≤ r (m₁ + 1) x y ∧ ε₂ ≤ r (m₂ + 1) y z} := by
    let G : Set E := {y ∈ B₂ | ε₁ ≤ r (m₁ + 1) x y ∧ ε₂ ≤ r (m₂ + 1) y z}
    have hG_m : MeasurableSet G := hB₂_m.inter ((measurableSet_le measurable_const
      (hr_mr (m₁ + 1) x)).inter (measurableSet_le measurable_const
      ((hr_m (m₂ + 1)).comp (measurable_id.prodMk measurable_const))))
    have hbad : 4 * π (B₂ \ G) ≤ 2 * π B₂ := by
      have hsub : B₂ \ G ⊆ {y ∈ B₂ | r (m₁ + 1) x y < ε₁} ∪ {y ∈ B₂ | r (m₂ + 1) y z < ε₂} :=
        fun y ⟨hyB, hyG⟩ ↦ by
          by_cases h1 : ε₁ ≤ r (m₁ + 1) x y
          · exact Or.inr ⟨hyB, not_le.mp fun h2 ↦ hyG ⟨hyB, h1, h2⟩⟩
          · exact Or.inl ⟨hyB, not_le.mp h1⟩
      exact (mul_le_mul' le_rfl ((measure_mono hsub).trans (measure_union_le _ _))).trans
        ((mul_add 4 _ _).le.trans ((add_le_add hx.2 hz.2).trans (two_mul _).symm.le))
    have h2B₂ : 2 * π B₂ ≤ 4 * π G := by
      have hG_sub : G ⊆ B₂ := fun _ h ↦ h.1
      have h4 : 4 * π B₂ = 4 * π G + 4 * π (B₂ \ G) := by
        rw [← mul_add, ← measure_union disjoint_sdiff_self_right (hB₂_m.diff hG_m),
          Set.union_sdiff_cancel hG_sub]
      exact ENNReal.le_of_add_le_add_right
        (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top π B₂)) <| calc
        2 * π B₂ + 2 * π B₂ = 4 * π B₂ := by rw [← add_mul]; norm_num
        _ = 4 * π G + 4 * π (B₂ \ G) := h4
        _ ≤ 4 * π G + 2 * π B₂ := add_le_add le_rfl hbad
    calc (2 : ℝ≥0∞)⁻¹ * π B₂ = (4 : ℝ≥0∞)⁻¹ * (2 * π B₂) := by
          rw [← mul_assoc]; congr 1
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
            ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]
      _ ≤ (4 : ℝ≥0∞)⁻¹ * (4 * π G) := mul_le_mul' le_rfl h2B₂
      _ = π G := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by positivity) ENNReal.ofNat_ne_top,
          one_mul]
  let S_bad : Set (E × E) := {p : E × E | ε₁ ≤ r (m₁ + 1) x p.1 ∧ ε₂ ≤ r (m₂ + 1) p.1 p.2}
  have hS_m : MeasurableSet S_bad :=
    (measurableSet_le measurable_const ((hr_mr (m₁ + 1) x).comp measurable_fst)).inter
      (measurableSet_le measurable_const (hr_m (m₂ + 1)))
  have h_meas_sec :
      Measurable fun z ↦ π {y ∈ B₂ | ε₁ ≤ r (m₁ + 1) x y ∧ ε₂ ≤ r (m₂ + 1) y z} := by
    rw [show (fun z ↦ π {y ∈ B₂ | ε₁ ≤ r (m₁ + 1) x y ∧ ε₂ ≤ r (m₂ + 1) y z}) =
        fun z ↦ π {y : E | (y, z) ∈ (B₂ ×ˢ univ) ∩ S_bad} by
      ext z; congr 1; ext y; simp [S_bad, and_assoc]]
    exact measurable_measure_prodMk_right ((hB₂_m.prod MeasurableSet.univ).inter hS_m)
  calc δ₀_enn * ν₀ A = (ε₁ * ε₂) * ((2 : ℝ≥0∞)⁻¹ * π B₂) * π (A ∩ D) := by
        simp only [δ₀_enn, ν₀, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
        rw [mul_assoc _ (π D), ← mul_assoc (π D),
          ENNReal.mul_inv_cancel hD_pos.ne' (measure_ne_top π D), one_mul]
    _ = (ε₁ * ε₂) * ∫⁻ _ in A ∩ D, (2 : ℝ≥0∞)⁻¹ * π B₂ ∂π := by
        rw [setLIntegral_const, mul_assoc (ε₁ * ε₂), mul_comm ((2 : ℝ≥0∞)⁻¹ * π B₂)]
    _ ≤ (ε₁ * ε₂) * ∫⁻ z in A ∩ D,
          π {y ∈ B₂ | ε₁ ≤ r (m₁ + 1) x y ∧ ε₂ ≤ r (m₂ + 1) y z} ∂π :=
        mul_le_mul' le_rfl (setLIntegral_mono' (hA.inter hD_m) fun z hz ↦ hB₂_half z hz.2)
    _ = ∫⁻ z in A ∩ D, ∫⁻ y in B₂, S_bad.indicator (fun _ ↦ ε₁ * ε₂) (y, z) ∂π ∂π := by
        rw [← lintegral_const_mul _ h_meas_sec]
        refine setLIntegral_congr_fun (hA.inter hD_m) fun z _ ↦ ?_
        rw [← lintegral_indicator hB₂_m, show (fun y ↦ B₂.indicator
            (fun y ↦ S_bad.indicator (fun _ ↦ ε₁ * ε₂) (y, z)) y) =
            (B₂ ∩ ((fun y ↦ (y, z)) ⁻¹' S_bad)).indicator (fun _ ↦ ε₁ * ε₂) by
          ext y; by_cases hy : y ∈ B₂ <;> by_cases hS : (y, z) ∈ S_bad <;> simp [hy, hS]]
        exact (lintegral_indicator_const (hB₂_m.inter (measurable_prodMk_right hS_m)) _).symm.trans
          (by rw [mul_comm])
    _ = ∫⁻ y in B₂, ∫⁻ z in A ∩ D, S_bad.indicator (fun _ ↦ ε₁ * ε₂) (y, z) ∂π ∂π :=
        lintegral_lintegral_swap (f := fun z y ↦ S_bad.indicator (fun _ ↦ ε₁ * ε₂) (y, z))
          ((measurable_const.indicator hS_m).comp measurable_swap).aemeasurable
    _ ≤ ∫⁻ y in B₂, r (m₁ + 1) x y * ∫⁻ z in A ∩ D, r (m₂ + 1) y z ∂π ∂π := by
        refine setLIntegral_mono' hB₂_m fun y _ ↦ ?_
        rw [← lintegral_const_mul _ (hr_mr (m₂ + 1) y)]
        refine setLIntegral_mono' (hA.inter hD_m) fun z _ ↦ ?_
        by_cases hS : (y, z) ∈ S_bad
        · rw [indicator_of_mem hS]; exact mul_le_mul' hS.1 hS.2
        · rw [indicator_of_notMem hS]; exact bot_le
    _ ≤ ∫⁻ y, r (m₁ + 1) x y * (κ ^ (m₂ + 1)) y A ∂π :=
        (setLIntegral_mono' hB₂_m fun y _ ↦ mul_le_mul' le_rfl
          ((lintegral_mono_set inter_subset_left).trans (by
            simpa only [η, Kernel.const_apply] using
              Kernel.setLIntegral_rnDeriv_le (κ := κ ^ (m₂ + 1)) (η := η) (a := y) hA))).trans
          (setLIntegral_le_lintegral B₂ _)
    _ = ∫⁻ y, (κ ^ (m₂ + 1)) y A ∂((η.withDensity (r (m₁ + 1))) x) := by
        rw [Kernel.withDensity_apply η (hr_m (m₁ + 1)), lintegral_withDensity_eq_lintegral_mul _
          (hr_mr (m₁ + 1) x) ((κ ^ (m₂ + 1)).measurable_coe hA)]; rfl
    _ ≤ ∫⁻ y, (κ ^ (m₂ + 1)) y A ∂((κ ^ (m₁ + 1)) x) :=
        lintegral_mono' (Kernel.withDensity_rnDeriv_le (κ ^ (m₁ + 1)) η x) le_rfl
    _ = (κ ^ (m₁ + 1 + (m₂ + 1))) x A :=
        (Kernel.pow_add_apply_eq_lintegral κ (m₁ + 1) (m₂ + 1) x hA).symm

/-- **Jain–Jamison / Nummelin $m$-step minorized small-set existence**: on a countably generated
measurable space, every `π`-irreducible Markov kernel `κ` (with probability measure `π`) admits
`M ≥ 1`, a measurable set `C` with `0 < π C`, a constant `δ ∈ (0, 1]`, and a probability measure
`ν` concentrated on `C` (`ν C = 1`) satisfying `IsSmallSetDoeblinMinorized (κ ^ M) C δ ν`. -/
theorem exists_smallSet_pow_of_isIrreducible {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] [hirr : Kernel.IsIrreducible π κ] :
    ∃ (M : ℕ) (C : Set E) (δ : ℝ) (ν : Measure E),
      1 ≤ M ∧ MeasurableSet C ∧ 0 < π C ∧ 0 < δ ∧ δ ≤ 1 ∧
      IsProbabilityMeasure ν ∧ ν C = 1 ∧ IsSmallSetDoeblinMinorized (κ ^ M) C δ ν := by
  obtain ⟨M₀, C, δ₀, ν₀, hM₀, hC_m, hC_pos, hδ₀_pos, hν₀_prob, hmin₀⟩ :=
    exists_two_step_smallSet hirr
  obtain ⟨k₃, hk₃_pos⟩ := exists_pos_comp_succ_of_isIrreducible (κ := κ) ν₀ hC_m hC_pos
  let μ₁ : Measure E := (κ ^ (k₃ + 1) : Kernel E E) ∘ₘ ν₀
  let α : ℝ≥0∞ := μ₁ C; have hα_top : α ≠ ⊤ := measure_ne_top μ₁ C
  let ν : Measure E := α⁻¹ • μ₁.restrict C
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    exact ENNReal.inv_mul_cancel hk₃_pos.ne' hα_top⟩
  have hν_C : ν C = 1 := by
    simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hC_m, inter_self]
    exact ENNReal.inv_mul_cancel hk₃_pos.ne' hα_top
  let M : ℕ := M₀ + (k₃ + 1); let δ : ℝ := δ₀ * α.toReal
  have hδ_pos : 0 < δ := mul_pos hδ₀_pos (ENNReal.toReal_pos hk₃_pos.ne' hα_top)
  have hmin : IsSmallSetDoeblinMinorized (κ ^ M) C δ ν := by
    rw [isSmallSetDoeblinMinorized_iff]
    refine ⟨hδ_pos.le, hν_prob, fun x hx A hA ↦ ?_⟩
    rw [ENNReal.ofReal_mul hδ₀_pos.le, ENNReal.ofReal_toReal hα_top]
    calc ENNReal.ofReal δ₀ * α * ν A = ENNReal.ofReal δ₀ * μ₁ (A ∩ C) := by
          simp only [ν, smul_apply, smul_eq_mul, Measure.restrict_apply hA]
          rw [mul_assoc (ENNReal.ofReal δ₀), ← mul_assoc α,
            ENNReal.mul_inv_cancel hk₃_pos.ne' hα_top, one_mul]
      _ ≤ ENNReal.ofReal δ₀ * μ₁ A := mul_le_mul' le_rfl (measure_mono inter_subset_left)
      _ = ENNReal.ofReal δ₀ * ∫⁻ y, (κ ^ (k₃ + 1)) y A ∂ν₀ := by
          rw [Measure.bind_apply hA (κ ^ (k₃ + 1)).aemeasurable]
      _ = ∫⁻ y, (κ ^ (k₃ + 1)) y A ∂(ENNReal.ofReal δ₀ • ν₀) := by
          rw [lintegral_smul_measure, smul_eq_mul]
      _ ≤ ∫⁻ y, (κ ^ (k₃ + 1)) y A ∂((κ ^ M₀) x) :=
          lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ hmin₀.le_apply hx hB) le_rfl
      _ = (κ ^ M) x A := (Kernel.pow_add_apply_eq_lintegral κ M₀ (k₃ + 1) x hA).symm
  obtain ⟨xC, hxC⟩ := nonempty_of_measure_ne_zero hC_pos.ne'
  exact ⟨M, C, δ, ν, by omega, hC_m, hC_pos, hδ_pos, hmin.eps_le_one ⟨xC, hxC⟩, hν_prob, hν_C, hmin⟩

end JainJamison

/-! ### 3. Aperiodic Semigroup Saturation -/

section AperiodicSaturation

private lemma add_sub_mod_self {a d : ℕ} (hd : 0 < d) : (a + (d - a % d) % d) % d = 0 := by
  by_cases h : a % d = 0
  · simp [h]
  · have h1 : a % d < d := Nat.mod_lt a hd
    have h2 : d - a % d < d := by omega
    rw [Nat.mod_eq_of_lt h2, Nat.add_mod, Nat.mod_eq_of_lt h2,
      show a % d + (d - a % d) = d by omega, Nat.mod_self]

private def finSuccEquiv {d : ℕ} (hd : 0 < d) : Fin d ≃ Fin d where
  toFun k := ⟨(k.val + 1) % d, Nat.mod_lt _ hd⟩
  invFun k := ⟨(k.val + d - 1) % d, Nat.mod_lt _ hd⟩
  left_inv k := Fin.ext <| by
    dsimp only; by_cases hk : k.val + 1 < d
    · rw [Nat.mod_eq_of_lt hk, show k.val + 1 + d - 1 = k.val + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k.isLt]
    · have hk' : k.val + 1 = d := by have := k.isLt; omega
      rw [hk', Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d)]; omega
  right_inv k := Fin.ext <| by
    dsimp only; by_cases hk : k.val = 0
    · rw [hk, zero_add, Nat.mod_eq_of_lt (by omega : d - 1 < d),
        show d - 1 + 1 = d by omega, Nat.mod_self]
    · rw [show k.val + d - 1 = (k.val - 1) + d by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k.val - 1 < d), show k.val - 1 + 1 = k.val by omega,
        Nat.mod_eq_of_lt k.isLt]

private lemma setGcd_smallSet_eq_one {E : Type*} [MeasurableSpace E] {κ : Kernel E E}
    [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hirr : Kernel.IsIrreducible π κ) (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral)
    {C : Set E} (hC_m : MeasurableSet C) (hπC : 0 < π C) {ν : Measure E}
    [IsProbabilityMeasure ν] {M : ℕ} (hM : 1 ≤ M) {S_C : Set ℕ} (hM_mem : M ∈ S_C)
    (hS_shift : ∀ {j : ℕ}, 0 < ((κ ^ j) ∘ₘ ν) C → 2 * M + j ∈ S_C) :
    Nat.setGcd S_C = 1 := by
  let d : ℕ := Nat.setGcd S_C
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.setGcd_dvd_of_mem hM_mem) hM
  by_contra hd_ne1
  have hd2 : 2 ≤ d := by omega
  have hd_dvd_j {j : ℕ} (hj : 0 < ((κ ^ j) ∘ₘ ν) C) : d ∣ j :=
    (Nat.dvd_add_right (dvd_mul_of_dvd_right (Nat.setGcd_dvd_of_mem hM_mem) 2)).mp
      (Nat.setGcd_dvd_of_mem (hS_shift hj))
  let W (i : Fin d) : Set E := {x : E | ∃ m : ℕ, 1 ≤ m ∧ (m + i.val) % d = 0 ∧ 0 < (κ ^ m) x C}
  have hW_m (i : Fin d) : MeasurableSet (W i) := by
    rw [show W i = ⋃ m : ℕ, ⋃ (_ : 1 ≤ m ∧ (m + i.val) % d = 0), {x : E | 0 < (κ ^ m) x C} by
      ext x; simp [W, and_assoc]]
    exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_lt measurable_const ((κ ^ m).measurable_coe hC_m)
  have hW_cov (x : E) : ∃ i : Fin d, x ∈ W i := by
    have hpos := (Kernel.isIrreducible_iff_lintegral_visitCount_pos.mp hirr) hC_m hπC x
    rw [Kernel.lintegral_visitCount_dirac κ x hC_m] at hpos
    have hm_ex : ∃ m : ℕ, 0 < (κ ^ (m + 1)) x C := by
      by_contra! hall; exact hpos.ne' (tsum_eq_zero_iff.mpr fun m ↦ le_antisymm (hall m) bot_le)
    obtain ⟨m, hm⟩ := hm_ex
    exact ⟨⟨(d - (m + 1) % d) % d, Nat.mod_lt _ hd_pos⟩, m + 1, by omega,
      add_sub_mod_self hd_pos, hm⟩
  have hW_null (i j : Fin d) (hij : i ≠ j) : π (W i ∩ W j) = 0 := by
    by_contra hne
    obtain ⟨r, hr⟩ := exists_pos_comp_succ_of_isIrreducible (κ := κ) ν
      ((hW_m i).inter (hW_m j)) (pos_iff_ne_zero.mpr hne)
    rw [show W i ∩ W j = ⋃ (m₁ : ℕ) (_ : 1 ≤ m₁ ∧ (m₁ + i.val) % d = 0)
        (m₂ : ℕ) (_ : 1 ≤ m₂ ∧ (m₂ + j.val) % d = 0),
        {y : E | 0 < (κ ^ m₁) y C ∧ 0 < (κ ^ m₂) y C} by
      ext y; simp only [mem_inter_iff, W, mem_ofPred_eq, mem_iUnion, exists_prop]
      tauto] at hr
    obtain ⟨m₁, m₂, ⟨_, hm₁⟩, ⟨_, hm₂⟩, hA_pos⟩ : ∃ (m₁ m₂ : ℕ),
        (1 ≤ m₁ ∧ (m₁ + i.val) % d = 0) ∧ (1 ≤ m₂ ∧ (m₂ + j.val) % d = 0) ∧
        0 < ((κ ^ (r + 1)) ∘ₘ ν) {y : E | 0 < (κ ^ m₁) y C ∧ 0 < (κ ^ m₂) y C} := by
      by_contra! hall
      exact hr.ne' (measure_iUnion_null fun m₁ ↦ measure_iUnion_null fun h1 ↦
        measure_iUnion_null fun m₂ ↦ measure_iUnion_null fun h2 ↦
          le_antisymm (hall m₁ m₂ h1 h2) bot_le)
    have hcomp_pos (m : ℕ) (hm_sub : {y : E | 0 < (κ ^ m₁) y C ∧ 0 < (κ ^ m₂) y C} ⊆
        {y : E | 0 < (κ ^ m) y C}) : 0 < ((κ ^ (r + 1 + m)) ∘ₘ ν) C := by
      rw [add_comm (r + 1) m, Kernel.pow_add, ← Measure.comp_assoc,
        Measure.bind_apply hC_m (κ ^ m).aemeasurable]
      by_contra! h0
      have hae := (lintegral_eq_zero_iff ((κ ^ m).measurable_coe hC_m)).mp (le_antisymm h0 bot_le)
      exact hA_pos.ne' (measure_mono_null (fun _ hy ↦ (hm_sub hy).ne') (ae_iff.mp hae))
    have hd₁ : (d : ℤ) ∣ (r + 1 + m₁ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hd_dvd_j (hcomp_pos m₁ fun _ h ↦ h.1))
    have hd₂ : (d : ℤ) ∣ (r + 1 + m₂ : ℤ) :=
      Int.natCast_dvd_natCast.mpr (hd_dvd_j (hcomp_pos m₂ fun _ h ↦ h.2))
    have hm₁' : (d : ℤ) ∣ (m₁ + i.val : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hm₁)
    have hm₂' : (d : ℤ) ∣ (m₂ + j.val : ℤ) :=
      Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hm₂)
    have hdiff : (d : ℤ) ∣ ((i.val : ℤ) - j.val) := by
      rw [show (i.val : ℤ) - j.val =
        ((m₁ + i.val : ℤ) - (r + 1 + m₁ : ℤ)) - ((m₂ + j.val : ℤ) - (r + 1 + m₂ : ℤ)) by ring]
      exact (hm₁'.sub hd₁).sub (hm₂'.sub hd₂)
    have hzero := Int.eq_zero_of_abs_lt_dvd hdiff
      (abs_sub_lt_iff.mpr ⟨by have := i.isLt; omega, by have := j.isLt; omega⟩)
    exact hij (Fin.ext (by omega))
  let B : Set E := ⋃ (i : Fin d) (j : Fin d) (_ : i ≠ j), W i ∩ W j
  have hB_m : MeasurableSet B := MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦
    MeasurableSet.iUnion fun _ ↦ (hW_m i).inter (hW_m j)
  have hπB : π B = 0 := measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ hW_null i j hij
  let N : Set E := ⋃ n : ℕ, {x : E | 0 < (κ ^ n) x B}
  have hN_m : MeasurableSet N :=
    MeasurableSet.iUnion fun n ↦ measurableSet_lt measurable_const ((κ ^ n).measurable_coe hB_m)
  have hκN {x : E} (hx : x ∉ N) : κ x N = 0 := measure_iUnion_null fun n ↦ by
    have hx_n : (κ ^ (n + 1)) x B = 0 :=
      le_antisymm (not_lt.mp fun hlt ↦ hx (mem_iUnion.mpr ⟨n + 1, hlt⟩)) bot_le
    rw [show κ ^ (n + 1) = (κ ^ n) ∘ₖ κ by rw [Kernel.pow_add, pow_one],
      Kernel.comp_apply' _ _ _ hB_m] at hx_n
    rw [show {x : E | 0 < (κ ^ n) x B} = {x : E | (κ ^ n) x B ≠ 0} by ext y; simp [pos_iff_ne_zero]]
    exact ae_iff.mp ((lintegral_eq_zero_iff ((κ ^ n).measurable_coe hB_m)).mp hx_n)
  let S (i : Fin d) : Set E := W i \ N
  have hS_m (i : Fin d) : MeasurableSet (S i) := (hW_m i).diff hN_m
  have hS_disj : Pairwise fun i j ↦ Disjoint (S i) (S j) := fun i j hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ hxi.2 (mem_iUnion.mpr ⟨0, by
      simp [Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x hB_m, show x ∈ B from
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hij, hxi.1, hxj.1⟩⟩⟩]⟩)
  have hS_step (i : Fin d) (x : E) (hx : x ∈ S i) :
      κ x (S ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩) = 1 := by
    let i₁ : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hd_pos⟩
    by_contra hne1
    have hcompl_pos : 0 < κ x (S i₁)ᶜ :=
      pos_iff_ne_zero.mpr (mt (prob_compl_eq_zero_iff (hS_m i₁)).mp hne1)
    have hunion_pos : 0 < κ x (⋃ (j : Fin d) (_ : j ≠ i₁), W j) := by
      by_contra! h0
      have hsub_u : (S i₁)ᶜ ⊆ N ∪ ⋃ (j : Fin d) (_ : j ≠ i₁), W j := fun y hy ↦ by
        by_cases hyN : y ∈ N
        · exact Or.inl hyN
        · obtain ⟨j, hj⟩ := hW_cov y
          exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨fun heq ↦ hy ⟨heq ▸ hj, hyN⟩, hj⟩⟩)
      exact hcompl_pos.ne' (measure_mono_null hsub_u (le_antisymm
        ((measure_union_le _ _).trans (by rw [hκN hx.2, le_antisymm h0 bot_le, add_zero])) bot_le))
    obtain ⟨j, hji₁, hj_pos⟩ : ∃ j : Fin d, j ≠ i₁ ∧ 0 < κ x (W j) := by
      by_contra! hall
      exact hunion_pos.ne' (measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦
        le_antisymm (hall j hj) bot_le)
    rw [show W j = ⋃ m' : ℕ, ⋃ (_ : 1 ≤ m' ∧ (m' + j.val) % d = 0), {y | 0 < (κ ^ m') y C} by
      ext y; simp [W, and_assoc]] at hj_pos
    obtain ⟨m', ⟨hm'_ge, hm'_mod⟩, hm'_pos⟩ :
        ∃ m' : ℕ, (1 ≤ m' ∧ (m' + j.val) % d = 0) ∧ 0 < κ x {y | 0 < (κ ^ m') y C} := by
      by_contra! hall
      exact hj_pos.ne' (measure_iUnion_null fun m' ↦ measure_iUnion_null fun hm' ↦
        le_antisymm (hall m' hm') bot_le)
    have hstep_pos : 0 < (κ ^ (1 + m')) x C := by
      rw [Kernel.pow_add_apply_eq_lintegral κ 1 m' x hC_m, pow_one]
      by_contra! h0
      have hae := (lintegral_eq_zero_iff ((κ ^ m').measurable_coe hC_m)).mp (le_antisymm h0 bot_le)
      exact hm'_pos.ne' (measure_mono_null (fun _ hy ↦ hy.ne') (ae_iff.mp hae))
    let i' : Fin d := ⟨(d - (1 + m') % d) % d, Nat.mod_lt _ hd_pos⟩
    have hx_i' : x ∈ W i' := ⟨1 + m', by omega, add_sub_mod_self hd_pos, hstep_pos⟩
    have hi'_ne : i' ≠ i := fun heq ↦ by
      have hmod_i : (1 + m' + i.val) % d = 0 := by
        have : i'.val = i.val := congrArg Fin.val heq
        dsimp only [i'] at this; rw [← this]; exact add_sub_mod_self hd_pos
      have hd_diff : (d : ℤ) ∣ ((j.val : ℤ) - (i.val + 1 : ℤ)) := by
        rw [show (j.val : ℤ) - (i.val + 1 : ℤ) = (m' + j.val : ℤ) - (1 + m' + i.val : ℤ) by ring]
        exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hm'_mod)).sub
          (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hmod_i))
      have hd_i₁ : (d : ℤ) ∣ ((i₁.val : ℤ) - (i.val + 1 : ℤ)) := by
        refine ⟨-(((i.val + 1 : ℕ) / d : ℕ) : ℤ), ?_⟩
        have hdiv : (d : ℤ) * (((i.val + 1 : ℕ) / d : ℕ) : ℤ) + (i₁.val : ℤ) =
            (i.val : ℤ) + 1 := by
          change (d : ℤ) * (((i.val + 1) / d : ℕ) : ℤ) + (((i.val + 1) % d : ℕ) : ℤ) =
            (i.val : ℤ) + 1
          exact_mod_cast Nat.div_add_mod (i.val + 1) d
        linarith
      have hzero := Int.eq_zero_of_abs_lt_dvd (hd_diff.sub hd_i₁ |>.trans <| by
          rw [show (j.val : ℤ) - i₁.val =
            ((j.val : ℤ) - (i.val + 1 : ℤ)) - ((i₁.val : ℤ) - (i.val + 1 : ℤ)) by ring])
        (abs_sub_lt_iff.mpr ⟨by have := j.isLt; omega, by have := i₁.isLt; omega⟩)
      exact hji₁ (Fin.ext (by omega))
    exact hx.2 (mem_iUnion.mpr ⟨0, by simp [Kernel.one_def, Kernel.id_apply,
      Measure.dirac_apply' x hB_m, show x ∈ B from
        mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i', mem_iUnion.mpr ⟨hi'_ne.symm, hx.1, hx_i'⟩⟩⟩]⟩)
  have hS_le (i : Fin d) : π (S i) ≤ π (S (finSuccEquiv hd_pos i)) := calc
    π (S i) = ∫⁻ _ in S i, 1 ∂π := (setLIntegral_one (S i)).symm
    _ = ∫⁻ x in S i, κ x (S (finSuccEquiv hd_pos i)) ∂π :=
        setLIntegral_congr_fun (hS_m i) fun x hx ↦ (hS_step i x hx).symm
    _ ≤ ∫⁻ x, κ x (S (finSuccEquiv hd_pos i)) ∂π := setLIntegral_le_lintegral (S i) _
    _ = π (S (finSuccEquiv hd_pos i)) := by
        rw [← Measure.bind_apply (hS_m _) κ.aemeasurable, hinv.def]
  have hS_eq_succ (i : Fin d) : π (S (finSuccEquiv hd_pos i)) = π (S i) := by
    have hsum_eq : ∑ k : Fin d, π.real (S (finSuccEquiv hd_pos k)) = ∑ k : Fin d, π.real (S k) :=
      Equiv.sum_comp (finSuccEquiv hd_pos) (fun k ↦ π.real (S k))
    have hle_real (k : Fin d) : π.real (S k) ≤ π.real (S (finSuccEquiv hd_pos k)) :=
      ENNReal.toReal_mono (measure_ne_top π _) (hS_le k)
    by_contra hne
    have hlt : π.real (S i) < π.real (S (finSuccEquiv hd_pos i)) :=
      lt_of_le_of_ne (hle_real i) fun heq ↦ hne ((ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top π _) (measure_ne_top π _)).mp heq.symm)
    exact (Finset.sum_lt_sum (fun k _ ↦ hle_real k) ⟨i, Finset.mem_univ i, hlt⟩).ne hsum_eq.symm
  have hS_const (i : Fin d) : π (S i) = π (S ⟨0, hd_pos⟩) := by
    let rec aux : ∀ k : ℕ, π (S ⟨k % d, Nat.mod_lt _ hd_pos⟩) = π (S ⟨0, hd_pos⟩)
      | 0 => by simp
      | k + 1 => by
        rw [show (⟨(k + 1) % d, Nat.mod_lt _ hd_pos⟩ : Fin d) =
            finSuccEquiv hd_pos ⟨k % d, Nat.mod_lt _ hd_pos⟩ by
          ext; simp [finSuccEquiv, Nat.add_mod], hS_eq_succ, aux k]
    simpa [Nat.mod_eq_of_lt i.isLt] using aux i.val
  have hπN : π N = 0 := measure_iUnion_null fun n ↦ by
    have h0 : ∫⁻ x, (κ ^ n) x B ∂π = 0 := by
      rw [← Measure.bind_apply hB_m (κ ^ n).aemeasurable, hinv.pow_comp n, hπB]
    rw [show {x : E | 0 < (κ ^ n) x B} = {x : E | (κ ^ n) x B ≠ 0} by ext x; simp [pos_iff_ne_zero]]
    exact ae_iff.mp ((lintegral_eq_zero_iff ((κ ^ n).measurable_coe hB_m)).mp h0)
  have hS_sum : ∑ i : Fin d, π (S i) = 1 := by
    rw [← measure_biUnion_finset (fun _ _ _ _ hij ↦ hS_disj hij) fun i _ ↦ hS_m i,
      show (⋃ i ∈ Finset.univ, S i) = Nᶜ by
        ext x; simp only [mem_iUnion, Finset.mem_univ, exists_true_left, S, Set.mem_sdiff,
          mem_compl_iff]
        exact ⟨fun ⟨_, _, hxN⟩ ↦ hxN, fun hxN ↦ let ⟨i, hi⟩ := hW_cov x; ⟨i, hi, hxN⟩⟩,
      (prob_compl_eq_zero_iff hN_m.compl).mp (by rwa [compl_compl])]
  have hS_ne (i : Fin d) : (S i).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
    have hall0 (j : Fin d) : π (S j) = 0 := (hS_const j).trans (hS_const i ▸ h0)
    simp [hall0] at hS_sum
  exact haper ⟨d, hd2, S, hS_m, hS_ne, hS_disj, hS_step⟩

/-- **Aperiodic semigroup saturation**: on a countably generated measurable space, a stationary
`π`-irreducible Markov kernel `κ` satisfying `κ.IsAperiodicGeneral` admits a common measurable small
set `C` (`0 < π C`), probability measure `ν` (`ν C = 1`), and `L ≥ 1` such that `κ ^ n` is
minorized on `(C, ν)` for every `n ≥ L` and `κ ^ L` is `π`-irreducible. -/
theorem exists_eventually_smallSet_pow_of_isAperiodicGeneral {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] [hirr : Kernel.IsIrreducible π κ]
    (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral) :
    ∃ (C : Set E) (ν : Measure E) (L : ℕ),
      MeasurableSet C ∧ 0 < π C ∧ IsProbabilityMeasure ν ∧ ν C = 1 ∧ 1 ≤ L ∧
      (∀ n ≥ L, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsSmallSetDoeblinMinorized (κ ^ n) C δ ν) ∧
      Kernel.IsIrreducible π (κ ^ L) := by
  obtain ⟨M, C, δ₀, ν, hM, hC_m, hπC, hδ₀, hδ₀1, hν_prob, hνC, hmin₀⟩ :=
    exists_smallSet_pow_of_isIrreducible (κ := κ) (π := π)
  obtain ⟨xC, hxC⟩ := nonempty_of_measure_ne_zero hπC.ne'
  let S_C : Set ℕ :=
    {n : ℕ | 1 ≤ n ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsSmallSetDoeblinMinorized (κ ^ n) C δ ν}
  have hM_mem : M ∈ S_C := ⟨hM, δ₀, hδ₀, hδ₀1, hmin₀⟩
  have hS_add : ∀ a ∈ S_C, ∀ b ∈ S_C, a + b ∈ S_C := fun {n₁} h₁ {n₂} h₂ ↦ by
    obtain ⟨hn₁, δ₁, hδ₁, _, hmin₁⟩ := h₁; obtain ⟨hn₂, δ₂, hδ₂, _, hmin₂⟩ := h₂
    have hmin₁₂ : IsSmallSetDoeblinMinorized (κ ^ (n₁ + n₂)) C (δ₁ * δ₂) ν :=
      isSmallSetDoeblinMinorized_iff.mpr ⟨(mul_pos hδ₁ hδ₂).le, hν_prob, fun x hx A hA ↦ by
        rw [ENNReal.ofReal_mul hδ₁.le, mul_assoc, Kernel.pow_add_apply_eq_lintegral κ n₁ n₂ x hA]
        calc ENNReal.ofReal δ₁ * (ENNReal.ofReal δ₂ * ν A)
            = (ENNReal.ofReal δ₁ * ν C) * (ENNReal.ofReal δ₂ * ν A) := by rw [hνC, mul_one]
          _ ≤ (κ ^ n₁) x C * (ENNReal.ofReal δ₂ * ν A) :=
              mul_le_mul' (hmin₁.le_apply hx hC_m) le_rfl
          _ = ∫⁻ _ in C, ENNReal.ofReal δ₂ * ν A ∂((κ ^ n₁) x) := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ y in C, (κ ^ n₂) y A ∂((κ ^ n₁) x) :=
              setLIntegral_mono' hC_m fun _ hy ↦ hmin₂.le_apply hy hA
          _ ≤ ∫⁻ y, (κ ^ n₂) y A ∂((κ ^ n₁) x) := setLIntegral_le_lintegral C _⟩
    exact ⟨by omega, δ₁ * δ₂, mul_pos hδ₁ hδ₂, hmin₁₂.eps_le_one ⟨xC, hxC⟩, hmin₁₂⟩
  have hS_shift {j : ℕ} (hj : 0 < ((κ ^ j) ∘ₘ ν) C) : 2 * M + j ∈ S_C := by
    let α : ℝ≥0∞ := ((κ ^ j) ∘ₘ ν) C; have hα_top : α ≠ ⊤ := measure_ne_top _ C
    let δ' : ℝ := δ₀ * α.toReal * δ₀
    have hδ'_pos : 0 < δ' := mul_pos (mul_pos hδ₀ (ENNReal.toReal_pos hj.ne' hα_top)) hδ₀
    have hmin' : IsSmallSetDoeblinMinorized (κ ^ (2 * M + j)) C δ' ν :=
      isSmallSetDoeblinMinorized_iff.mpr ⟨hδ'_pos.le, hν_prob, fun x hx A hA ↦ by
        rw [show 2 * M + j = (M + j) + M by omega,
          Kernel.pow_add_apply_eq_lintegral κ (M + j) M x hA,
          ENNReal.ofReal_mul (mul_pos hδ₀ (ENNReal.toReal_pos hj.ne' hα_top)).le,
          ENNReal.ofReal_mul hδ₀.le, ENNReal.ofReal_toReal hα_top]
        have hMj : ENNReal.ofReal δ₀ * α ≤ (κ ^ (M + j)) x C := by
          rw [Kernel.pow_add_apply_eq_lintegral κ M j x hC_m,
            show ENNReal.ofReal δ₀ * α = ∫⁻ y, (κ ^ j) y C ∂(ENNReal.ofReal δ₀ • ν) by
              rw [lintegral_smul_measure, smul_eq_mul,
                ← Measure.bind_apply hC_m (κ ^ j).aemeasurable]]
          exact lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ hmin₀.le_apply hx hB) le_rfl
        calc ENNReal.ofReal δ₀ * α * ENNReal.ofReal δ₀ * ν A
            ≤ (κ ^ (M + j)) x C * (ENNReal.ofReal δ₀ * ν A) := by
              rw [mul_assoc _ (ENNReal.ofReal δ₀)]; exact mul_le_mul' hMj le_rfl
          _ = ∫⁻ _ in C, ENNReal.ofReal δ₀ * ν A ∂((κ ^ (M + j)) x) := by
              rw [setLIntegral_const, mul_comm]
          _ ≤ ∫⁻ z in C, (κ ^ M) z A ∂((κ ^ (M + j)) x) :=
              setLIntegral_mono' hC_m fun _ hz ↦ hmin₀.le_apply hz hA
          _ ≤ ∫⁻ z, (κ ^ M) z A ∂((κ ^ (M + j)) x) := setLIntegral_le_lintegral C _⟩
    exact ⟨by omega, δ', hδ'_pos, hmin'.eps_le_one ⟨xC, hxC⟩, hmin'⟩
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (Nat.eventually_mem_of_setGcd_eq_one hS_add
    (setGcd_smallSet_eq_one hirr hinv haper hC_m hπC hM hM_mem hS_shift))
  let L : ℕ := max L₀ 1; have hL : 1 ≤ L := le_max_right L₀ 1
  have hsmall (n : ℕ) (hn : L ≤ n) :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ IsSmallSetDoeblinMinorized (κ ^ n) C δ ν :=
    (hL₀ n ((le_max_left L₀ 1).trans hn)).2
  have hL_irr : Kernel.IsIrreducible π (κ ^ L) := by
    rw [Kernel.isIrreducible_iff]; intro A hA hπA x
    obtain ⟨k₀, hk₀⟩ := Kernel.IsIrreducible.irreducible (κ := κ) hC_m hπC x
    obtain ⟨m, hm⟩ := exists_pos_comp_succ_of_isIrreducible (κ := κ) ν hA hπA
    let n : ℕ := k₀ + L + (m + 1) + 1
    have hle_nL : k₀ + L + (m + 1) ≤ n * L :=
      (by omega : k₀ + L + (m + 1) ≤ n * 1).trans (Nat.mul_le_mul_left n hL)
    let q : ℕ := n * L - k₀ - (m + 1)
    obtain ⟨δ_q, hδq, _, hmin_q⟩ := hsmall q (by omega)
    refine ⟨n, ?_⟩
    rw [← pow_mul, mul_comm L n, show n * L = k₀ + (q + (m + 1)) by omega,
      Kernel.pow_add_apply_eq_lintegral κ k₀ (q + (m + 1)) x hA]
    have hlow (y : E) (hy : y ∈ C) :
        ENNReal.ofReal δ_q * ((κ ^ (m + 1)) ∘ₘ ν) A ≤ (κ ^ (q + (m + 1))) y A := by
      rw [Kernel.pow_add_apply_eq_lintegral κ q (m + 1) y hA,
        Measure.bind_apply hA (κ ^ (m + 1)).aemeasurable, ← smul_eq_mul, ← lintegral_smul_measure]
      exact lintegral_mono' (Measure.le_iff.mpr fun B hB ↦ hmin_q.le_apply hy hB) le_rfl
    calc 0 < (κ ^ k₀) x C * (ENNReal.ofReal δ_q * ((κ ^ (m + 1)) ∘ₘ ν) A) :=
          ENNReal.mul_pos hk₀.ne' (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδq).ne' hm.ne').ne'
      _ = ∫⁻ _ in C, ENNReal.ofReal δ_q * ((κ ^ (m + 1)) ∘ₘ ν) A ∂((κ ^ k₀) x) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ y in C, (κ ^ (q + (m + 1))) y A ∂((κ ^ k₀) x) := setLIntegral_mono' hC_m hlow
      _ ≤ ∫⁻ y, (κ ^ (q + (m + 1))) y A ∂((κ ^ k₀) x) := setLIntegral_le_lintegral C _
  exact ⟨C, ν, L, hC_m, hπC, hν_prob, hνC, hL, hsmall, hL_irr⟩

end AperiodicSaturation

/-! ### 4. Power Harris Recurrence and General Nummelin–Orey Convergence -/

section PowerHarrisAndNummelinOrey

private lemma markovChainLaw_map_mul {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsFiniteMeasure μ] (κ : Kernel E E) [IsMarkovKernel κ] (L : ℕ) :
    (markovChainLaw μ κ).map (fun ω k ↦ ω (k * L)) = markovChainLaw μ (κ ^ L) := by
  let subseqL : (ℕ → E) → (ℕ → E) := fun ω k ↦ ω (k * L)
  have hsub_m : Measurable subseqL := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k * L)
  refine Measure.eq_markovChainLaw μ (κ ^ L) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hsub_m]; simp [Function.comp_def, subseqL]
  · refine Measure.ext_prod fun {B C} hB hC ↦ ?_
    have hpre_m : Measurable (fun x : ℕ → E ↦ fun i : Fin (n + 1) ↦ x i.val) := by fun_prop
    have hpair_m : Measurable (fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) :=
      by fun_prop
    let H : Set (ℕ → E) := {ω : ℕ → E | (fun i : Fin (n + 1) ↦ ω (i.val * L)) ∈ B}
    let B' : Set (Fin (n * L + 1) → E) :=
      (fun (u : Fin (n * L + 1) → E) (i : Fin (n + 1)) ↦
        u ⟨i.val * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt))⟩) ⁻¹' B
    have hB' : MeasurableSet B' := hB.preimage (by fun_prop)
    have hH_eq : (fun x (i : Fin (n * L + 1)) ↦ x i.val) ⁻¹' B' = H := rfl
    have hH_meas : MeasurableSet H := hH_eq ▸ hB'.preimage (by fun_prop)
    have hpre_sub : subseqL ⁻¹' ((fun x : ℕ → E ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) ⁻¹'
        (B ×ˢ C)) = ((shift E)^[n * L] ⁻¹' ((fun x : ℕ → E ↦ x L) ⁻¹' C)) ∩ H := by
      ext ω; simp [subseqL, H, mem_prod, shift_iterate_apply, Nat.add_mul, Nat.add_comm, and_comm]
    rw [Measure.map_apply hpair_m (hB.prod hC), Measure.compProd_apply_prod hB hC,
      Measure.map_map hpre_m hsub_m, setLIntegral_map hB (Kernel.measurable_coe _ hC)
        (hpre_m.comp hsub_m),
      Measure.map_apply hsub_m ((hB.prod hC).preimage hpair_m), hpre_sub,
      ← Measure.restrict_apply ((hC.preimage (measurable_pi_apply L)).preimage
        (measurable_shift_iterate (n * L))),
      ← Measure.map_apply (measurable_shift_iterate (n * L)) (hC.preimage (measurable_pi_apply L)),
      ← hH_eq, Measure.markovChainLaw_restrict_map_shift_iterate μ κ (n * L) hB',
      ← Measure.map_apply (measurable_pi_apply L) hC, Measure.markovChainLaw_map_eval,
      Measure.bind_apply hC (κ ^ L).aemeasurable,
      lintegral_map (Kernel.measurable_coe _ hC) (measurable_pi_apply (n * L)), hH_eq]
    exact setLIntegral_congr_fun hH_meas fun _ _ ↦ by simp [subseqL, Kernel.comap_apply, Fin.last]

/-- **Power Harris recurrence**: if `κ` is `π`-Harris-recurrent and `π`-invariant, and `κ ^ L`
(`1 ≤ L`) is `π`-irreducible, then `κ ^ L` is `π`-Harris-recurrent. -/
theorem Kernel.IsHarrisRecurrent.pow_of_isIrreducible {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {π : Measure E} [IsProbabilityMeasure π]
    (hharris : κ.IsHarrisRecurrent π) (hinv : κ.Invariant π)
    {L : ℕ} (hL : 1 ≤ L) [Kernel.IsIrreducible π (κ ^ L)] :
    (κ ^ L).IsHarrisRecurrent π := by
  rw [Kernel.isHarrisRecurrent_iff]; intro x₀ A hA hπA
  let E_j (j : Fin L) : Set (ℕ → E) := {ω : ℕ → E | ∃ᶠ k in atTop, ω (k * L + j.val) ∈ A}
  have hEj_m (j : Fin L) : MeasurableSet (E_j j) := by
    rw [show E_j j = ⋂ m : ℕ, ⋃ k ≥ m, (fun ω : ℕ → E ↦ ω (k * L + j.val)) ⁻¹' A by
      ext ω; simp [E_j, Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply (k * L + j.val))
  let E_all : Set (ℕ → E) := ⋂ j : Fin L, E_j j
  have hEall_m : MeasurableSet E_all := MeasurableSet.iInter hEj_m
  have hEall_shift : shift E ⁻¹' E_all = E_all := by
    ext ω; simp only [mem_preimage, E_all, mem_iInter, E_j, mem_ofPred_eq,
      Filter.frequently_atTop, shift_apply]
    refine ⟨fun h j m ↦ ?_, fun h j m ↦ ?_⟩
    · by_cases hj : 0 < j.val
      · obtain ⟨k, hk, hmem⟩ := h ⟨j.val - 1, by omega⟩ m
        exact ⟨k, hk, by simpa [show k * L + (j.val - 1) + 1 = k * L + j.val by omega] using hmem⟩
      · obtain ⟨k, hk, hmem⟩ := h ⟨L - 1, by omega⟩ m
        exact ⟨k + 1, by omega, by
          simpa [show k * L + (L - 1) + 1 = (k + 1) * L + j.val by
            have hj0 : j.val = 0 := by omega
            rw [hj0, add_zero, Nat.add_mul, one_mul]; omega] using hmem⟩
    · by_cases hj : j.val + 1 < L
      · obtain ⟨k, hk, hmem⟩ := h ⟨j.val + 1, hj⟩ m
        exact ⟨k, hk, by simpa [show k * L + j.val + 1 = k * L + (j.val + 1) by omega] using hmem⟩
      · obtain ⟨k, hk, hmem⟩ := h ⟨0, hL⟩ (m + 1)
        exact ⟨k - 1, by omega, by
          simpa [show (k - 1) * L + j.val + 1 = k * L + 0 by
            have hjL : j.val + 1 = L := by have := j.isLt; omega
            rw [show (k - 1) * L + j.val + 1 = (k - 1) * L + L by omega, ← add_one_mul,
              Nat.sub_add_cancel (by omega : 1 ≤ k), add_zero]] using hmem⟩
  let subseqL : (ℕ → E) → (ℕ → E) := fun ω k ↦ ω (k * L)
  have hsub_m : Measurable subseqL := measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k * L)
  let E_io : Set (ℕ → E) := {w : ℕ → E | ∃ᶠ k in atTop, w k ∈ A}
  have hEio_m : MeasurableSet E_io := by
    rw [show E_io = ⋂ m : ℕ, ⋃ k ≥ m, (fun w : ℕ → E ↦ w k) ⁻¹' A by
      ext w; simp [E_io, Filter.frequently_atTop]]
    exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun k ↦
      MeasurableSet.iUnion fun _ ↦ hA.preimage (measurable_pi_apply k)
  have hEj_0 : E_j ⟨0, hL⟩ = subseqL ⁻¹' E_io := by ext ω; simp [E_j, E_io, subseqL]
  have hPπ_0 : markovChainLaw π κ (E_j ⟨0, hL⟩) = 1 := by
    rw [hEj_0, ← Measure.map_apply hsub_m hEio_m, markovChainLaw_map_mul π κ L]
    exact (hinv.pow L).markovChainLaw_frequently_eq_one_of_isIrreducible hA hπA
  have hPπ_all : markovChainLaw π κ E_all = 1 := by
    refine (prob_compl_eq_zero_iff hEall_m).mp ?_
    rw [show E_allᶜ = ⋃ j : Fin L, (E_j j)ᶜ by simp [E_all, compl_iInter]]
    refine measure_iUnion_null fun j ↦ (prob_compl_eq_zero_iff (hEj_m j)).mpr ?_
    rw [show E_j j = (shift E)^[j.val] ⁻¹' E_j ⟨0, hL⟩ by ext ω; simp [E_j, shift_iterate_apply],
      ← Measure.map_apply (measurable_shift_iterate j.val) (hEj_m ⟨0, hL⟩),
      Measure.markovChainLaw_map_shift_iterate π κ j.val, hinv.pow_comp j.val, hPπ_0]
  have hdirac_one :=
    hharris.markovChainLaw_dirac_eq_one_of_shift_invariant hEall_m hEall_shift hPπ_all x₀
  refine le_antisymm prob_le_one (hdirac_one.symm.trans_le ?_)
  rw [← markovChainLaw_map_mul (Measure.dirac x₀) κ L, Measure.map_apply hsub_m hEio_m]
  exact measure_mono (hEj_0 ▸ iInter_subset E_j ⟨0, hL⟩)

/-- **General-State-Space Nummelin–Orey Total-Variation Convergence Theorem (`μ`-averaged form)**
without explicit 1-step small-set or `0 < ν C` assumptions
(Nummelin 1984; Tierney 1994; Robert–Casella 2004). -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow_comp {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral)
    (μ : Measure E) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) ∘ₘ μ) π) atTop (𝓝 0) := by
  have := hharris.isIrreducible
  obtain ⟨C, ν, L, hC_m, hπC, hν_prob, hνC, hL, hsmall, hL_irr⟩ :=
    exists_eventually_smallSet_pow_of_isAperiodicGeneral hinv haper
  obtain ⟨δ, hδ, hδ1, hmin⟩ := hsmall L le_rfl
  have hharrisL : (κ ^ L).IsHarrisRecurrent π := hharris.pow_of_isIrreducible hinv hL
  have hskel := hharrisL.tendsto_tvDist_pow_comp_of_smallSet_pos (hinv.pow L) hC_m hδ hδ1 hmin
    hπC (by rw [hνC]; exact zero_lt_one) μ
  refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ ?_)
    (hskel.comp (tendsto_atTop_atTop.mpr fun k ↦
      ⟨k * L, fun n hn ↦ (Nat.le_div_iff_mul_le hL).mpr hn⟩))
  have hpow : (κ ^ n) ∘ₘ μ = (κ ^ (n % L) : Kernel E E) ∘ₘ (((κ ^ L) ^ (n / L)) ∘ₘ μ) := by
    rw [Measure.comp_assoc, ← pow_mul, ← Kernel.pow_add, Nat.mod_add_div]
  conv_lhs => rw [hpow, ← hinv.pow_comp (n % L)]
  exact ProbabilityTheory.tvDist_comp_le (κ ^ (n % L)) (by simp)

/-- **General-State-Space Nummelin–Orey Total-Variation Convergence Theorem (pointwise form)**
without explicit 1-step small-set or `0 < ν C` assumptions
(Nummelin 1984; Tierney 1994; Robert–Casella 2004). -/
theorem Kernel.IsHarrisRecurrent.tendsto_tvDist_pow {E : Type*} [MeasurableSpace E]
    [MeasurableSpace.CountablyGenerated E] {κ : Kernel E E} [IsMarkovKernel κ]
    {π : Measure E} [IsProbabilityMeasure π] (hharris : κ.IsHarrisRecurrent π)
    (hinv : κ.Invariant π) (haper : κ.IsAperiodicGeneral) (x : E) :
    Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) := by
  simpa only [Measure.dirac_bind (Kernel.measurable _)] using
    hharris.tendsto_tvDist_pow_comp hinv haper (Measure.dirac x)

end PowerHarrisAndNummelinOrey

/-! ### 5. Three-State Zero-Diagonal Witness -/

section Witness

private def zeroDiagFin3Measure : Fin 3 → Measure (Fin 3)
  | 0 => ENNReal.ofReal (1 / 2) • Measure.dirac 1 + ENNReal.ofReal (1 / 2) • Measure.dirac 2
  | 1 => Measure.dirac 2
  | 2 => Measure.dirac 0

private def zeroDiagFin3Kernel : Kernel (Fin 3) (Fin 3) :=
  ⟨zeroDiagFin3Measure, measurable_of_countable zeroDiagFin3Measure⟩

private def zeroDiagFin3Pi : Measure (Fin 3) :=
  ENNReal.ofReal (2 / 5) • Measure.dirac 0 + ENNReal.ofReal (1 / 5) • Measure.dirac 1 +
    ENNReal.ofReal (2 / 5) • Measure.dirac 2

/-- **`[Nontrivial (Fin 3)]` zero-diagonal witness**: the 3-state Markov chain on `Fin 3` with
`0 → {1, 2}` w.p. `1/2` each, `1 → 2` w.p. `1`, and `2 → 0` w.p. `1` has invariant probability
`π = (2/5, 1/5, 2/5)`, is Harris recurrent and `IsAperiodicGeneral`, and satisfies
`tvDist ((κ ^ n) x) π → 0` for all `x`, yet admits **no** measurable `C`, `δ > 0`, and measure
`ν` satisfying `IsSmallSetDoeblinMinorized κ C δ ν` with `0 < ν C`. -/
theorem exists_fin3_zero_diag_harris_aperiodic_not_oneStep_smallSet_pos :
    ∃ (κ : Kernel (Fin 3) (Fin 3)) (π : Measure (Fin 3)),
      Nontrivial (Fin 3) ∧ IsProbabilityMeasure π ∧ ∃ _ : IsMarkovKernel κ,
        κ.Invariant π ∧ κ.IsHarrisRecurrent π ∧ κ.IsAperiodicGeneral ∧
        (∀ x : Fin 3, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0)) ∧
        ¬ ∃ (C : Set (Fin 3)) (δ : ℝ) (ν : Measure (Fin 3)),
          MeasurableSet C ∧ 0 < δ ∧ IsSmallSetDoeblinMinorized κ C δ ν ∧ 0 < ν C := by
  let κ := zeroDiagFin3Kernel; let π := zeroDiagFin3Pi
  have hπ_prob : IsProbabilityMeasure π := ⟨by
    simp only [π, zeroDiagFin3Pi, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hκ_markov : IsMarkovKernel κ := ⟨fun x ↦ ⟨by
    fin_cases x <;> simp only [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure, Kernel.coe_mk, add_apply,
      smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num⟩⟩
  have hdiag (y : Fin 3) : κ y {y} = 0 := by
    fin_cases y <;> simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
  have hκ_inv : κ.Invariant π := Measure.ext_of_singleton fun y ↦ by
    rw [Measure.bind_apply (measurableSet_singleton y) κ.aemeasurable]
    simp only [π, zeroDiagFin3Pi, lintegral_add_measure, lintegral_smul_measure,
      lintegral_dirac' _ (κ.measurable_coe (measurableSet_singleton y)), smul_eq_mul]
    fin_cases y
    · simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
    · simp only [Fin.isValue, Fin.mk_one, κ, zeroDiagFin3Kernel, zeroDiagFin3Measure, Kernel.coe_mk,
        add_apply, smul_apply, smul_eq_mul, MeasurableSpace.measurableSet_top, Measure.dirac_apply',
        mem_singleton_iff, zero_ne_one, not_false_eq_true, indicator_of_notMem, mul_zero,
        indicator_of_mem, Pi.one_apply, mul_one, zero_add, Fin.reduceEq, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
    · simp only [Fin.isValue, Fin.reduceFinMk, κ, zeroDiagFin3Kernel, zeroDiagFin3Measure,
        Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul, MeasurableSpace.measurableSet_top,
        Measure.dirac_apply', mem_singleton_iff, Fin.reduceEq, not_false_eq_true,
        indicator_of_notMem, mul_zero, add_zero, indicator_of_mem, Pi.one_apply, mul_one, zero_add]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
  have hκ_harris : κ.IsHarrisRecurrent π := by
    have hκ_irr_count : Kernel.IsIrreducible Measure.count κ := by
      have h01 : 0 < (κ ^ 1) 0 {1} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
      have h02 : 0 < (κ ^ 1) 0 {2} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
      have h12 : 0 < (κ ^ 1) 1 {2} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
      have h20 : 0 < (κ ^ 1) 2 {0} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
      have h00 : 0 < (κ ^ 2) 0 {0} := (ENNReal.mul_pos h02.ne' h20.ne').trans_le
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 1 1 0 2)
      have h10 : 0 < (κ ^ 2) 1 {0} := (ENNReal.mul_pos h12.ne' h20.ne').trans_le
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 1 1 1 2)
      have h11 : 0 < (κ ^ 3) 1 {1} := (ENNReal.mul_pos h10.ne' h01.ne').trans_le
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 2 1 1 0)
      have h21 : 0 < (κ ^ 2) 2 {1} := (ENNReal.mul_pos h20.ne' h01.ne').trans_le
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 1 1 2 0)
      have h22 : 0 < (κ ^ 2) 2 {2} := (ENNReal.mul_pos h20.ne' h02.ne').trans_le
        (Kernel.pow_apply_singleton_mul_le_pow_add_apply κ 1 1 2 0)
      rw [Kernel.isIrreducible_iff]; intro A _ hA x
      obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hA.ne'
      have hreach : ∃ m : ℕ, 0 < (κ ^ m) x {y} := by
        fin_cases x <;> fin_cases y <;>
          first | exact ⟨2, h00⟩ | exact ⟨1, h01⟩ | exact ⟨1, h02⟩ | exact ⟨2, h10⟩ |
            exact ⟨3, h11⟩ | exact ⟨1, h12⟩ | exact ⟨1, h20⟩ | exact ⟨2, h21⟩ | exact ⟨2, h22⟩
      obtain ⟨m, hm⟩ := hreach
      exact ⟨m, hm.trans_le (measure_mono (singleton_subset_iff.mpr hy))⟩
    rw [Kernel.isHarrisRecurrent_iff]; intro x A _ hπA
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hπA.ne'
    have hae :=
      (Kernel.isRecurrent_of_finite (κ := κ) x).ae_forall_infinite_setOf_eq (Measure.dirac x)
    have h1 : markovChainLaw (Measure.dirac x) κ
        {ω : ℕ → Fin 3 | ∀ z, {n | ω n = z}.Infinite} = 1 :=
      (prob_compl_eq_zero_iff (by
        rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun z ↦ measurableSet_setOf_infinite_setOf_eq
          (fun n ↦ measurable_pi_apply n) (measurableSet_singleton z))).mp (ae_iff.mp hae)
    exact le_antisymm prob_le_one (h1.symm.trans_le (measure_mono fun ω hω ↦
      (Nat.frequently_atTop_iff_infinite.mpr (hω y)).mono fun _ hn ↦ hn ▸ hy))
  have hκ_aper : κ.IsAperiodicGeneral := by
    rintro ⟨d, hd, S, hS_m, hS_ne, hdisj, hstep⟩
    let succF (i : Fin d) : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hmem {i : Fin d} {x y : Fin 3} (hx : x ∈ S i) (hpos : 0 < κ x {y}) : y ∈ S (succF i) :=
      Classical.byContradiction fun hy ↦ hpos.ne' (measure_mono_null (singleton_subset_iff.mpr hy)
        ((prob_compl_eq_zero_iff (hS_m (succF i))).mpr (hstep i x hx)))
    have h01 : 0 < κ 0 {1} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
    have h02 : 0 < κ 0 {2} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
    have h12 : 0 < κ 1 {2} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
    have h20 : 0 < κ 2 {0} := by simp [κ, zeroDiagFin3Kernel, zeroDiagFin3Measure]
    have h1_ex : ∃ j : Fin d, (1 : Fin 3) ∈ S j := by
      obtain ⟨x, hx⟩ := hS_ne ⟨0, by omega⟩
      fin_cases x
      · exact ⟨succF ⟨0, by omega⟩, hmem hx h01⟩
      · exact ⟨⟨0, by omega⟩, hx⟩
      · exact ⟨succF (succF ⟨0, by omega⟩), hmem (hmem hx h20) h01⟩
    obtain ⟨j, hj1⟩ := h1_ex
    have hj2 : (2 : Fin 3) ∈ S (succF j) := hmem hj1 h12
    have hj0 : (0 : Fin 3) ∈ S (succF (succF j)) := hmem hj2 h20
    have hj1' : (1 : Fin 3) ∈ S (succF (succF (succF j))) := hmem hj0 h01
    have hj2' : (2 : Fin 3) ∈ S (succF (succF (succF j))) := hmem hj0 h02
    have heq_cyc : succF (succF (succF j)) = succF j :=
      Classical.byContradiction fun hne ↦ Set.disjoint_left.mp (hdisj hne) hj2' hj2
    have hne_succ : succF j ≠ j := fun heq ↦ by
      have hval : (j.val + 1) % d = j.val := congrArg Fin.val heq
      by_cases hlt : j.val + 1 < d
      · rw [Nat.mod_eq_of_lt hlt] at hval; omega
      · rw [show j.val + 1 = d by have := j.isLt; omega, Nat.mod_self] at hval; omega
    exact Set.disjoint_left.mp (hdisj (heq_cyc.symm ▸ hne_succ)) hj1' hj1
  have hκ_tv : ∀ x : Fin 3, Tendsto (fun n : ℕ ↦ tvDist ((κ ^ n) x) π) atTop (𝓝 0) :=
    fun x ↦ hκ_harris.tendsto_tvDist_pow hκ_inv hκ_aper x
  refine ⟨κ, π, inferInstance, hπ_prob, hκ_markov, hκ_inv, hκ_harris, hκ_aper, hκ_tv, ?_⟩
  rintro ⟨C, δ, ν, _, hδ, hmin, hνC⟩
  have hex_y : ∃ y ∈ C, 0 < ν {y} := by
    by_contra! hall
    refine hνC.ne' (le_antisymm ((measure_mono fun y hy ↦ mem_iUnion.mpr ⟨y, hy, mem_singleton y⟩
        : ν C ≤ ν (⋃ y : Fin 3, C ∩ {y})).trans ((measure_iUnion_le _).trans ?_)) bot_le)
    rw [tsum_fintype]
    exact (Finset.sum_eq_zero fun y _ ↦ by
      by_cases hy : y ∈ C
      · exact measure_mono_null inter_subset_right (le_antisymm (hall y hy) bot_le)
      · rw [show C ∩ {y} = ∅ by
            ext z
            simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
            rintro hz rfl; exact hy hz, measure_empty]).le
  obtain ⟨y, hyC, hy_pos⟩ := hex_y
  have hle := hmin.le_apply hyC (measurableSet_singleton y)
  rw [hdiag y] at hle
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hδ).ne' hy_pos.ne').not_ge hle

end Witness

end ProbabilityTheory
