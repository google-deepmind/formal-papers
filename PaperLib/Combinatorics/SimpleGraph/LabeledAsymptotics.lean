/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LabeledConnected
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import PaperLib.Combinatorics.SetFamily.PairwiseIntersectionUnion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Enumeration of Labeled Simple Graphs

Off-diagonal second-order Bonferroni bounds, asymptotic density on labeled simple graphs on
`Fin n`, and the three classical labeled-graph counting asymptotics:

1. **Off-diagonal second Bonferroni inequality**: lower bounds on `#(s.biUnion S)` via `s.offDiag`.
2. **Asymptotic density**: `labeledGraphCount`, `AlmostAllIn`, `AlmostAll`, closure rules,
   little-o criteria, and polynomial-vs-exponential decay helpers.
3. **Disconnected graphs**: `d_n ~ n * 2 ^ (n - 1).choose 2` from Wilf's recurrence
   (`SimpleGraph.mul_labeledConnectedCount_add_sum_eq`), giving `almostAll_connected`.
4. **Bipartite graphs**: `labeledBipartiteCount n ≤ 2 ^ (n ^ 2 / 4 + n)`, giving
   `almostAll_not_isBipartite`.
5. **Graphs with twin vertices**: retraction counts `natCard_twinPair`, `natCard_twoTwinPairs`,
   asymptotic `tw_n ~ n.choose 2 * 2 ^ (n - 1).choose 2`, and `almostAll_twinFree`.
6. **Small-order and non-vacuity witnesses** on `Fin 2` and `Fin 3`.

## Main declarations

- `Finset.two_mul_sum_card_le_two_mul_card_biUnion_add_sum_offDiag`,
  `Finset.sum_card_sub_half_sum_offDiag_le_card_biUnion`,
  `Finset.sum_card_sub_sum_offDiag_le_card_biUnion`
- `SimpleGraph.labeledGraphCount`, `SimpleGraph.AlmostAllIn`, `SimpleGraph.AlmostAll` and API
- `SimpleGraph.tendsto_pow_mul_two_pow_neg_linear`, `SimpleGraph.tendsto_pow_div_two_pow`
- `SimpleGraph.labeledDisconnectedCount`, `SimpleGraph.tendsto_labeledDisconnectedCount_div`,
  `SimpleGraph.isEquivalent_labeledDisconnectedCount`, `SimpleGraph.almostAll_connected`
- `SimpleGraph.labeledBipartiteCount`, `SimpleGraph.labeledBipartiteCount_le`,
  `SimpleGraph.cast_labeledBipartiteCount_le`, `SimpleGraph.almostAll_not_isBipartite`
- `SimpleGraph.labeledWithTwinsCount`, `SimpleGraph.natCard_twinPair`,
  `SimpleGraph.natCard_twoTwinPairs`, `SimpleGraph.tendsto_labeledWithTwinsCount_div`,
  `SimpleGraph.isEquivalent_labeledWithTwinsCount`, `SimpleGraph.almostAll_twinFree`
- `SimpleGraph.labeledDisconnectedCount_two`, `SimpleGraph.labeledDisconnectedCount_three`,
  `SimpleGraph.labeledBipartiteCount_two`, `SimpleGraph.labeledWithTwinsCount_two`,
  `SimpleGraph.almostAll_true`, `SimpleGraph.not_almostAll_false`

## References

* Yuanming Luo, *Almost Every Graph Is Reconstructible from Its Token Graphs*, arXiv:2608.22094
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Off-Diagonal Second Bonferroni Inequality -/

namespace Finset

private lemma sum_offDiag_eq_sum_erase {ι M : Type*} [DecidableEq ι] [AddCommMonoid M]
    (s : Finset ι) (f : ι × ι → M) :
    ∑ p ∈ s.offDiag, f p = ∑ i ∈ s, ∑ j ∈ s.erase i, f (i, j) := by
  have hfilt : s.offDiag = (s ×ˢ s).filter (fun p : ι × ι ↦ p.1 ≠ p.2) := by
    ext ⟨i, j⟩; simp [mem_offDiag, and_assoc]
  rw [hfilt, sum_filter, sum_product]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_filter]; congr 1; ext j; simp [mem_erase, and_comm, ne_comm]

/-- Natural-number off-diagonal second Bonferroni inequality for a finite indexed family of
finsets: `2 * ∑ i ∈ s, #(S i) ≤ 2 * #(s.biUnion S) + ∑ p ∈ s.offDiag, #(S p.1 ∩ S p.2)`. -/
theorem two_mul_sum_card_le_two_mul_card_biUnion_add_sum_offDiag
    {ι α : Type*} [DecidableEq α] (s : Finset ι) (S : ι → Finset α) :
    2 * ∑ i ∈ s, #(S i) ≤ 2 * #(s.biUnion S) + ∑ p ∈ s.offDiag, #(S p.1 ∩ S p.2) := by
  classical
  rw [sum_offDiag_eq_sum_erase]
  exact two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase s S

/-- Real-valued second Bonferroni lower bound using the off-diagonal sum with factor `1 / 2`:
`(∑ i ∈ s, (#(S i) : ℝ)) - (∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ)) / 2 ≤ (#(s.biUnion S) : ℝ)`. -/
theorem sum_card_sub_half_sum_offDiag_le_card_biUnion
    {ι α : Type*} [DecidableEq α] (s : Finset ι) (S : ι → Finset α) :
    (∑ i ∈ s, (#(S i) : ℝ)) - (∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ)) / 2 ≤
      (#(s.biUnion S) : ℝ) := by
  have h : 2 * ∑ i ∈ s, (#(S i) : ℝ) ≤
      2 * (#(s.biUnion S) : ℝ) + ∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ) := by
    exact_mod_cast two_mul_sum_card_le_two_mul_card_biUnion_add_sum_offDiag s S
  linarith

/-- Real-valued second Bonferroni lower bound subtracting the full off-diagonal sum:
`(∑ i ∈ s, (#(S i) : ℝ)) - ∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ) ≤ (#(s.biUnion S) : ℝ)`. -/
theorem sum_card_sub_sum_offDiag_le_card_biUnion
    {ι α : Type*} [DecidableEq α] (s : Finset ι) (S : ι → Finset α) :
    (∑ i ∈ s, (#(S i) : ℝ)) - ∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ) ≤
      (#(s.biUnion S) : ℝ) := by
  have hhalf := sum_card_sub_half_sum_offDiag_le_card_biUnion s S
  have hnn : (0 : ℝ) ≤ ∑ p ∈ s.offDiag, (#(S p.1 ∩ S p.2) : ℝ) :=
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  linarith

end Finset

namespace SimpleGraph

open Filter Asymptotics
open scoped Topology Finset

/-! ### Asymptotic Density on Labeled Simple Graphs -/

/-- The number of labeled simple graphs on `Fin n` satisfying a graph property `P`. -/
noncomputable def labeledGraphCount (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) : ℕ :=
  Nat.card {G : SimpleGraph (Fin n) // P G}

/-- Definitional unfolding lemma for `SimpleGraph.labeledGraphCount`. -/
theorem labeledGraphCount_def (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    labeledGraphCount P n = Nat.card {G : SimpleGraph (Fin n) // P G} := rfl

/-- Pointwise equivalent graph properties on `Fin n` have equal labeled counts. -/
theorem labeledGraphCount_congr {P Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), P G ↔ Q G) :
    labeledGraphCount P n = labeledGraphCount Q n :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

/-- Every labeled simple graph on `Fin n` satisfies `True`, giving `2 ^ n.choose 2`. -/
@[simp]
theorem labeledGraphCount_true (n : ℕ) :
    labeledGraphCount (fun _ ↦ True) n = 2 ^ n.choose 2 := by
  rw [labeledGraphCount_def, Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial),
    natCard_simpleGraph, Fintype.card_fin]

/-- No labeled simple graph on `Fin n` satisfies `False`. -/
@[simp]
theorem labeledGraphCount_false (n : ℕ) : labeledGraphCount (fun _ ↦ False) n = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun x ↦ x.property⟩)

/-- The number of labeled simple graphs on `Fin n` satisfying `P` is at most `2 ^ n.choose 2`. -/
theorem labeledGraphCount_le_two_pow_choose_two
    (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    labeledGraphCount P n ≤ 2 ^ n.choose 2 := by
  classical
  rw [labeledGraphCount_def, ← card_simpleGraph_fin, ← Fintype.card_eq_nat_card]
  exact Fintype.card_subtype_le _

/-- Monotonicity of `SimpleGraph.labeledGraphCount` under pointwise implication on `Fin n`. -/
theorem labeledGraphCount_mono {P Q : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} {n : ℕ}
    (h : ∀ G : SimpleGraph (Fin n), P G → Q G) :
    labeledGraphCount P n ≤ labeledGraphCount Q n := by
  classical
  rw [labeledGraphCount_def, labeledGraphCount_def, ← Fintype.card_eq_nat_card,
    ← Fintype.card_eq_nat_card]
  exact Fintype.card_le_of_injective (fun G ↦ ⟨G.val, h G.val G.property⟩)
    (fun _ _ hEq ↦ Subtype.ext (by simpa using hEq))

/-- Partition identity inside a family `F`: splitting `F` by a predicate `H` and its negation
preserves the labeled graph count. -/
theorem labeledGraphCount_inter_add_sdiff (F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    labeledGraphCount (fun G ↦ F G ∧ H G) n + labeledGraphCount (fun G ↦ F G ∧ ¬ H G) n =
      labeledGraphCount F n := by
  classical
  rw [labeledGraphCount_def, labeledGraphCount_def, labeledGraphCount_def]
  have e : {G : SimpleGraph (Fin n) // F G ∧ H G} ⊕ {G : SimpleGraph (Fin n) // F G ∧ ¬ H G} ≃
      {G : SimpleGraph (Fin n) // F G} :=
    { toFun := Sum.elim (fun G ↦ ⟨G.val, G.property.1⟩) (fun G ↦ ⟨G.val, G.property.1⟩)
      invFun := fun G ↦ if hH : H G.val then Sum.inl ⟨G.val, G.property, hH⟩ else Sum.inr ⟨G.val,
          G.property, hH⟩
      left_inv := fun x ↦ by rcases x with ⟨_, _, hH⟩ | ⟨_, _, hH⟩ <;> simp [hH]
      right_inv := fun ⟨G, _⟩ ↦ by by_cases hH : H G <;> simp [hH] }
  rw [← Nat.card_sum, Nat.card_congr e]

/-- Complement partition identity: the counts of labeled graphs on `Fin n` satisfying `P` and `¬ P`
sum to `2 ^ n.choose 2`. -/
theorem labeledGraphCount_add_not (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    labeledGraphCount P n + labeledGraphCount (fun G ↦ ¬ P G) n = 2 ^ n.choose 2 := by
  have h := labeledGraphCount_inter_add_sdiff (fun _ ↦ True) P n
  rw [labeledGraphCount_congr (P := fun G ↦ True ∧ P G) (Q := P)
      (fun _ ↦ ⟨And.right, fun hp ↦ ⟨trivial, hp⟩⟩),
    labeledGraphCount_congr (P := fun G ↦ True ∧ ¬ P G) (Q := fun G ↦ ¬ P G)
      (fun _ ↦ ⟨And.right, fun hp ↦ ⟨trivial, hp⟩⟩),
    labeledGraphCount_true] at h
  exact h

private lemma labeledGraphCount_eq_card_filter (P : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ)
    [DecidablePred (fun G : SimpleGraph (Fin n) ↦ P G)] :
    labeledGraphCount P n = #(Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ P G)) := by
  rw [labeledGraphCount_def, ← Fintype.card_eq_nat_card, Fintype.card_subtype]

/-- Relative asymptotic density one: almost all labeled simple graphs in `F` satisfy `H` if
`|F_n ∩ H_n| / |F_n| → 1` as `n → ∞`. -/
def AlmostAllIn (F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop :=
  Tendsto (fun n ↦ (labeledGraphCount (fun G ↦ F G ∧ H G) n : ℝ) / (labeledGraphCount F n : ℝ))
    atTop (nhds 1)

/-- Definitional unfolding lemma for `SimpleGraph.AlmostAllIn`. -/
theorem almostAllIn_def (F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    AlmostAllIn F H =
      Tendsto
        (fun n ↦ (labeledGraphCount (fun G ↦ F G ∧ H G) n : ℝ) / (labeledGraphCount F n : ℝ))
        atTop (nhds 1) := rfl

/-- Characterization of `SimpleGraph.AlmostAllIn` as a limit of labeled graph count ratios. -/
theorem almostAllIn_iff {F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} :
    AlmostAllIn F H ↔
      Tendsto
        (fun n ↦ (labeledGraphCount (fun G ↦ F G ∧ H G) n : ℝ) / (labeledGraphCount F n : ℝ))
        atTop (nhds 1) := Iff.rfl

/-- If almost all graphs in `F` satisfy `H`, then `F` is eventually nonempty on `Fin n`. -/
theorem AlmostAllIn.eventually_pos {F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h : AlmostAllIn F H) : ∀ᶠ n in atTop, 0 < labeledGraphCount F n := by
  refine ((almostAllIn_iff.mp h).eventually (Ioi_mem_nhds zero_lt_one)).mono fun n hn ↦ ?_
  by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hn

/-- Little-o criterion for `SimpleGraph.AlmostAllIn`: if `F` is eventually nonempty and
`|F_n \ H_n| = o(|F_n|)`, then almost all graphs in `F` satisfy `H`. -/
theorem almostAllIn_of_isLittleO_sdiff {F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hF : ∀ᶠ n in atTop, 0 < labeledGraphCount F n)
    (ho : (fun n ↦ (labeledGraphCount (fun G ↦ F G ∧ ¬ H G) n : ℝ)) =o[atTop]
      fun n ↦ (labeledGraphCount F n : ℝ)) : AlmostAllIn F H := by
  rw [almostAllIn_iff]
  have hsub : Tendsto
      (fun n ↦ 1 - (labeledGraphCount (fun G ↦ F G ∧ ¬ H G) n : ℝ) / (labeledGraphCount F n : ℝ))
      atTop (nhds 1) := by simpa using tendsto_const_nhds.sub ho.tendsto_div_nhds_zero
  refine hsub.congr' (hF.mono fun n hn ↦ ?_)
  have hn' : (labeledGraphCount F n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hadd : (labeledGraphCount (fun G ↦ F G ∧ H G) n : ℝ) +
      (labeledGraphCount (fun G ↦ F G ∧ ¬ H G) n : ℝ) = (labeledGraphCount F n : ℝ) := by
    exact_mod_cast labeledGraphCount_inter_add_sdiff F H n
  field_simp [hn']; linarith

/-- Pointwise implication on an eventually nonempty family `F` implies `AlmostAllIn F H`. -/
theorem almostAllIn_of_imp {F H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (hF : ∀ᶠ n in atTop, 0 < labeledGraphCount F n)
    (h : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), F G → H G) : AlmostAllIn F H := by
  rw [almostAllIn_iff]
  refine tendsto_const_nhds.congr' (hF.mono fun n hn ↦ ?_)
  dsimp only
  have hn' : (labeledGraphCount F n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [labeledGraphCount_congr (P := fun G ↦ F G ∧ H G) (Q := F)
    (fun G ↦ ⟨And.left, fun hG ↦ ⟨hG, h G hG⟩⟩), div_self hn']

/-- Monotonicity of `SimpleGraph.AlmostAllIn` in the target property. -/
theorem almostAllIn_mono {F H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAllIn F H₁)
    (himp : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), F G → H₁ G → H₂ G) : AlmostAllIn F H₂ := by
  have hF := h₁.eventually_pos
  rw [almostAllIn_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (Eventually.of_forall fun n ↦ by
      gcongr; exact labeledGraphCount_mono fun G hG ↦ ⟨hG.1, himp G hG.1 hG.2⟩)
    (hF.mono fun n hn ↦ by
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast labeledGraphCount_mono fun G (hG : F G ∧ H₂ G) ↦ hG.1)

/-- Finite intersection closure for `SimpleGraph.AlmostAllIn`. -/
theorem almostAllIn_inter {F H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAllIn F H₁) (h₂ : AlmostAllIn F H₂) :
    AlmostAllIn F (fun G ↦ H₁ G ∧ H₂ G) := by
  have hF := h₁.eventually_pos
  rw [almostAllIn_iff] at h₁ h₂ ⊢
  have hlower : Tendsto
      (fun n ↦ (labeledGraphCount (fun G ↦ F G ∧ H₁ G) n : ℝ) / (labeledGraphCount F n : ℝ) +
        (labeledGraphCount (fun G ↦ F G ∧ H₂ G) n : ℝ) / (labeledGraphCount F n : ℝ) - 1)
      atTop (nhds (1 + 1 - 1)) := (h₁.add h₂).sub tendsto_const_nhds
  norm_num at hlower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_
    (hF.mono fun n hn ↦ by
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact_mod_cast labeledGraphCount_mono fun G (hG : F G ∧ (H₁ G ∧ H₂ G)) ↦ hG.1)
  refine hF.mono fun n hn ↦ ?_
  set cF := labeledGraphCount F n
  set c1 := labeledGraphCount (fun G ↦ F G ∧ H₁ G) n
  set c2 := labeledGraphCount (fun G ↦ F G ∧ H₂ G) n
  set c12 := labeledGraphCount (fun G ↦ F G ∧ (H₁ G ∧ H₂ G)) n
  have h1 := labeledGraphCount_inter_add_sdiff F H₁ n
  have h2 := labeledGraphCount_inter_add_sdiff F H₂ n
  have h12 := labeledGraphCount_inter_add_sdiff F (fun G ↦ H₁ G ∧ H₂ G) n
  have hunion : labeledGraphCount (fun G ↦ F G ∧ ¬ (H₁ G ∧ H₂ G)) n ≤
      labeledGraphCount (fun G ↦ F G ∧ ¬ H₁ G) n + labeledGraphCount (fun G ↦ F G ∧ ¬ H₂ G) n := by
    classical
    rw [labeledGraphCount_eq_card_filter, labeledGraphCount_eq_card_filter,
      labeledGraphCount_eq_card_filter]
    refine (Finset.card_le_card fun G hG ↦ ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hG ⊢
    by_cases hH₁ : H₁ G
    · exact Or.inr ⟨hG.1, fun hH₂ ↦ hG.2 ⟨hH₁, hH₂⟩⟩
    · exact Or.inl ⟨hG.1, hH₁⟩
  have hleR : (c1 : ℝ) + (c2 : ℝ) ≤ (c12 : ℝ) + (cF : ℝ) := by
    exact_mod_cast (by omega : c1 + c2 ≤ c12 + cF)
  have hcF : (0 : ℝ) < (cF : ℝ) := Nat.cast_pos.mpr hn
  have hdiv := div_le_div_of_nonneg_right
    (by linarith : (c1 : ℝ) + (c2 : ℝ) - (cF : ℝ) ≤ (c12 : ℝ)) hcF.le
  simpa [add_div, sub_div, div_self hcF.ne'] using hdiv

/-- Global asymptotic density one: almost all labeled simple graphs satisfy `H` if the fraction
of labeled simple graphs on `Fin n` satisfying `H` tends to `1` as `n → ∞`. -/
def AlmostAll (H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) : Prop :=
  AlmostAllIn (fun _ ↦ True) H

/-- Definitional unfolding lemma for `SimpleGraph.AlmostAll`. -/
theorem almostAll_def (H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    AlmostAll H = AlmostAllIn (fun _ ↦ True) H := rfl

/-- Characterization of `SimpleGraph.AlmostAll` via the ratio `|H_n| / 2 ^ n.choose 2`. -/
theorem almostAll_iff {H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop} :
    AlmostAll H ↔
      Tendsto (fun n ↦ (labeledGraphCount H n : ℝ) / (2 : ℝ) ^ n.choose 2) atTop (nhds 1) := by
  rw [almostAll_def, almostAllIn_iff]
  refine tendsto_congr fun n ↦ ?_
  rw [labeledGraphCount_congr (Q := H) (fun _ ↦ ⟨And.right, fun h ↦ ⟨trivial, h⟩⟩),
    labeledGraphCount_true]
  push_cast; rfl

/-- Little-o criterion for `SimpleGraph.AlmostAll`: if the count of labeled graphs on `Fin n`
failing `H` is `o(2 ^ n.choose 2)`, then almost all labeled graphs satisfy `H`. -/
theorem almostAll_of_isLittleO_not {H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (ho : (fun n ↦ (labeledGraphCount (fun G ↦ ¬ H G) n : ℝ)) =o[atTop]
      fun n ↦ (2 : ℝ) ^ n.choose 2) : AlmostAll H := by
  refine almostAllIn_of_isLittleO_sdiff
    (Eventually.of_forall fun n ↦ by rw [labeledGraphCount_true]; exact Nat.two_pow_pos _) ?_
  refine ho.congr (fun n ↦ ?_) (fun n ↦ by rw [labeledGraphCount_true]; push_cast; rfl)
  congr 1
  exact labeledGraphCount_congr (Q := fun G ↦ True ∧ ¬ H G)
    fun _ ↦ ⟨fun h ↦ ⟨trivial, h⟩, And.right⟩

/-- Monotonicity of `SimpleGraph.AlmostAll` under pointwise implication. -/
theorem almostAll_mono {H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAll H₁) (himp : ∀ {n : ℕ} (G : SimpleGraph (Fin n)), H₁ G → H₂ G) :
    AlmostAll H₂ := almostAllIn_mono h₁ fun G _ hG ↦ himp G hG

/-- Finite intersection closure for `SimpleGraph.AlmostAll`. -/
theorem almostAll_inter {H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAll H₁) (h₂ : AlmostAll H₂) : AlmostAll (fun G ↦ H₁ G ∧ H₂ G) :=
  almostAllIn_inter h₁ h₂

/-- Non-vacuity witness: almost all labeled simple graphs satisfy `True`. -/
theorem almostAll_true : AlmostAll (fun _ ↦ True) :=
  almostAllIn_of_imp
    (Eventually.of_forall fun n ↦ by rw [labeledGraphCount_true]; exact Nat.two_pow_pos _)
    fun _ _ ↦ trivial

/-- Non-tautology witness: it is not true that almost all labeled simple graphs satisfy `False`. -/
theorem not_almostAll_false : ¬ AlmostAll (fun _ ↦ False) := by
  rw [almostAll_iff]; intro h
  have h0 : Tendsto (fun n : ℕ ↦ (labeledGraphCount (fun _ ↦ False) n : ℝ) / (2 : ℝ) ^ n.choose 2)
      atTop (nhds 0) := by simp [labeledGraphCount_false]
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique h h0
  norm_num at h10

/-! ### Polynomial-versus-Exponential Decay Helpers -/

/-- Any polynomial growth `(n : ℝ) ^ k` is defeated by exponential decay `2 ^ (-(c * n))` for
every `c > 0`. -/
theorem tendsto_pow_mul_two_pow_neg_linear (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (2 : ℝ) ^ (-(c * (n : ℝ)))) atTop (nhds 0) := by
  have hb : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  refine ((isLittleO_pow_exp_pos_mul_atTop k hb).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [div_eq_mul_inv, ← Real.exp_neg, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2; ring

/-- For every `k : ℕ`, `(n : ℝ) ^ k / (2 : ℝ) ^ n → 0` as `n → ∞`. -/
theorem tendsto_pow_div_two_pow (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k / (2 : ℝ) ^ n) atTop (nhds 0) := by
  refine (tendsto_pow_mul_two_pow_neg_linear k zero_lt_one).congr fun n ↦ ?_
  rw [one_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, div_eq_mul_inv]

private lemma almostAll_of_tendsto_not_div {H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h : Tendsto (fun n ↦ (labeledGraphCount (fun G ↦ ¬ H G) n : ℝ) / (2 : ℝ) ^ n.choose 2)
      atTop (nhds 0)) : AlmostAll H :=
  almostAll_of_isLittleO_not <| (isLittleO_iff_tendsto' <| Eventually.of_forall fun n h0 ↦
    False.elim ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n.choose 2).ne' h0)).mpr h

private lemma tendsto_const_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ ↦ c / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have h := (tendsto_pow_div_two_pow 0).const_mul c
  rw [mul_zero] at h; exact h.congr fun n ↦ by simp [div_eq_mul_inv]

private lemma tendsto_one_div_nat : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr fun _ ↦ (one_div _).symm

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd]

private lemma choose_two_le_sq_real (n : ℕ) : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  exact_mod_cast (by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)) : n.choose 2 ≤ n ^ 2)

private lemma choose_two_eq_sub_one_add {n : ℕ} (hn : 1 ≤ n) :
    n.choose 2 = (n - 1).choose 2 + (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.succ_sub_one, add_comm]

private lemma two_pow_eq_two_mul_pred {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
  have h : n = 1 + (n - 1) := by omega
  conv_lhs => rw [h, pow_add, pow_one]

private lemma two_pow_eq_four_mul_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ n = 4 * (2 : ℝ) ^ (n - 2) := by
  have h : n = 2 + (n - 2) := by omega
  conv_lhs => rw [h, pow_add]; norm_num

private lemma two_pow_choose_pred_div {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (n - 1).choose 2 / (2 : ℝ) ^ n.choose 2 = 2 / (2 : ℝ) ^ n := by
  rw [choose_two_eq_sub_one_add hn, pow_add, two_pow_eq_two_mul_pred hn]
  have h1 : (2 : ℝ) ^ (n - 1).choose 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma two_pow_choose_sub_two_div {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 2).choose 2 / (2 : ℝ) ^ (n - 1).choose 2 = 4 / (2 : ℝ) ^ n := by
  have hch : (n - 1).choose 2 = (n - 2).choose 2 + (n - 2) := by
    simpa [Nat.sub_sub] using choose_two_eq_sub_one_add (n := n - 1) (by omega)
  rw [hch, pow_add, two_pow_eq_four_mul_sub_two hn]
  have h1 : (2 : ℝ) ^ (n - 2).choose 2 ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (n - 2) ≠ 0 := by positivity
  field_simp [h1, h2]

private lemma card_subtype_not_mem_fin {n : ℕ} (s : Finset (Fin n)) :
    Fintype.card {w : Fin n // w ∉ s} = n - #s := by
  classical
  have h1 : Fintype.card {w : Fin n // w ∉ s} = #(sᶜ) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mpr hv⟩
        invFun := fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_compl.mp hv⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h1, Finset.card_compl, Fintype.card_fin]

/-! ### Disconnected Labeled Graph Asymptotics -/

/-- The number of labeled disconnected simple graphs on `Fin n`. -/
noncomputable def labeledDisconnectedCount (n : ℕ) : ℕ :=
  labeledGraphCount (fun G ↦ ¬ G.Connected) n

/-- Definitional unfolding lemma for `SimpleGraph.labeledDisconnectedCount`. -/
theorem labeledDisconnectedCount_def (n : ℕ) :
    labeledDisconnectedCount n = labeledGraphCount (fun G ↦ ¬ G.Connected) n := rfl

/-- Complement partition identity between disconnected and connected labeled simple graphs on
`Fin n`. -/
theorem labeledDisconnectedCount_add_labeledConnectedCount (n : ℕ) :
    labeledDisconnectedCount n + labeledConnectedCount n = 2 ^ n.choose 2 := by
  rw [labeledDisconnectedCount_def, add_comm]
  exact labeledGraphCount_add_not (fun G ↦ G.Connected) n

private lemma choose_two_add_choose_two_add_le {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n - 3) :
    k.choose 2 + (n - k).choose 2 + (2 * n - 8) ≤ (n - 1).choose 2 := by
  have h1 := two_mul_choose_two k
  have h2 := two_mul_choose_two (n - k)
  have h3 := two_mul_choose_two (n - 1)
  rw [Nat.sub_sub] at h3
  have hdiff : (0 : ℤ) ≤ ((k : ℤ) - 3) * ((n : ℤ) - 3 - k) := mul_nonneg (by omega) (by omega)
  have hk1 : 1 ≤ k := by omega
  have hkn' : k ≤ n := by omega
  have hnk1 : 1 ≤ n - k := by omega
  have hn2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hn8 : 8 ≤ 2 * n := by omega
  zify [hk1, hkn', hnk1, hn2, hn1, hn8] at h1 h2 h3 ⊢; nlinarith

private lemma labeledDisconnectedCount_nat_bounds {n : ℕ} (hn : 6 ≤ n) :
    n * (n - 1) * labeledConnectedCount (n - 1) ≤ n * labeledDisconnectedCount n ∧
    n * labeledDisconnectedCount n ≤
      n * (n - 1) * labeledConnectedCount (n - 1) + n * 2 ^ (n - 1).choose 2 +
      2 * (n * n * n) * 2 ^ (n - 2).choose 2 +
      n * 2 ^ n * 2 ^ ((n - 1).choose 2 - (2 * n - 8)) := by
  set f : ℕ → ℕ := fun k ↦ n.choose k * k * labeledConnectedCount k * 2 ^ (n - k).choose 2
  have hmul : n * labeledDisconnectedCount n = ∑ k ∈ Finset.Icc 1 (n - 1), f k := by
    have hwilf : n * labeledConnectedCount n + ∑ k ∈ Finset.Icc 1 (n - 1), f k =
        n * 2 ^ n.choose 2 := mul_labeledConnectedCount_add_sum_eq (r := n) (by omega)
    have hpart : n * labeledDisconnectedCount n + n * labeledConnectedCount n =
        n * 2 ^ n.choose 2 := by rw [← mul_add, labeledDisconnectedCount_add_labeledConnectedCount]
    omega
  have hsum : n * labeledDisconnectedCount n =
      f (n - 1) + f 1 + f 2 + f (n - 2) + ∑ k ∈ Finset.Icc 3 (n - 3), f k := by
    have hsplit : Finset.Icc 1 (n - 1) =
        insert (n - 1) (insert 1 (insert 2 (insert (n - 2) (Finset.Icc 3 (n - 3))))) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hmul, hsplit, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert]
    · ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hfn1 : f (n - 1) = n * (n - 1) * labeledConnectedCount (n - 1) := by
    simp [f, Nat.choose_symm (by omega : 1 ≤ n), show n - (n - 1) = 1 by omega]
  have hf1 : f 1 = n * 2 ^ (n - 1).choose 2 := by
    simp [f, Nat.choose_one_right, labeledConnectedCount_one]
  have hf2 : f 2 ≤ n * n * n * 2 ^ (n - 2).choose 2 := by
    have hle : n.choose 2 * 2 ≤ n * n * n := by
      rw [mul_comm, two_mul_choose_two]
      exact (Nat.mul_le_mul_left n (Nat.sub_le n 1)).trans (Nat.le_mul_of_pos_right _ (by omega))
    simpa only [f, labeledConnectedCount_two, mul_one] using
      Nat.mul_le_mul_right (2 ^ (n - 2).choose 2) hle
  have hfn2 : f (n - 2) ≤ n * n * n * 2 ^ (n - 2).choose 2 := by
    have hcoef : n.choose 2 * (n - 2) * 2 ≤ n * n * n := by
      rw [show n.choose 2 * (n - 2) * 2 = (2 * n.choose 2) * (n - 2) by ring, two_mul_choose_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le _ _)) (Nat.sub_le _ _)
    calc f (n - 2) = n.choose 2 * (n - 2) * 2 * labeledConnectedCount (n - 2) := by
          simp only [f, Nat.choose_symm (by omega : 2 ≤ n), show n - (n - 2) = 2 by omega,
            show (2 : ℕ).choose 2 = 1 by decide, pow_one]; ring
      _ ≤ n * n * n * 2 ^ (n - 2).choose 2 :=
          Nat.mul_le_mul hcoef (labeledConnectedCount_le_two_pow_choose_two (n - 2))
  have hmid : ∑ k ∈ Finset.Icc 3 (n - 3), f k ≤
      n * 2 ^ n * 2 ^ ((n - 1).choose 2 - (2 * n - 8)) := by
    calc ∑ k ∈ Finset.Icc 3 (n - 3), f k
        ≤ ∑ k ∈ Finset.Icc 3 (n - 3), n.choose k * (n * 2 ^ ((n - 1).choose 2 - (2 * n - 8))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rcases Finset.mem_Icc.mp hk with ⟨hk3, hkn⟩
          have hexp : k.choose 2 + (n - k).choose 2 ≤ (n - 1).choose 2 - (2 * n - 8) := by
            have := choose_two_add_choose_two_add_le hk3 hkn; omega
          have hk_le : k ≤ n := by omega
          have hc_le := labeledConnectedCount_le_two_pow_choose_two k
          calc f k ≤ n.choose k * n * 2 ^ k.choose 2 * 2 ^ (n - k).choose 2 := by
                dsimp only [f]; gcongr
            _ = n.choose k * (n * 2 ^ (k.choose 2 + (n - k).choose 2)) := by rw [pow_add]; ring
            _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (by norm_num) hexp))
      _ = (∑ k ∈ Finset.Icc 3 (n - 3), n.choose k) *
            (n * 2 ^ ((n - 1).choose 2 - (2 * n - 8))) := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ n * (n * 2 ^ ((n - 1).choose 2 - (2 * n - 8))) := by
          refine Nat.mul_le_mul_right _ ?_; rw [← Nat.sum_range_choose n]
          exact Finset.sum_le_sum_of_subset fun k hk ↦
            Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hk).2; omega)
      _ = n * 2 ^ n * 2 ^ ((n - 1).choose 2 - (2 * n - 8)) := by ring
  have h2mul : 2 * (n * n * n) * 2 ^ (n - 2).choose 2 =
      n * n * n * 2 ^ (n - 2).choose 2 + n * n * n * 2 ^ (n - 2).choose 2 := by ring
  exact ⟨by omega, by omega⟩

private noncomputable def disconnectedTail (n : ℕ) : ℝ :=
  1 / (n : ℝ) + 8 * ((n : ℝ) / (2 : ℝ) ^ n) + 256 / (2 : ℝ) ^ n

private lemma tendsto_disconnectedTail : Tendsto disconnectedTail atTop (nhds 0) := by
  have h2 : Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    simpa using (tendsto_pow_div_two_pow 1).const_mul (8 : ℝ)
  unfold disconnectedTail
  simpa only [add_zero] using (tendsto_one_div_nat.add h2).add (tendsto_const_div_two_pow 256)

private lemma labeledDisconnectedCount_ratio_bounds {n : ℕ} (hn : 6 ≤ n) :
    ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
        ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2) ≤
      (labeledDisconnectedCount n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) ∧
    (labeledDisconnectedCount n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) ≤
      ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
        ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2) +
        disconnectedTail n := by
  obtain ⟨hlo, hhi⟩ := labeledDisconnectedCount_nat_bounds hn
  set D : ℝ := (n : ℝ) * (n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1).choose 2 := by positivity
  have hD_pos : (0 : ℝ) < D := by positivity
  have hratio_eq :
      (labeledDisconnectedCount n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) =
        ((n * labeledDisconnectedCount n : ℕ) : ℝ) / D := by
    dsimp only [D]; push_cast; field_simp [hn_pos.ne', h2_pos.ne']
  constructor
  · rw [hratio_eq]
    have hloR : ((n * (n - 1) * labeledConnectedCount (n - 1) : ℕ) : ℝ) ≤
        ((n * labeledDisconnectedCount n : ℕ) : ℝ) := by exact_mod_cast hlo
    refine le_trans ?_ (div_le_div_of_nonneg_right hloR hD_pos.le)
    dsimp only [D]; push_cast; field_simp [hn_pos.ne', h2_pos.ne']; exact le_rfl
  · have hch_step : (n - 1).choose 2 = (n - 2).choose 2 + (n - 2) := by
      simpa [Nat.sub_sub] using choose_two_eq_sub_one_add (n := n - 1) (by omega)
    have hpow_mid : (2 : ℝ) ^ (n - 1).choose 2 =
        (2 : ℝ) ^ ((n - 1).choose 2 - (2 * n - 8)) * (2 : ℝ) ^ (2 * n - 8) := by
      have hle : 2 * n - 8 ≤ (n - 1).choose 2 := by
        have := choose_two_add_choose_two_add_le (n := n) (k := 3) le_rfl (by omega); omega
      rw [← pow_add, Nat.sub_add_cancel hle]
    have h2_2n8 : (2 : ℝ) ^ (2 * n - 8) * 256 = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ 8 by norm_num, ← pow_add, ← pow_add]; congr 1; omega
    have hhiR : ((n * labeledDisconnectedCount n : ℕ) : ℝ) ≤
        ((n * (n - 1) * labeledConnectedCount (n - 1) + n * 2 ^ (n - 1).choose 2 +
          2 * (n * n * n) * 2 ^ (n - 2).choose 2 +
          n * 2 ^ n * 2 ^ ((n - 1).choose 2 - (2 * n - 8)) : ℕ) : ℝ) := by exact_mod_cast hhi
    rw [hratio_eq]
    refine (div_le_div_of_nonneg_right hhiR hD_pos.le).trans ?_
    push_cast
    have hlead : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (labeledConnectedCount (n - 1) : ℝ) / D =
        ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
          ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2) := by
      dsimp only [D]; field_simp [hn_pos.ne', h2_pos.ne']
    have ht1 : (n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 / D = 1 / (n : ℝ) := by
      dsimp only [D]; field_simp [hn_pos.ne', h2_pos.ne']
    have ht2 : 2 * ((n : ℝ) * (n : ℝ) * (n : ℝ)) * (2 : ℝ) ^ (n - 2).choose 2 / D =
        8 * ((n : ℝ) / (2 : ℝ) ^ n) := by
      dsimp only [D]; rw [hch_step, pow_add, two_pow_eq_four_mul_sub_two (n := n) (by omega)]
      field_simp [hn_pos.ne']; ring
    have ht3 : (n : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ ((n - 1).choose 2 - (2 * n - 8)) / D ≤
        256 / (2 : ℝ) ^ n := by
      have heq : (n : ℝ) * (2 : ℝ) ^ n * (2 : ℝ) ^ ((n - 1).choose 2 - (2 * n - 8)) / D =
          256 / ((n : ℝ) * (2 : ℝ) ^ n) := by
        dsimp only [D]; rw [hpow_mid]
        have h1 : (2 : ℝ) ^ ((n - 1).choose 2 - (2 * n - 8)) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (2 * n - 8) ≠ 0 := by positivity
        have h3 : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hn_pos.ne', h1, h2, h3]; linarith [h2_2n8]
      rw [heq]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast (by omega : 1 ≤ n)))
    simp only [add_div, disconnectedTail]; linarith

/-- Almost all labeled simple graphs are connected. -/
theorem almostAll_connected : AlmostAll (fun G ↦ G.Connected) := by
  refine almostAll_of_isLittleO_not ?_
  rw [isLittleO_iff_tendsto' (Eventually.of_forall fun n h ↦
    False.elim ((by positivity : (0 : ℝ) < (2 : ℝ) ^ n.choose 2).ne' h))]
  have hupper : Tendsto (fun n : ℕ ↦ (1 + disconnectedTail n) * (2 * ((n : ℝ) / (2 : ℝ) ^ n)))
      atTop (nhds 0) := by
    have h1 := tendsto_const_nhds (x := (1 : ℝ)).add tendsto_disconnectedTail
    have h2 : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
      simpa using (tendsto_pow_div_two_pow 1).const_mul (2 : ℝ)
    simpa using h1.mul h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 6] with n hn
  have hbd := (labeledDisconnectedCount_ratio_bounds hn).2
  have hc_le : (labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast labeledConnectedCount_le_two_pow_choose_two (n - 1)
  have hfrac_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast Nat.sub_le n 1
  have hprod_le : ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
      ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hc_le (by positivity)).trans (by linarith)
  have hrewrite :
      (labeledGraphCount (fun G ↦ ¬ G.Connected) n : ℝ) / (2 : ℝ) ^ n.choose 2 =
        (labeledDisconnectedCount n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) *
          (2 * ((n : ℝ) / (2 : ℝ) ^ n)) := by
    rw [← labeledDisconnectedCount_def, choose_two_eq_sub_one_add (n := n) (by omega), pow_add,
      two_pow_eq_two_mul_pred (n := n) (by omega)]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  rw [hrewrite]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- The ratio of labeled disconnected simple graphs on `Fin n` to `n * 2 ^ (n - 1).choose 2`
tends to `1` as `n → ∞`. -/
theorem tendsto_labeledDisconnectedCount_div :
    Tendsto (fun n ↦ (labeledDisconnectedCount n : ℝ) / ((n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2))
      atTop (nhds 1) := by
  have hconn_shift :
      Tendsto (fun n ↦ (labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2)
        atTop (nhds 1) := (almostAll_iff.mp almostAll_connected).comp (tendsto_sub_atTop_nat 1)
  have hfrac : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (nhds 1) := by
    refine (by simpa using tendsto_const_nhds.sub tendsto_one_div_nat :
      Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / (n : ℝ)) atTop (nhds 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Nat.cast_sub hn, Nat.cast_one]; field_simp [hn0]
  have hlower : Tendsto
      (fun n ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
        ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2))
      atTop (nhds 1) := by simpa using hfrac.mul hconn_shift
  have hupper : Tendsto
      (fun n ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ) *
        ((labeledConnectedCount (n - 1) : ℝ) / (2 : ℝ) ^ (n - 1).choose 2) + disconnectedTail n)
      atTop (nhds 1) := by simpa using hlower.add tendsto_disconnectedTail
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (by filter_upwards [eventually_ge_atTop 6] with n hn
        exact (labeledDisconnectedCount_ratio_bounds hn).1)
    (by filter_upwards [eventually_ge_atTop 6] with n hn
        exact (labeledDisconnectedCount_ratio_bounds hn).2)

/-- Asymptotic equivalence: the number of labeled disconnected simple graphs on `Fin n` is
asymptotically equivalent to `n * 2 ^ (n - 1).choose 2`. -/
theorem isEquivalent_labeledDisconnectedCount :
    (fun n ↦ (labeledDisconnectedCount n : ℝ)) ~[atTop]
      fun n ↦ (n : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr tendsto_labeledDisconnectedCount_div
  filter_upwards [eventually_ge_atTop 1] with n hn; positivity

/-! ### Bipartite Labeled Graph Upper Bound -/

/-- The number of labeled bipartite simple graphs on `Fin n`. -/
noncomputable def labeledBipartiteCount (n : ℕ) : ℕ :=
  labeledGraphCount (fun G ↦ G.IsBipartite) n

/-- Definitional unfolding lemma for `SimpleGraph.labeledBipartiteCount`. -/
theorem labeledBipartiteCount_def (n : ℕ) :
    labeledBipartiteCount n = labeledGraphCount (fun G ↦ G.IsBipartite) n := rfl

private lemma mul_sub_le_sq_div_four {n k : ℕ} (hk : k ≤ n) : k * (n - k) ≤ n ^ 2 / 4 := by
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  have hsq : (0 : ℤ) ≤ ((n : ℤ) - 2 * (k : ℤ)) ^ 2 := sq_nonneg _
  zify [hk]; nlinarith

/-- Universal upper bound on the number of labeled bipartite simple graphs on `Fin n`:
`labeledBipartiteCount n ≤ 2 ^ (n ^ 2 / 4 + n)`. -/
theorem labeledBipartiteCount_le (n : ℕ) :
    labeledBipartiteCount n ≤ 2 ^ (n ^ 2 / 4 + n) := by
  classical
  let bipWith (A : Finset (Fin n)) : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ ∀ u v, G.Adj u v → (u ∈ A ∧ v ∉ A) ∨ (u ∉ A ∧ v ∈ A)
  have hsub : Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G.IsBipartite) ⊆
      Finset.univ.biUnion bipWith := by
    intro G hG
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hG).2
    refine Finset.mem_biUnion.mpr ⟨Finset.univ.filter (fun v : Fin n ↦ c v = 0),
      Finset.mem_univ _, ?_⟩
    simp only [bipWith, Finset.mem_filter, Finset.mem_univ, true_and]
    intro u v huv
    have hne : c u ≠ c v := hc huv
    by_cases hu : c u = 0
    · exact Or.inl ⟨hu, fun hv ↦ hne (hu.trans hv.symm)⟩
    · refine Or.inr ⟨hu, ?_⟩
      by_contra hv
      have hu' : (c u).val ≠ 0 := fun h ↦ hu (Fin.ext h)
      have hv' : (c v).val ≠ 0 := fun h ↦ hv (Fin.ext h)
      exact hne (Fin.ext (by have := (c u).isLt; have := (c v).isLt; omega))
  have hcard_bipWith : ∀ A : Finset (Fin n), #(bipWith A) ≤ 2 ^ (n ^ 2 / 4) := fun A ↦ by
    let φ : {G : SimpleGraph (Fin n) // G ∈ bipWith A} → (A → {v : Fin n // v ∉ A} → Bool) :=
      fun G u v ↦ decide (G.val.Adj u.val v.val)
    have hφ_inj : Function.Injective φ := fun G₁ G₂ hEq ↦ Subtype.ext <| by
      ext u v
      have hG₁ := (Finset.mem_filter.mp G₁.property).2; have hG₂ :=
          (Finset.mem_filter.mp G₂.property).2
      by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
      · exact ⟨fun h ↦ by rcases hG₁ u v h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction,
          fun h ↦ by rcases hG₂ u v h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction⟩
      · simpa [φ] using congrFun (congrFun hEq ⟨u, hu⟩) ⟨v, hv⟩
      · rw [adj_comm, G₂.val.adj_comm]; simpa [φ] using congrFun (congrFun hEq ⟨v, hv⟩) ⟨u, hu⟩
      · exact ⟨fun h ↦ by rcases hG₁ u v h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction,
          fun h ↦ by rcases hG₂ u v h with ⟨_, _⟩ | ⟨_, _⟩ <;> contradiction⟩
    have hle_card : #(bipWith A) ≤ 2 ^ (#A * (n - #A)) := by
      rw [← Fintype.card_coe]
      refine (Fintype.card_le_of_injective φ hφ_inj).trans_eq ?_
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
        card_subtype_not_mem_fin, ← pow_mul, mul_comm]
    exact hle_card.trans (Nat.pow_le_pow_right (by norm_num)
      (mul_sub_le_sq_div_four (by simpa using Finset.card_le_univ A)))
  rw [labeledBipartiteCount_def, labeledGraphCount_eq_card_filter]
  calc #(Finset.univ.filter (fun G : SimpleGraph (Fin n) ↦ G.IsBipartite))
      ≤ #(Finset.univ.biUnion bipWith) := Finset.card_le_card hsub
    _ ≤ ∑ A : Finset (Fin n), #(bipWith A) := Finset.card_biUnion_le
    _ ≤ ∑ _A : Finset (Fin n), 2 ^ (n ^ 2 / 4) := Finset.sum_le_sum fun A _ ↦ hcard_bipWith A
    _ = 2 ^ (n ^ 2 / 4 + n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin, smul_eq_mul,
          ← pow_add, add_comm]

/-- Real-exponent upper bound on the number of labeled bipartite simple graphs on `Fin n`:
`(labeledBipartiteCount n : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / 4 + n)`. -/
theorem cast_labeledBipartiteCount_le (n : ℕ) :
    (labeledBipartiteCount n : ℝ) ≤ (2 : ℝ) ^ (((n : ℝ) ^ 2) / 4 + (n : ℝ)) := by
  have hnat : (labeledBipartiteCount n : ℝ) ≤ (2 : ℝ) ^ ((n ^ 2 / 4 + n : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast labeledBipartiteCount_le n
  refine hnat.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  push_cast
  have hdiv : ((n ^ 2 / 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 / 4 := by
    rw [le_div_iff₀ (by norm_num)]; exact_mod_cast Nat.div_mul_le_self (n ^ 2) 4
  linarith

/-- Almost all labeled simple graphs are nonbipartite. -/
theorem almostAll_not_isBipartite : AlmostAll (fun G ↦ ¬ G.IsBipartite) := by
  refine almostAll_of_tendsto_not_div <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (tendsto_const_div_two_pow 1)
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 10] with n hn
  rw [labeledGraphCount_congr (Q := fun G ↦ G.IsBipartite) (fun _ ↦ not_not)]
  have hexp : n ^ 2 / 4 + n + n ≤ n.choose 2 := by
    have htwo := two_mul_choose_two n
    have hdiv : 4 * (n ^ 2 / 4) ≤ n ^ 2 := Nat.mul_div_le (n ^ 2) 4
    have hquad : n ^ 2 + 8 * n ≤ 2 * (n * (n - 1)) := by
      have hn1 : 1 ≤ n := by omega
      zify [hn1]; nlinarith
    omega
  have hleR : (labeledBipartiteCount n : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n.choose 2 := by
    exact_mod_cast (Nat.mul_le_mul_right _ (labeledBipartiteCount_le n)).trans
      (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) hexp)
  rw [← labeledBipartiteCount_def, div_le_div_iff₀ (by positivity) (by positivity)]; linarith

/-! ### Labeled Graphs with Twin Vertices Asymptotics -/

/-- The number of labeled simple graphs on `Fin n` having a pair of distinct vertices with
identical open neighborhoods (twin vertices). -/
noncomputable def labeledWithTwinsCount (n : ℕ) : ℕ :=
  labeledGraphCount (fun G ↦ ∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v) n

/-- Definitional unfolding lemma for `SimpleGraph.labeledWithTwinsCount`. -/
theorem labeledWithTwinsCount_def (n : ℕ) :
    labeledWithTwinsCount n =
      labeledGraphCount (fun G ↦ ∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v) n := rfl

private def simpleGraphRetractionEquiv {V : Type*} (S : Set V)
    (π : V → S) (hπ : ∀ u : S, π u.val = u) :
    {G : SimpleGraph V // ∀ u, G.neighborSet (π u).val = G.neighborSet u} ≃ SimpleGraph S where
  toFun G := G.val.induce S
  invFun H :=
    ⟨{ Adj := fun u v ↦ H.Adj (π u) (π v)
       symm := ⟨fun _ _ h ↦ h.symm⟩
       loopless := ⟨fun u h ↦ H.loopless.irrefl (π u) h⟩ },
     fun u ↦ by ext w; simp only [mem_neighborSet, hπ (π u)]⟩
  left_inv G := by
    apply Subtype.ext; ext u v; simp only [induce_adj]
    have hu : ∀ w, G.val.Adj (π u).val w ↔ G.val.Adj u w := fun w ↦ by
      simpa only [mem_neighborSet] using Set.ext_iff.mp (G.property u) w
    have hv : ∀ w, G.val.Adj (π v).val w ↔ G.val.Adj v w := fun w ↦ by
      simpa only [mem_neighborSet] using Set.ext_iff.mp (G.property v) w
    rw [hu (π v).val, G.val.adj_comm, hv u, G.val.adj_comm]
  right_inv H := by ext u v; simp only [induce_adj, hπ u, hπ v]

private lemma natCard_of_retraction {n : ℕ} {P : SimpleGraph (Fin n) → Prop} (s : Finset (Fin n))
    (π : Fin n → ({w : Fin n | w ∉ s} : Set (Fin n))) (hπ : ∀ u, π u.val = u)
    (hiff : ∀ G, P G ↔ ∀ u, G.neighborSet (π u).val = G.neighborSet u) :
    Nat.card {G : SimpleGraph (Fin n) // P G} = 2 ^ (n - #s).choose 2 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff),
    Nat.card_congr (simpleGraphRetractionEquiv _ π hπ), natCard_simpleGraph]
  have hcard : Fintype.card ({w : Fin n | w ∉ s} : Set (Fin n)) = n - #s := by
    change Fintype.card {w : Fin n // w ∉ s} = n - #s
    exact card_subtype_not_mem_fin s
  rw [hcard]

/-- For any two distinct vertices `i ≠ j` of `Fin n`, the number of labeled simple graphs on
`Fin n` in which `i` and `j` have identical open neighborhoods is `2 ^ (n - 1).choose 2`. -/
theorem natCard_twinPair (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    Nat.card {G : SimpleGraph (Fin n) // G.neighborSet i = G.neighborSet j} =
      2 ^ (n - 1).choose 2 := by
  classical
  let s : Finset (Fin n) := {j}
  let π : Fin n → ({w : Fin n | w ∉ s} : Set (Fin n)) :=
    fun u ↦ if hu : u = j then ⟨i, by simp [s, hij]⟩ else ⟨u, by simp [s, hu]⟩
  have hπ : ∀ u : ({w : Fin n | w ∉ s} : Set (Fin n)), π u.val = u := fun ⟨u, hu⟩ ↦ by
    have hu' : u ≠ j := by simpa [s] using Set.mem_ofPred_eq.mp hu
    simp [π, hu']
  have hiff : ∀ G : SimpleGraph (Fin n),
      G.neighborSet i = G.neighborSet j ↔ ∀ u, G.neighborSet (π u).val = G.neighborSet u := fun G ↦
    ⟨fun h u ↦ by
      by_cases hu : u = j
      · subst hu; simpa [π] using h
      · simp [π, hu],
     fun h ↦ by simpa [π] using h j⟩
  simpa [s] using natCard_of_retraction s π hπ hiff

private lemma natCard_twinTwoPairsOrdered (n : ℕ) {i j k l : Fin n}
    (hij : i ≠ j) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Nat.card {G : SimpleGraph (Fin n) //
        G.neighborSet i = G.neighborSet j ∧ G.neighborSet k = G.neighborSet l} =
      2 ^ (n - 2).choose 2 := by
  classical
  let s : Finset (Fin n) := {j, l}
  let π : Fin n → ({w : Fin n | w ∉ s} : Set (Fin n)) := fun u ↦
    if huj : u = j then ⟨i, by simp [s, hij, hil]⟩
    else if hul : u = l then ⟨k, by simp [s, hjk.symm, hkl]⟩
    else ⟨u, by simp [s, huj, hul]⟩
  have hπ : ∀ u : ({w : Fin n | w ∉ s} : Set (Fin n)), π u.val = u := fun ⟨u, hu⟩ ↦ by
    have hu' : u ≠ j ∧ u ≠ l := by simpa [s] using Set.mem_ofPred_eq.mp hu
    simp [π, hu'.1, hu'.2]
  have hiff : ∀ G : SimpleGraph (Fin n),
      (G.neighborSet i = G.neighborSet j ∧ G.neighborSet k = G.neighborSet l) ↔
        ∀ u, G.neighborSet (π u).val = G.neighborSet u := fun G ↦
    ⟨fun ⟨h1, h2⟩ u ↦ by
      by_cases huj : u = j
      · subst huj; simpa [π] using h1
      · by_cases hul : u = l
        · subst hul; simpa [π, huj] using h2
        · simp [π, huj, hul],
     fun h ↦ ⟨by simpa [π] using h j, by simpa [π, hjl.symm] using h l⟩⟩
  simpa [s, Finset.card_pair hjl] using natCard_of_retraction s π hπ hiff

/-- For any two distinct unordered pairs `{i, j} ≠ {k, l}` of distinct vertices of `Fin n`, the
number of labeled simple graphs on `Fin n` in which both `(i, j)` and `(k, l)` are twin pairs is
`2 ^ (n - 2).choose 2`. -/
theorem natCard_twoTwinPairs (n : ℕ) {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l)
    (hne : ({i, j} : Finset (Fin n)) ≠ {k, l}) :
    Nat.card {G : SimpleGraph (Fin n) //
        G.neighborSet i = G.neighborSet j ∧ G.neighborSet k = G.neighborSet l} =
      2 ^ (n - 2).choose 2 := by
  by_cases hik : i = k
  · subst hik
    exact natCard_twinTwoPairsOrdered n hij hkl hij.symm (fun h ↦ hne (by rw [h])) hkl
  · by_cases hil : i = l
    · subst hil
      rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_right fun _ ↦ eq_comm)]
      exact natCard_twinTwoPairsOrdered n hij hkl.symm hij.symm
        (fun h ↦ hne (by rw [h, Finset.pair_comm])) hkl.symm
    · by_cases hjk : j = k
      · subst hjk
        rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr_left fun _ ↦ eq_comm)]
        exact natCard_twinTwoPairsOrdered n hij.symm hkl hij hil hkl
      · by_cases hjl : j = l
        · subst hjl
          rw [Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_congr eq_comm eq_comm)]
          exact natCard_twinTwoPairsOrdered n hij.symm hkl.symm hij hik hkl.symm
        · exact natCard_twinTwoPairsOrdered n hij hil hjk hjl hkl

private lemma labeledWithTwinsCount_bounds (n : ℕ) :
    (labeledWithTwinsCount n : ℝ) ≤ (n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 ∧
    (n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 -
        (n.choose 2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2).choose 2 ≤
      (labeledWithTwinsCount n : ℝ) := by
  classical
  let pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  let tw (p : Finset (Fin n)) : Finset (SimpleGraph (Fin n)) :=
    Finset.univ.filter fun G ↦ ∀ u ∈ p, ∀ v ∈ p, G.neighborSet u = G.neighborSet v
  have htw_pair : ∀ {i j : Fin n} (G : SimpleGraph (Fin n)),
      G ∈ tw {i, j} ↔ G.neighborSet i = G.neighborSet j := fun {i j} G ↦ by
    simp only [tw, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h ↦ h i (Or.inl rfl) j (Or.inr rfl), fun h u hu v hv ↦ ?_⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl; exacts [rfl, h, h.symm, rfl]
  have hcard_union : labeledWithTwinsCount n = #(pairs.biUnion tw) := by
    rw [labeledWithTwinsCount_def, labeledGraphCount_eq_card_filter]; congr 1; ext G
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    refine ⟨fun ⟨u, v, huv, hN⟩ ↦ ⟨{u, v}, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair huv⟩, (htw_pair G).mpr hN⟩, fun ⟨p, hp, hG⟩ ↦ ?_⟩
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
    exact ⟨u, v, huv, (htw_pair G).mp hG⟩
  have hcard_pairs : #pairs = n.choose 2 := by simp [pairs, Finset.card_powersetCard]
  have hsum_single : ∑ p ∈ pairs, #(tw p) = n.choose 2 * 2 ^ (n - 1).choose 2 := by
    have hcard_tw : ∀ p ∈ pairs, #(tw p) = 2 ^ (n - 1).choose 2 := fun p hp ↦ by
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      rw [show #(tw {i, j}) = Nat.card {G : SimpleGraph (Fin n) //
          G.neighborSet i = G.neighborSet j} by
        rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]
        congr 1; ext G; simpa using htw_pair G, natCard_twinPair n hij]
    rw [Finset.sum_congr rfl hcard_tw, Finset.sum_const, hcard_pairs, smul_eq_mul]
  have hsum_off : ∑ pq ∈ pairs.offDiag, #(tw pq.1 ∩ tw pq.2) ≤
      n.choose 2 ^ 2 * 2 ^ (n - 2).choose 2 := by
    have hcard_inter : ∀ pq ∈ pairs.offDiag, #(tw pq.1 ∩ tw pq.2) = 2 ^ (n - 2).choose 2 := by
      intro ⟨p, q⟩ hpq
      rcases Finset.mem_offDiag.mp hpq with ⟨hp, hq, hne⟩
      obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2
      obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hq).2
      rw [show #(tw {i, j} ∩ tw {k, l}) = Nat.card {G : SimpleGraph (Fin n) //
          G.neighborSet i = G.neighborSet j ∧ G.neighborSet k = G.neighborSet l} by
        rw [← Fintype.card_eq_nat_card, Fintype.card_subtype]; congr 1; ext G; simp [htw_pair],
        natCard_twoTwinPairs n hij hkl hne]
    rw [Finset.sum_congr rfl hcard_inter, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
      hcard_pairs]
    exact Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.sub_le _ _)
  constructor
  · exact_mod_cast (by rw [hcard_union, ← hsum_single]; exact Finset.card_biUnion_le :
      labeledWithTwinsCount n ≤ n.choose 2 * 2 ^ (n - 1).choose 2)
  · have hbonf := Finset.sum_card_sub_sum_offDiag_le_card_biUnion pairs tw
    have h1 : (∑ p ∈ pairs, (#(tw p) : ℝ)) = (n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 := by
      exact_mod_cast hsum_single
    have h2 : (∑ pq ∈ pairs.offDiag, (#(tw pq.1 ∩ tw pq.2) : ℝ)) ≤
        (n.choose 2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2).choose 2 := by exact_mod_cast hsum_off
    rw [hcard_union]; linarith

/-- The ratio of labeled simple graphs on `Fin n` with twin vertices to
`n.choose 2 * 2 ^ (n - 1).choose 2` tends to `1` as `n → ∞`. -/
theorem tendsto_labeledWithTwinsCount_div :
    Tendsto
      (fun n ↦ (labeledWithTwinsCount n : ℝ) / ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2))
      atTop (nhds 1) := by
  have hlower : Tendsto (fun n : ℕ ↦ 1 - 4 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ((tendsto_pow_div_two_pow 2).const_mul (4 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    have hden_pos : (0 : ℝ) < (n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right (labeledWithTwinsCount_bounds n).2 hden_pos.le
    have hsimp : ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 -
        (n.choose 2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2).choose 2) /
        ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) =
        1 - 4 * ((n.choose 2 : ℝ) / (2 : ℝ) ^ n) := by
      have h2_ne : (2 : ℝ) ^ (n - 1).choose 2 ≠ 0 := by positivity
      have hpow := two_pow_choose_sub_two_div hn
      calc ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 -
            (n.choose 2 : ℝ) ^ 2 * (2 : ℝ) ^ (n - 2).choose 2) /
            ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2)
          = 1 - (n.choose 2 : ℝ) * ((2 : ℝ) ^ (n - 2).choose 2 / (2 : ℝ) ^ (n - 1).choose 2) := by
            field_simp [hch_pos.ne', h2_ne]
        _ = 1 - 4 * ((n.choose 2 : ℝ) / (2 : ℝ) ^ n) := by rw [hpow]; ring
    have herr : 4 * ((n.choose 2 : ℝ) / (2 : ℝ) ^ n) ≤ 4 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) := by
      have := choose_two_le_sq_real n; gcongr
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
    rw [div_le_one (by positivity)]; exact (labeledWithTwinsCount_bounds n).1

/-- Asymptotic equivalence: the number of labeled simple graphs on `Fin n` with twins is
asymptotically equivalent to `n.choose 2 * 2 ^ (n - 1).choose 2`. -/
theorem isEquivalent_labeledWithTwinsCount :
    (fun n ↦ (labeledWithTwinsCount n : ℝ)) ~[atTop]
      fun n ↦ (n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2 := by
  refine (isEquivalent_iff_tendsto_one ?_).mpr tendsto_labeledWithTwinsCount_div
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  positivity

/-- Almost all labeled simple graphs are twin-free (no two distinct vertices share the same open
neighborhood). -/
theorem almostAll_twinFree :
    AlmostAll (fun G ↦ ∀ u v, G.neighborSet u = G.neighborSet v → u = v) := by
  refine almostAll_of_tendsto_not_div <| tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (by simpa using (tendsto_pow_div_two_pow 2).const_mul (2 : ℝ))
    (Eventually.of_forall fun n ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have heq : labeledGraphCount (fun G ↦ ¬ ∀ u v, G.neighborSet u = G.neighborSet v → u = v) n =
      labeledWithTwinsCount n := labeledGraphCount_congr fun G ↦ by
    push Not; exact ⟨fun ⟨u, v, hN, hne⟩ ↦ ⟨u, v, hne, hN⟩, fun ⟨u, v, hne, hN⟩ ↦ ⟨u, v, hN, hne⟩⟩
  rw [heq]
  calc (labeledWithTwinsCount n : ℝ) / (2 : ℝ) ^ n.choose 2
      ≤ ((n.choose 2 : ℝ) * (2 : ℝ) ^ (n - 1).choose 2) / (2 : ℝ) ^ n.choose 2 :=
        div_le_div_of_nonneg_right (labeledWithTwinsCount_bounds n).1 (by positivity)
    _ = 2 * ((n.choose 2 : ℝ) / (2 : ℝ) ^ n) := by
        rw [mul_div_assoc, two_pow_choose_pred_div hn]; ring
    _ ≤ 2 * ((n : ℝ) ^ 2 / (2 : ℝ) ^ n) := by have := choose_two_le_sq_real n; gcongr

/-! ### Small-Order and Non-Vacuity Witnesses -/

/-- There is `1` labeled disconnected simple graph on `2` vertices (the edgeless graph `⊥`). -/
theorem labeledDisconnectedCount_two : labeledDisconnectedCount 2 = 1 := by
  have h := labeledDisconnectedCount_add_labeledConnectedCount 2
  rw [labeledConnectedCount_two] at h; norm_num at h; omega

/-- There are `4` labeled disconnected simple graphs on `3` vertices. -/
theorem labeledDisconnectedCount_three : labeledDisconnectedCount 3 = 4 := by
  have h := labeledDisconnectedCount_add_labeledConnectedCount 3
  rw [labeledConnectedCount_three] at h; norm_num at h; omega

/-- Every simple graph on `2` vertices is bipartite, so `labeledBipartiteCount 2 = 2`. -/
theorem labeledBipartiteCount_two : labeledBipartiteCount 2 = 2 := by
  have hall : ∀ G : SimpleGraph (Fin 2), G.IsBipartite := fun G ↦ ⟨id, fun {u v} huv ↦ huv.ne⟩
  rw [labeledBipartiteCount_def,
    labeledGraphCount_congr (Q := fun _ ↦ True) (fun G ↦ iff_true_intro (hall G)),
    labeledGraphCount_true]
  decide

/-- There is `1` labeled simple graph on `2` vertices with twin vertices (the edgeless graph
`⊥`). -/
theorem labeledWithTwinsCount_two : labeledWithTwinsCount 2 = 1 := by
  have hiff : ∀ G : SimpleGraph (Fin 2),
      (∃ u v, u ≠ v ∧ G.neighborSet u = G.neighborSet v) ↔
        G.neighborSet 0 = G.neighborSet 1 := fun G ↦
    ⟨fun ⟨u, v, huv, hN⟩ ↦ by
      fin_cases u <;> fin_cases v
      exacts [(huv rfl).elim, hN, hN.symm, (huv rfl).elim],
     fun hN ↦ ⟨0, 1, by decide, hN⟩⟩
  rw [labeledWithTwinsCount_def, labeledGraphCount_def,
    Nat.card_congr (Equiv.subtypeEquivRight hiff), natCard_twinPair 2 (by decide)]
  decide

end SimpleGraph
