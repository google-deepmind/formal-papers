module

public import PaperLib.Combinatorics.HypergraphRegularity.BlowUp
public import PaperLib.Combinatorics.SimpleGraph.CyclePowerGraph
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.HypergraphRegularity.BlowUpRestricted
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Blow-Up Applications: Dependent Random Choice, Cycle Powers, and Target Restrictions

This module extends `PaperLib.Combinatorics.HypergraphRegularity.BlowUp` with:

1. **Fox–Sudakov Dependent Random Choice (under standard Lean axioms)**:
   `SimpleGraph.bipartiteCommonNeighbors` and
   `SimpleGraph.exists_dependent_random_choice`, proved via double-counting over `t`-tuples in `B`,
   the power-mean inequality, first-moment averaging, and single-vertex deletion per bad `m`-subset.
2. **Spanning cycle powers, clique factors, and cyclic blow-up corollaries (in Lean with standard
   axioms)**:
   `SimpleGraph.cyclePowerGraph`, `SimpleGraph.HasSpanningCyclePower`,
   `SimpleGraph.HasSpanningCliqueFactor` (with positive/negative witnesses on `Fin 4`), the (under
   standard Lean axioms) divisibility reduction
   `SimpleGraph.HasSpanningCyclePower.hasSpanningCliqueFactor`, and
   `SimpleGraph.blow_up_lemma_spanning_cycle_power` /
   `SimpleGraph.blow_up_lemma_cyclic_clique_factor` derived from
   `SimpleGraph.blow_up_lemma_restricted`.
3. **KSS Blow-Up Lemma with target restrictions (under standard Lean axioms)**:
   `SimpleGraph.blow_up_lemma_restricted.{u, v}` (Komlós–Sárközy–Szemerédi 1997, for `κ`-balanced
   clusters) and its spanning specialization `SimpleGraph.blow_up_lemma_restricted_spanning`.
4. **Base cases and sharpness (under standard Lean axioms) obstructions**: unconditional restricted
   embeddings for
   complete-between clusters (`SimpleGraph.exists_copy_restricted_of_complete_between`),
   degree-zero graphs (`SimpleGraph.exists_copy_restricted_of_degree_zero`), and small clusters
   (`SimpleGraph.exists_copy_restricted_of_isSuperRegular_small_clusters`), plus sharpness
   refutations for empty targets (`SimpleGraph.not_blow_up_restricted_of_empty_target`) and
   large restricted sets (`SimpleGraph.not_blow_up_restricted_of_large_restricted_set`).

## Main declarations

* `SimpleGraph.bipartiteCommonNeighbors`, `SimpleGraph.exists_dependent_random_choice`
* `SimpleGraph.cyclePowerGraph`, `SimpleGraph.HasSpanningCyclePower`,
  `SimpleGraph.HasSpanningCliqueFactor`, `SimpleGraph.HasSpanningCyclePower.hasSpanningCliqueFactor`
* `SimpleGraph.blow_up_lemma_spanning_cycle_power`, `SimpleGraph.blow_up_lemma_cyclic_clique_factor`
* `SimpleGraph.blow_up_lemma_restricted`, `SimpleGraph.blow_up_lemma_restricted_spanning`
* `SimpleGraph.exists_copy_restricted_of_complete_between`,
  `SimpleGraph.exists_copy_restricted_of_degree_zero`,
  `SimpleGraph.exists_copy_restricted_of_isSuperRegular_small_clusters`
* `SimpleGraph.not_blow_up_restricted_of_empty_target`,
  `SimpleGraph.not_blow_up_restricted_of_large_restricted_set`
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: standard Lean axioms Fox–Sudakov Dependent Random Choice Lemma -/

section DependentRandomChoice

/-- The common neighborhood `{b ∈ B | ∀ u ∈ S, G.Adj u b}` inside `B` of a subset `S` in `G`. -/
def bipartiteCommonNeighbors {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (B S : Finset α) : Finset α :=
  B.filter fun b ↦ ∀ u ∈ S, G.Adj u b

/-- Definitional unfolding of `SimpleGraph.bipartiteCommonNeighbors`. -/
theorem bipartiteCommonNeighbors_def {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (B S : Finset α) :
    G.bipartiteCommonNeighbors B S = B.filter (fun b ↦ ∀ u ∈ S, G.Adj u b) := by rfl

/-- Membership characterization of `SimpleGraph.bipartiteCommonNeighbors`. -/
@[simp, grind =]
theorem mem_bipartiteCommonNeighbors_iff {α : Type*} {G : SimpleGraph α} [DecidableRel G.Adj]
    {B S : Finset α} {b : α} :
    b ∈ G.bipartiteCommonNeighbors B S ↔ b ∈ B ∧ ∀ u ∈ S, G.Adj u b := by
  simp [bipartiteCommonNeighbors]

/-- The common neighborhood of the empty vertex set inside `B` is all of `B`. -/
@[simp, grind =]
theorem bipartiteCommonNeighbors_empty {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (B : Finset α) : G.bipartiteCommonNeighbors B ∅ = B := by ext b; simp

/-- The common neighborhood `G.bipartiteCommonNeighbors B S` is contained in `B`. -/
theorem bipartiteCommonNeighbors_subset {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]
    (B S : Finset α) : G.bipartiteCommonNeighbors B S ⊆ B :=
  filter_subset _ _

private lemma sum_piFinset_card_filter_eq {α γ : Type*} (B : Finset α)
    (I : Finset γ) (t : ℕ) (P : γ → (Fin t → α) → Prop) [∀ x ω, Decidable (P x ω)]
    (C : γ → Finset α) (hCB : ∀ x ∈ I, C x ⊆ B)
    (hiff : ∀ x ∈ I, ∀ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B), P x ω ↔ ∀ i, ω i ∈ C x) :
    ∑ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B), #(I.filter (fun x ↦ P x ω)) =
      ∑ x ∈ I, (#(C x)) ^ t := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x hx ↦ ?_
  rw [← card_filter]
  have heq : (Fintype.piFinset fun _ : Fin t ↦ B).filter (fun ω ↦ P x ω) =
      Fintype.piFinset (fun _ : Fin t ↦ C x) := by
    ext ω
    simp only [mem_filter, Fintype.mem_piFinset]
    exact ⟨fun ⟨hω, hP⟩ ↦ (hiff x hx ω (Fintype.mem_piFinset.mpr hω)).mp hP, fun h ↦
      ⟨fun i ↦ hCB x hx (h i), (hiff x hx ω (Fintype.mem_piFinset.mpr fun i ↦ hCB x hx (h i))).mpr
        h⟩⟩
  rw [heq, Fintype.card_piFinset_const]

private lemma sum_mul_sum_pow_le {α : Type*} (A : Finset α) (f : α → ℝ) (hf : ∀ u ∈ A, 0 ≤ f u)
    (k : ℕ) : (∑ u ∈ A, f u) * (∑ v ∈ A, f v ^ k) ≤ (#A : ℝ) * ∑ u ∈ A, f u ^ (k + 1) := by
  have hpair : ∀ u ∈ A, ∀ v ∈ A,
      f u * f v ^ k + f v * f u ^ k ≤ f u ^ (k + 1) + f v ^ (k + 1) := fun u hu v hv ↦ by
    have hprod : 0 ≤ (f u - f v) * (f u ^ k - f v ^ k) := by
      rcases le_total (f u) (f v) with huv | hvu
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr huv)
          (sub_nonpos.mpr (pow_le_pow_left₀ (hf u hu) huv k))
      · exact mul_nonneg (sub_nonneg.mpr hvu)
          (sub_nonneg.mpr (pow_le_pow_left₀ (hf v hv) hvu k))
    linarith [pow_succ' (f u) k, pow_succ' (f v) k]
  have hsum := sum_le_sum fun u hu ↦ sum_le_sum fun v hv ↦ hpair u hu v hv
  have hlhs : ∑ u ∈ A, ∑ v ∈ A, (f u * f v ^ k + f v * f u ^ k) =
      2 * ((∑ u ∈ A, f u) * (∑ v ∈ A, f v ^ k)) := by
    simp_rw [sum_add_distrib, ← mul_sum, ← sum_mul]; rw [← mul_sum]; ring
  have hrhs : ∑ u ∈ A, ∑ v ∈ A, (f u ^ (k + 1) + f v ^ (k + 1)) =
      2 * ((#A : ℝ) * ∑ u ∈ A, f u ^ (k + 1)) := by
    simp_rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]; ring
  linarith

private lemma pow_sum_le_card_pow_mul_sum_pow {α : Type*} (A : Finset α) (f : α → ℝ)
    (hf : ∀ u ∈ A, 0 ≤ f u) {t : ℕ} (ht : 1 ≤ t) :
    (∑ u ∈ A, f u) ^ t ≤ (#A : ℝ) ^ (t - 1) * ∑ u ∈ A, f u ^ t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    calc (∑ u ∈ A, f u) ^ (k + 1)
        = (∑ u ∈ A, f u) * (∑ u ∈ A, f u) ^ k := pow_succ' _ k
      _ ≤ (∑ u ∈ A, f u) * ((#A : ℝ) ^ (k - 1) * ∑ u ∈ A, f u ^ k) :=
          mul_le_mul_of_nonneg_left ih (sum_nonneg hf)
      _ = (#A : ℝ) ^ (k - 1) * ((∑ u ∈ A, f u) * ∑ u ∈ A, f u ^ k) := by ring
      _ ≤ (#A : ℝ) ^ (k - 1) * ((#A : ℝ) * ∑ u ∈ A, f u ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left (sum_mul_sum_pow_le A f hf k) (by positivity)
      _ = (#A : ℝ) ^ (k - 1 + 1) * ∑ u ∈ A, f u ^ (k + 1) := by rw [pow_succ]; ring
      _ = (#A : ℝ) ^ k * ∑ u ∈ A, f u ^ (k + 1) := by rw [Nat.sub_add_cancel hk]

private lemma drc_first_moment_bound {α : Type*} (G : SimpleGraph α)
    [DecidableRel G.Adj] {A B : Finset α} (hA : A.Nonempty) {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
    (hedge : α₀ * (#A : ℝ) * (#B : ℝ) ≤ (#(G.interedges A B) : ℝ)) {t : ℕ} (ht : 1 ≤ t) :
    (#A : ℝ) * α₀ ^ t * (#B : ℝ) ^ t ≤
      ∑ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B),
        (#(A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i))) : ℝ) := by
  classical
  have hswap : ∑ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B),
        (#(A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i))) : ℝ) =
      ∑ u ∈ A, ((#(B.filter (G.Adj u)) : ℝ)) ^ t := by
    exact_mod_cast sum_piFinset_card_filter_eq B A t (fun u ω ↦ ∀ i : Fin t, G.Adj u (ω i))
      (fun u ↦ B.filter (G.Adj u)) (fun _ _ ↦ filter_subset _ _) fun _ _ ω hω ↦
        forall_congr' fun i ↦ by simp [Fintype.mem_piFinset.mp hω i]
  rw [hswap]
  have hAt : 0 < (#A : ℝ) ^ (t - 1) := pow_pos (Nat.cast_pos.mpr hA.card_pos) _
  have hpm := pow_sum_le_card_pow_mul_sum_pow A (fun u ↦ (#(B.filter (G.Adj u)) : ℝ))
    (fun _ _ ↦ Nat.cast_nonneg _) ht
  have hinter : ∑ u ∈ A, #(B.filter (G.Adj u)) = #(G.interedges A B) := by
    simp only [SimpleGraph.interedges, Rel.interedges, card_filter]; rw [sum_product]
  have hsum_deg : α₀ * (#A : ℝ) * (#B : ℝ) ≤ ∑ u ∈ A, (#(B.filter (G.Adj u)) : ℝ) := by
    rwa [← Nat.cast_sum, hinter]
  have hpow := pow_le_pow_left₀ (by positivity) hsum_deg t
  have hpow_lhs : (α₀ * (#A : ℝ) * (#B : ℝ)) ^ t =
      (#A : ℝ) ^ (t - 1) * ((#A : ℝ) * α₀ ^ t * (#B : ℝ) ^ t) := by
    have ht1 : (#A : ℝ) ^ t = (#A : ℝ) ^ (t - 1) * (#A : ℝ) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
    rw [mul_pow, mul_pow, ht1]; ring
  exact le_of_mul_le_mul_left (by linarith) hAt

private lemma drc_bad_subsets_sum_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (A B : Finset α) (m t : ℕ) {β₀ : ℝ} (hβ₀ : 0 ≤ β₀)
    (bad : Finset (Finset α)) (hbad_sub : bad ⊆ A.powersetCard m)
    (hbad_lt : ∀ S ∈ bad, (#(G.bipartiteCommonNeighbors B S) : ℝ) ≤ β₀ * (#B : ℝ)) :
    ∑ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B),
        (#(bad.filter (fun S ↦ S ⊆ A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i)))) : ℝ) ≤
      ((#A).choose m : ℝ) * β₀ ^ t * (#B : ℝ) ^ t := by
  classical
  have hnat := sum_piFinset_card_filter_eq B bad t
    (fun S ω ↦ S ⊆ A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i)))
    (G.bipartiteCommonNeighbors B) (fun _ _ ↦ G.bipartiteCommonNeighbors_subset B _)
    fun S hS ω hω ↦ by
      have hSA : S ⊆ A := (mem_powersetCard.mp (hbad_sub hS)).1
      simp only [subset_iff, mem_filter, mem_bipartiteCommonNeighbors_iff]
      exact ⟨fun h i ↦ ⟨Fintype.mem_piFinset.mp hω i, fun u hu ↦ (h hu).2 i⟩,
        fun h u hu ↦ ⟨hSA hu, fun i ↦ (h i).2 u hu⟩⟩
  have hcard_bad : (#bad : ℝ) ≤ (#(A.powersetCard m) : ℝ) := by exact_mod_cast card_le_card hbad_sub
  calc ∑ ω ∈ Fintype.piFinset (fun _ : Fin t ↦ B),
        (#(bad.filter (fun S ↦ S ⊆ A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i)))) : ℝ)
      = ∑ S ∈ bad, ((#(G.bipartiteCommonNeighbors B S) : ℝ)) ^ t := by exact_mod_cast hnat
    _ ≤ ∑ _ ∈ bad, (β₀ * (#B : ℝ)) ^ t :=
        sum_le_sum fun S hS ↦ pow_le_pow_left₀ (Nat.cast_nonneg _) (hbad_lt S hS) t
    _ = (#bad : ℝ) * (β₀ * (#B : ℝ)) ^ t := by simp [nsmul_eq_mul]
    _ ≤ (#(A.powersetCard m) : ℝ) * (β₀ * (#B : ℝ)) ^ t :=
        mul_le_mul_of_nonneg_right hcard_bad (pow_nonneg (mul_nonneg hβ₀ (Nat.cast_nonneg _)) t)
    _ = ((#A).choose m : ℝ) * β₀ ^ t * (#B : ℝ) ^ t := by
        rw [card_powersetCard, mul_pow, ← mul_assoc]

/-- **Fox–Sudakov Dependent Random Choice Lemma**: for nonempty finite vertex subsets `A, B` of a
simple graph `G` with at least `α₀ * |A| * |B|` ordered cross-edges (`α₀ ≥ 0`), integers
`m, t ≥ 1` and `a : ℕ`, and real `β₀ ≥ 0` satisfying
`a ≤ |A| * α₀ ^ t - (|A|.choose m) * β₀ ^ t`, there exists `U ⊆ A` with `#U ≥ a` such that every
`m`-element subset `S ∈ U.powersetCard m` has at least `β₀ * |B|` common neighbors in `B`. -/
theorem exists_dependent_random_choice {α : Type*} (G : SimpleGraph α)
    [DecidableRel G.Adj] {A B : Finset α} (hA : A.Nonempty) (hB : B.Nonempty)
    {α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (hedge : α₀ * (#A : ℝ) * (#B : ℝ) ≤ (#(G.interedges A B) : ℝ))
    {a m t : ℕ} (hm : 1 ≤ m) (ht : 1 ≤ t)
    (hparam : (a : ℝ) ≤ (#A : ℝ) * α₀ ^ t - ((#A).choose m : ℝ) * β₀ ^ t) :
    ∃ U ⊆ A, a ≤ #U ∧
      ∀ S ∈ U.powersetCard m, β₀ * (#B : ℝ) ≤ (#(G.bipartiteCommonNeighbors B S) : ℝ) := by
  classical
  let Ω := Fintype.piFinset (fun _ : Fin t ↦ B)
  let X : (Fin t → α) → Finset α := fun ω ↦ A.filter (fun u ↦ ∀ i : Fin t, G.Adj u (ω i))
  let bad := (A.powersetCard m).filter
    (fun S ↦ (#(G.bipartiteCommonNeighbors B S) : ℝ) < β₀ * (#B : ℝ))
  let Y : (Fin t → α) → Finset (Finset α) := fun ω ↦ bad.filter (fun S ↦ S ⊆ X ω)
  have h1 := drc_first_moment_bound G hA hα₀ hedge ht
  have h2 := drc_bad_subsets_sum_le G A B m t hβ₀ bad (filter_subset _ _)
    (fun S hS ↦ le_of_lt (mem_filter.mp hS).2)
  have hBt_pos : (0 : ℝ) < (#B : ℝ) ^ t := pow_pos (Nat.cast_pos.mpr hB.card_pos) t
  have hsum_ge : ∑ _ ∈ Ω, (a : ℝ) ≤ ∑ ω ∈ Ω, ((#(X ω) : ℝ) - (#(Y ω) : ℝ)) := by
    rw [sum_const, nsmul_eq_mul, show (#Ω : ℝ) = (#B : ℝ) ^ t by simp [Ω], sum_sub_distrib]
    linarith [mul_le_mul_of_nonneg_right hparam hBt_pos.le]
  obtain ⟨ω₀, _, hω₀⟩ := exists_le_of_sum_le (Fintype.piFinset_nonempty.mpr fun _ ↦ hB) hsum_ge
  have hS_ne : ∀ S : ↥(Y ω₀), S.val.Nonempty := fun S ↦ by
    have hcard : #S.val = m :=
        (mem_powersetCard.mp (mem_filter.mp (mem_filter.mp S.property).1).1).2
    exact card_pos.mp (by omega)
  let D : Finset α := (Y ω₀).attach.image (fun S ↦ (hS_ne S).choose)
  let U : Finset α := X ω₀ \ D
  refine ⟨U, sdiff_subset.trans (filter_subset _ _), ?_, ?_⟩
  · have hD_le : (#D : ℝ) ≤ (#(Y ω₀) : ℝ) := by exact_mod_cast card_image_le.trans (by simp)
    have hcast : (#(X ω₀) : ℝ) ≤ (#U : ℝ) + (#D : ℝ) := by
      exact_mod_cast card_le_card_sdiff_add_card (s := X ω₀) (t := D)
    exact_mod_cast (by linarith : (a : ℝ) ≤ (#U : ℝ))
  · intro S hSU
    by_contra! hlt
    have hSA : S ∈ A.powersetCard m :=
      powersetCard_mono (sdiff_subset.trans (filter_subset _ _)) hSU
    have hSY : S ∈ Y ω₀ := mem_filter.mpr ⟨mem_filter.mpr ⟨hSA, hlt⟩,
      (mem_powersetCard.mp hSU).1.trans sdiff_subset⟩
    exact (mem_sdiff.mp ((mem_powersetCard.mp hSU).1 (hS_ne ⟨S, hSY⟩).choose_spec)).2
      (mem_image.mpr ⟨⟨S, hSY⟩, mem_attach _ _, rfl⟩)

end DependentRandomChoice

/-! ### Section 2: Spanning Cycle Powers, Clique Factors, and Cyclic Blow-Up Corollaries -/

section SpanningCyclePowersAndFactors

/-- The `k`-th power `C_N^k` of the `N`-cycle on `Fin N`, factored onto
`(SimpleGraph.cycleGraph N).graphPower k`. -/
abbrev cyclePowerGraph (N k : ℕ) : SimpleGraph (Fin N) :=
  (cycleGraph N).graphPower k

/-- Adjacency characterization in `SimpleGraph.cyclePowerGraph`. -/
theorem cyclePowerGraph_adj {N k : ℕ} {x y : Fin N} :
    (cyclePowerGraph N k).Adj x y ↔
      x ≠ y ∧ ∃ s ∈ Icc 1 k, y.val ≡ x.val + s [MOD N] ∨ x.val ≡ y.val + s [MOD N] :=
  PaperLib.SimpleGraph.cyclePowerGraph_adj

/-- Existence of a spanning `k`-th power `C_{|U|}^k` of a Hamilton cycle on `U` (`3 ≤ #U`). -/
def HasSpanningCyclePower {α : Type*} (G : SimpleGraph α) (U : Finset α) (k : ℕ) : Prop :=
  3 ≤ #U ∧ ∃ φ : Fin (#U) → α, Set.BijOn φ Set.univ (U : Set α) ∧
    ∀ x y : Fin (#U), (cyclePowerGraph (#U) k).Adj x y → G.Adj (φ x) (φ y)

/-- Definitional unfolding of `SimpleGraph.HasSpanningCyclePower`. -/
theorem hasSpanningCyclePower_def {α : Type*} (G : SimpleGraph α) (U : Finset α) (k : ℕ) :
    G.HasSpanningCyclePower U k = (3 ≤ #U ∧ ∃ φ : Fin (#U) → α, Set.BijOn φ Set.univ (U : Set α) ∧
      ∀ x y : Fin (#U), (cyclePowerGraph (#U) k).Adj x y → G.Adj (φ x) (φ y)) := by rfl

/-- Characterization of `SimpleGraph.HasSpanningCyclePower`. -/
@[simp, grind =]
theorem hasSpanningCyclePower_iff {α : Type*} {G : SimpleGraph α} {U : Finset α} {k : ℕ} :
    G.HasSpanningCyclePower U k ↔ 3 ≤ #U ∧ ∃ φ : Fin (#U) → α, Set.BijOn φ Set.univ (U : Set α) ∧
      ∀ x y : Fin (#U), (cyclePowerGraph (#U) k).Adj x y → G.Adj (φ x) (φ y) := by rfl

/-- Positive non-vacuity witness on `Fin 4`: `⊤` contains a spanning Hamilton cycle (`k = 1`). -/
theorem hasSpanningCyclePower_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasSpanningCyclePower univ 1 := by
  let e : Fin (#(univ : Finset (Fin 4))) ≃ Fin 4 := finCongr (card_fin 4)
  exact ⟨by simp, e, ⟨fun _ _ ↦ mem_coe.mpr (mem_univ _), e.injective.injOn,
    fun v _ ↦ ⟨e.symm v, Set.mem_univ _, e.apply_symm_apply v⟩⟩,
    fun _ _ hadj ↦ e.injective.ne (cyclePowerGraph_adj.mp hadj).1⟩

/-- Negative non-tautology witness on `Fin 4`: `⊥` has no spanning Hamilton cycle (`k = 1`). -/
theorem not_hasSpanningCyclePower_bot_fin4 :
    ¬ (⊥ : SimpleGraph (Fin 4)).HasSpanningCyclePower univ 1 := by
  rintro ⟨_, φ, _, hadj⟩
  exact hadj ⟨0, by simp⟩ ⟨1, by simp⟩
    (cyclePowerGraph_adj.mpr ⟨by decide, 1, by simp, Or.inl rfl⟩)

/-- Existence of a spanning `K_r`-factor in `G` on `U`: `#U / r` pairwise vertex-disjoint
`r`-cliques partitioning `U`. -/
def HasSpanningCliqueFactor {α : Type*} [DecidableEq α] (G : SimpleGraph α) (U : Finset α)
    (r : ℕ) : Prop :=
  ∃ B : Fin (#U / r) → Finset α, Pairwise (fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) ∧
    univ.biUnion B = U ∧ ∀ q : Fin (#U / r), G.IsNClique r (B q)

/-- Definitional unfolding of `SimpleGraph.HasSpanningCliqueFactor`. -/
theorem hasSpanningCliqueFactor_def {α : Type*} [DecidableEq α] (G : SimpleGraph α) (U : Finset α)
    (r : ℕ) :
    G.HasSpanningCliqueFactor U r = (∃ B : Fin (#U / r) → Finset α,
      Pairwise (fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) ∧ univ.biUnion B = U ∧
      ∀ q : Fin (#U / r), G.IsNClique r (B q)) := by rfl

/-- Characterization of `SimpleGraph.HasSpanningCliqueFactor`. -/
@[simp, grind =]
theorem hasSpanningCliqueFactor_iff {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {U : Finset α} {r : ℕ} :
    G.HasSpanningCliqueFactor U r ↔ ∃ B : Fin (#U / r) → Finset α,
      Pairwise (fun q₁ q₂ ↦ Disjoint (B q₁) (B q₂)) ∧ univ.biUnion B = U ∧
      ∀ q : Fin (#U / r), G.IsNClique r (B q) := by rfl

/-- Positive non-vacuity witness on `Fin 4`: `⊤` contains a spanning `K₂`-factor. -/
theorem hasSpanningCliqueFactor_top_fin4 :
    (⊤ : SimpleGraph (Fin 4)).HasSpanningCliqueFactor univ 2 := by
  let e : Fin (#(univ : Finset (Fin 4)) / 2) ≃ Fin 2 := finCongr (by simp)
  refine ⟨fun q ↦ if e q = 0 then {0, 1} else {2, 3}, ?_, ?_, ?_⟩
  · intro q₁ q₂ hne
    have hne' : e q₁ ≠ e q₂ := e.injective.ne hne
    dsimp only; revert hne'; generalize e q₁ = a, e q₂ = b; revert a b; decide
  · ext v
    simp only [mem_biUnion, mem_univ, true_and, iff_true]
    refine ⟨e.symm (if v < 2 then 0 else 1), ?_⟩
    simp only [Equiv.apply_symm_apply]; fin_cases v <;> decide
  · intro q
    rw [isNClique_iff]; dsimp only; generalize e q = a
    fin_cases a <;> refine ⟨fun _ _ _ _ hxy ↦ hxy, by decide⟩

/-- Negative non-tautology witness on `Fin 4`: `⊥` has no spanning `K₂`-factor. -/
theorem not_hasSpanningCliqueFactor_bot_fin4 :
    ¬ (⊥ : SimpleGraph (Fin 4)).HasSpanningCliqueFactor univ 2 := by
  rintro ⟨B, _, _, hcl⟩
  let q₀ : Fin (#(univ : Finset (Fin 4)) / 2) := ⟨0, by simp⟩
  have h0 := hcl q₀
  rw [isNClique_iff] at h0
  obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #(B q₀))
  exact h0.1 hu hv huv

/-- Under standard Lean axioms, reduction: any graph `G` containing a spanning `k`-th power
`C_{|U|}^k` of a Hamilton
cycle on `U` contains a spanning `K_{k+1}`-factor on `U` whenever `(k + 1) ∣ #U`. -/
theorem HasSpanningCyclePower.hasSpanningCliqueFactor {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {U : Finset α} {k : ℕ}
    (hcyc : G.HasSpanningCyclePower U k) (hdvd : (k + 1) ∣ #U) :
    G.HasSpanningCliqueFactor U (k + 1) := by
  rcases hcyc with ⟨_, φ, hbij, hadj⟩
  have hmul : (k + 1) * (#U / (k + 1)) = #U := Nat.mul_div_cancel' hdvd
  let idx : Fin (#U / (k + 1)) → Fin (k + 1) → Fin (#U) := fun q j ↦
    ⟨(k + 1) * q.val + j.val, by nlinarith [q.isLt, j.isLt]⟩
  have hidx_inj : ∀ q₁ j₁ q₂ j₂, idx q₁ j₁ = idx q₂ j₂ → q₁ = q₂ ∧ j₁ = j₂ := fun q₁ j₁ q₂ j₂ h ↦ by
    have hv : (k + 1) * q₁.val + j₁.val = (k + 1) * q₂.val + j₂.val := congrArg Fin.val h
    have hq_eq : q₁.val = q₂.val := by nlinarith [j₁.isLt, j₂.isLt]
    exact ⟨Fin.ext hq_eq, Fin.ext (by nlinarith)⟩
  let B : Fin (#U / (k + 1)) → Finset α := fun q ↦ univ.image (fun j : Fin (k + 1) ↦ φ (idx q j))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro q₁ q₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases mem_image.mp hu₁ with ⟨j₁, _, rfl⟩
    rcases mem_image.mp hu₂ with ⟨j₂, _, hEq⟩
    exact hne (hidx_inj q₁ j₁ q₂ j₂ (hbij.injOn trivial trivial hEq.symm)).1
  · ext u
    simp only [B, mem_biUnion, mem_univ, mem_image, true_and]
    refine ⟨fun ⟨_, _, hEq⟩ ↦ hEq ▸ hbij.mapsTo trivial, fun hu ↦ ?_⟩
    obtain ⟨x, _, rfl⟩ := hbij.surjOn hu
    exact ⟨⟨x.val / (k + 1), Nat.div_lt_of_lt_mul (by linarith [x.isLt, hmul])⟩,
      ⟨x.val % (k + 1), Nat.mod_lt _ (by omega)⟩,
      congrArg φ (Fin.ext (Nat.div_add_mod x.val (k + 1)))⟩
  · intro q
    rw [isNClique_iff]
    refine ⟨fun u hu v hv huv ↦ ?_, ?_⟩
    · rcases mem_image.mp (mem_coe.mp hu) with ⟨j₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hv) with ⟨j₂, _, rfl⟩
      have hjne : j₁ ≠ j₂ := fun h ↦ huv (by rw [h])
      refine hadj (idx q j₁) (idx q j₂)
        (cyclePowerGraph_adj.mpr ⟨fun h ↦ hjne (hidx_inj q j₁ q j₂ h).2, ?_⟩)
      have hstep {a b : Fin (k + 1)} (hab : a.val < b.val) :
          b.val - a.val ∈ Icc 1 k ∧ (idx q b).val ≡ (idx q a).val + (b.val - a.val) [MOD #U] :=
        ⟨mem_Icc.mpr ⟨by omega, by omega⟩, congrArg (· % #U) (by dsimp [idx]; omega)⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjne) with hlt | hgt
      · exact ⟨j₂.val - j₁.val, (hstep hlt).1, Or.inl (hstep hlt).2⟩
      · exact ⟨j₁.val - j₂.val, (hstep hgt).1, Or.inr (hstep hgt).2⟩
    · rw [card_image_of_injective _ fun j₁ j₂ h ↦
        (hidx_inj q j₁ q j₂ (hbij.injOn trivial trivial h)).2, card_fin]

private lemma zmod_eq_add_of_modEq {N a b s : ℕ} (h : b ≡ a + s [MOD N]) :
    (b : ZMod N) = (a : ZMod N) + (s : ZMod N) := by
  simpa [Nat.cast_add] using (ZMod.natCast_eq_natCast_iff b (a + s) N).mpr h

private lemma degree_cyclePowerGraph_le {N : ℕ} (hN : 0 < N) (k : ℕ) (x : Fin N) :
    (cyclePowerGraph N k).degree x ≤ 2 * k := by
  have : NeZero N := ⟨by omega⟩
  let z : ZMod N → Fin N := fun c ↦ ⟨c.val, c.val_lt⟩
  have hz : ∀ y : Fin N, z (y.val : ZMod N) = y := fun y ↦ Fin.ext (ZMod.val_natCast_of_lt y.isLt)
  have hsub : (cyclePowerGraph N k).neighborFinset x ⊆
      (Icc 1 k).image (fun s : ℕ ↦ z ((x.val : ZMod N) + (s : ZMod N))) ∪
      (Icc 1 k).image (fun s : ℕ ↦ z ((x.val : ZMod N) - (s : ZMod N))) := by
    intro y hy
    rcases (cyclePowerGraph_adj.mp ((mem_neighborFinset _ x y).mp hy)).2 with ⟨s, hs, hmod | hmod⟩
    · exact mem_union_left _ (mem_image.mpr ⟨s, hs, by rw [← zmod_eq_add_of_modEq hmod, hz]⟩)
    · have hEq' := eq_sub_of_add_eq (zmod_eq_add_of_modEq hmod).symm
      exact mem_union_right _ (mem_image.mpr ⟨s, hs, by rw [← hEq', hz]⟩)
  calc (cyclePowerGraph N k).degree x
      ≤ #((Icc 1 k).image (fun s : ℕ ↦ z ((x.val : ZMod N) + (s : ZMod N))) ∪
          (Icc 1 k).image (fun s : ℕ ↦ z ((x.val : ZMod N) - (s : ZMod N)))) := card_le_card hsub
    _ ≤ #(Icc 1 k) + #(Icc 1 k) :=
        (card_union_le _ _).trans (add_le_add card_image_le card_image_le)
    _ = 2 * k := by rw [Nat.card_Icc]; omega

private lemma cyclePowerGraph_mod_hom_aux {k t m s : ℕ} (ht : 2 * k + 1 ≤ t)
    (hs : s ∈ Icc 1 k) {x y : Fin (t * m)} (hmod : y.val ≡ x.val + s [MOD t * m]) :
    x.val % t ≠ y.val % t ∧ y.val % t ≡ x.val % t + s [MOD t] := by
  have hxy : y.val % t ≡ x.val % t + s [MOD t] := by
    change (y.val % t) % t = (x.val % t + s) % t
    rw [Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    exact Nat.ModEq.of_mul_right m hmod
  refine ⟨fun heq ↦ ?_, hxy⟩
  have h0s : 0 ≡ s [MOD t] := Nat.ModEq.add_left_cancel' (x.val % t) (by simpa [heq] using hxy)
  rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by linarith [(mem_Icc.mp hs).2])] at h0s
  linarith [(mem_Icc.mp hs).1]

private lemma isSuperRegular_comap {α' α : Type*} [Fintype α'] [DecidableEq α']
    [Fintype α] [DecidableEq α] (f : α' ↪ α) {G : SimpleGraph α}
    [DecidableRel G.Adj] [DecidableRel (G.comap f).Adj] {ε δ : ℝ} {X Y : Finset α'}
    (h : G.IsSuperRegular ε δ (X.map f) (Y.map f)) :
    (G.comap f).IsSuperRegular ε δ X Y := by
  have hdens : ∀ (A B : Finset α'),
      G.edgeDensity (A.map f) (B.map f) = (G.comap f).edgeDensity A B := fun A B ↦ by
    have hmap : G.interedges (A.map f) (B.map f) =
        ((G.comap f).interedges A B).map (f.prodMap f) := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, mem_map, comap_adj]
      refine ⟨fun ⟨⟨x, hx, hax⟩, ⟨y, hy, hby⟩, hadj⟩ ↦
        ⟨(x, y), ⟨hx, hy, hax ▸ hby ▸ hadj⟩, Prod.ext hax hby⟩, ?_⟩
      rintro ⟨⟨x, y⟩, ⟨hx, hy, hadj⟩, hab⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
      exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hadj⟩
    simp only [edgeDensity_def, hmap, card_map]
  have hnb : ∀ (S : Finset α') (v : α'),
      (((G.comap f).neighborFinset v ∩ S).map f) = G.neighborFinset (f v) ∩ S.map f := fun S v ↦ by
    ext a
    simp only [mem_map, mem_inter, mem_neighborFinset, comap_adj]
    exact ⟨fun ⟨y, ⟨hadj, hy⟩, hEq⟩ ↦ ⟨hEq ▸ hadj, y, hy, hEq⟩,
      fun ⟨hadj, y, hy, hEq⟩ ↦ ⟨y, ⟨hEq ▸ hadj, hy⟩, hEq⟩⟩
  rw [isSuperRegular_iff]
  refine ⟨fun X' hX' Y' hY' hcX hcY ↦ ?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simpa only [hdens] using h.isUniform (map_subset_map.mpr hX') (map_subset_map.mpr hY')
      (by simpa using hcX) (by simpa using hcY)
  · have hdeg := h.deg_left (mem_map_of_mem f ha); rwa [← hnb Y a, card_map, card_map] at hdeg
  · have hdeg := h.deg_right (mem_map_of_mem f hb); rwa [← hnb X b, card_map, card_map] at hdeg

private lemma card_biUnion_zmod_eq_mul {α : Type*} [DecidableEq α] {t m : ℕ} [NeZero t]
    {V : ZMod t → Finset α} (hVdisj : Pairwise (fun i j ↦ Disjoint (V i) (V j)))
    (hVcard : ∀ i : ZMod t, #(V i) = m) : #(univ.biUnion V) = t * m := by
  rw [card_biUnion (fun _ _ _ _ hne ↦ hVdisj hne)]; simp [hVcard]

/-- Cyclic blow-up corollary for spanning powers of Hamilton cycles:
for `1 ≤ k`, `2 * k + 1 ≤ t`, and `δ > 0`, there exists `ε > 0` such that any graph `G` with `t`
pairwise-disjoint clusters `V : ZMod t → Finset α` of common size `m ≥ 1` whose cyclic shift pairs
`(V i, V (i + s))` (`1 ≤ s ≤ k`) are `(ε, δ)`-super-regular contains a spanning `k`-th power
`C_{t * m}^k` of a Hamilton cycle on `univ.biUnion V`. -/
theorem blow_up_lemma_spanning_cycle_power.{u} {k t : ℕ} [NeZero t]
    (hk : 1 ≤ k) (ht : 2 * k + 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (m : ℕ) (V : ZMod t → Finset α),
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
        1 ≤ m →
        (∀ i : ZMod t, #(V i) = m) →
        (∀ i : ZMod t, ∀ s : ℕ, 1 ≤ s → s ≤ k →
          G.IsSuperRegular ε δ (V i) (V (i + (s : ZMod t)))) →
        G.HasSpanningCyclePower (univ.biUnion V) k := by
  obtain ⟨ε, hε, α₀, hα₀, hblow⟩ :=
    blow_up_lemma_restricted_proved.{u, 0} t (2 * k) hδ zero_lt_one le_rfl
  refine ⟨ε, hε, fun {α} _ _ G _ m V hVdisj hm hVcard hsr ↦ ?_⟩
  have ht_pos : 0 < t := by omega
  have htm_pos : 0 < t * m := Nat.mul_pos ht_pos (by omega)
  let U : Finset α := univ.biUnion V
  have hU_card : #U = t * m := card_biUnion_zmod_eq_mul hVdisj hVcard
  let f : ↥U ↪ α := Function.Embedding.subtype (· ∈ U)
  let _ : DecidableRel (G.comap f).Adj := fun x y ↦ inferInstanceAs (Decidable (G.Adj (f x) (f y)))
  let V' : Fin t → Finset ↥U := fun i ↦ univ.filter fun x : ↥U ↦ x.val ∈ V (i.val : ZMod t)
  have hmap : ∀ i : Fin t, (V' i).map f = V (i.val : ZMod t) := fun i ↦ by
    ext a
    simp only [V', mem_map, mem_filter, mem_univ, true_and, f, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨_, hx, hEq⟩ ↦ hEq ▸ hx, fun ha ↦
      ⟨⟨a, mem_biUnion.mpr ⟨(i.val : ZMod t), mem_univ _, ha⟩⟩, ha, rfl⟩⟩
  have hcast_inj : Function.Injective (fun i : Fin t ↦ (i.val : ZMod t)) := fun i j h ↦ Fin.ext (by
    simpa only [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt] using congrArg
        ZMod.val h)
  have hV'card : ∀ i : Fin t, #(V' i) = m := fun i ↦ by rw [← card_map f, hmap i, hVcard]
  have hV'disj : ∀ i j : Fin t, i ≠ j → Disjoint (V' i) (V' j) := fun i j hne ↦ by
    rw [Finset.disjoint_left]
    exact fun x hxi hxj ↦ Finset.disjoint_left.mp (hVdisj (hcast_inj.ne hne))
      (hmap i ▸ mem_map_of_mem f hxi) (hmap j ▸ mem_map_of_mem f hxj)
  let c : cyclePowerGraph (t * m) k →g cyclePowerGraph t k :=
    { toFun := fun x ↦ ⟨x.val % t, Nat.mod_lt _ ht_pos⟩
      map_rel' := fun {x y} hadj ↦ by
        rcases (cyclePowerGraph_adj.mp hadj).2 with ⟨s, hs, hmod | hmod⟩
        · obtain ⟨hne, hxy⟩ := cyclePowerGraph_mod_hom_aux ht hs hmod
          exact cyclePowerGraph_adj.mpr ⟨fun h ↦ hne (congrArg Fin.val h), s, hs, Or.inl hxy⟩
        · obtain ⟨hne, hyx⟩ := cyclePowerGraph_mod_hom_aux ht hs hmod
          exact cyclePowerGraph_adj.mpr ⟨fun h ↦ hne (congrArg Fin.val h).symm, s, hs, Or.inr hyx⟩ }
  have hfiber : ∀ i : Fin t, #{u : Fin (t * m) | c u = i} = #(V' i) := fun i ↦ by
    rw [hV'card i]
    let g : Fin m → Fin (t * m) := fun q ↦ ⟨t * q.val + i.val, by nlinarith [q.isLt, i.isLt]⟩
    have hEq : ({u : Fin (t * m) | c u = i} : Finset (Fin (t * m))) = univ.image g := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_image, c]
      refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ Fin.ext (by simp [g, Nat.mod_eq_of_lt i.isLt])⟩
      have hxval : x.val % t = i.val := congrArg Fin.val hx
      exact ⟨⟨x.val / t, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩,
        Fin.ext (by dsimp [g]; rw [← hxval]; exact Nat.div_add_mod x.val t)⟩
    have hg_inj : Function.Injective g := fun _ _ h ↦
      Fin.ext (Nat.mul_left_cancel ht_pos (Nat.add_right_cancel (congrArg Fin.val h)))
    rw [hEq, card_image_of_injective _ hg_inj, card_fin]
  have hG'sr : ∀ i j : Fin t, (cyclePowerGraph t k).Adj i j →
      (G.comap f).IsSuperRegular ε δ (V' i) (V' j) := fun i j hadj ↦ by
    refine isSuperRegular_comap f ?_
    rw [hmap i, hmap j]
    rcases (cyclePowerGraph_adj.mp hadj).2 with ⟨s, hs, hmod | hmod⟩
    · simpa only [zmod_eq_add_of_modEq hmod] using
        hsr (i.val : ZMod t) s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2
    · simpa only [zmod_eq_add_of_modEq hmod] using
        (hsr (j.val : ZMod t) s (mem_Icc.mp hs).1 (mem_Icc.mp hs).2).symm
  obtain ⟨φ, _, _⟩ := hblow (cyclePowerGraph t k) (G.comap f) (cyclePowerGraph (t * m) k)
    V' c ∅ (fun _ ↦ ∅) (fun u ↦ by convert degree_cyclePowerGraph_le htm_pos k u) hV'disj
    (fun i j ↦ by simp [hV'card]) (fun i ↦ (hfiber i).le) hG'sr
    (fun i ↦ by simp [mul_nonneg hα₀.le (Nat.cast_nonneg _)])
    (fun _ h ↦ False.elim (notMem_empty _ h))
  have hcard_eq : Fintype.card (Fin (t * m)) = Fintype.card ↥U := by
    rw [Fintype.card_fin, Fintype.card_coe, hU_card]
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).2 ⟨φ.injective, hcard_eq⟩
  let e : Fin (#U) ≃ Fin (t * m) := finCongr hU_card
  refine ⟨by nlinarith [hU_card], fun x ↦ (φ (e x)).val,
    ⟨fun x _ ↦ (φ (e x)).property, fun _ _ _ _ hEq ↦ e.injective (hφ_bij.1 (Subtype.ext hEq)),
      fun u hu ↦ by obtain ⟨w, hw⟩ := hφ_bij.2 ⟨u, hu⟩; exact ⟨e.symm w, trivial, by simp [hw]⟩⟩,
    fun x y hadj ↦ ?_⟩
  rcases cyclePowerGraph_adj.mp hadj with ⟨hne, s, hs, hmod⟩
  have hmod' : (e y).val ≡ (e x).val + s [MOD t * m] ∨ (e x).val ≡ (e y).val + s [MOD t * m] := by
    simpa only [e, finCongr_apply, Fin.val_cast, ← hU_card] using hmod
  exact φ.toHom.map_rel (cyclePowerGraph_adj.mpr ⟨e.injective.ne hne, s, hs, hmod'⟩)

/-- Cyclic blow-up corollary for spanning `K_{k+1}`-factors: for
`1 ≤ k`, `2 * k + 1 ≤ t`, and `δ > 0`, there exists `ε > 0` such that any graph `G` with `t`
pairwise-disjoint clusters `V : ZMod t → Finset α` of common size `m` satisfying `(k + 1) ∣ t * m`
whose cyclic shift pairs `(V i, V (i + s))` (`1 ≤ s ≤ k`) are `(ε, δ)`-super-regular contains a
spanning `K_{k+1}`-factor on `univ.biUnion V`. -/
theorem blow_up_lemma_cyclic_clique_factor.{u} {k t : ℕ} [NeZero t]
    (hk : 1 ≤ k) (ht : 2 * k + 1 ≤ t) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α]
        (G : SimpleGraph α) [DecidableRel G.Adj]
        (m : ℕ) (V : ZMod t → Finset α),
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) →
        (∀ i : ZMod t, #(V i) = m) →
        (∀ i : ZMod t, ∀ s : ℕ, 1 ≤ s → s ≤ k →
          G.IsSuperRegular ε δ (V i) (V (i + (s : ZMod t)))) →
        (k + 1) ∣ t * m →
        G.HasSpanningCliqueFactor (univ.biUnion V) (k + 1) := by
  obtain ⟨ε, hε, hcyc⟩ := blow_up_lemma_spanning_cycle_power.{u} hk ht hδ
  refine ⟨ε, hε, fun {α} _ _ G _ m V hVdisj hVcard hsr hdvd ↦ ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hU : univ.biUnion V = ∅ := by
      rw [← card_eq_zero, card_biUnion_zmod_eq_mul hVdisj hVcard, mul_zero]
    rw [hasSpanningCliqueFactor_iff, hU, show #(∅ : Finset α) / (k + 1) = 0 by simp]
    exact ⟨Fin.elim0, fun q ↦ q.elim0, by simp, fun q ↦ q.elim0⟩
  · exact (hcyc G m V hVdisj hm hVcard hsr).hasSpanningCliqueFactor
      (card_biUnion_zmod_eq_mul hVdisj hVcard ▸ hdvd)

end SpanningCyclePowersAndFactors

/-! ### Section 3: KSS Blow-Up Lemma with Target Restrictions (under standard Lean axioms) -/

/-- **Komlós–Sárközy–Szemerédi Blow-Up Lemma with Target Restrictions**
(Combinatorica 17 (1997), 109–123, Remark 10; `κ`-balanced formulation as in
Allen–Böttcher–Hàn–Kohayakawa–Person): for every `r, Δ : ℕ`, `δ > 0`, `γ > 0`, and cluster-ratio
bound `κ ≥ 1`, there exist `ε > 0` and `α₀ > 0` such that any bounded-degree graph `H` admitting
`c : H →g R` into an `r`-vertex reduced graph `R`, with restricted set `S` satisfying
`#{u ∈ S | c u = i} ≤ α₀ * #(V i)` and targets `T u ⊆ V (c u)` of size `≥ γ * #(V (c u))` for all
`u ∈ S`, embeds into any host `G` with pairwise-disjoint `κ`-balanced clusters
`V : Fin r → Finset α` (`#(V i) ≤ κ * #(V j)`) satisfying `#{u : β | c u = i} ≤ #(V i)` and
`G.IsSuperRegular ε δ (V i) (V j)` along edges of `R`, with `φ u ∈ V (c u)` and
`∀ u ∈ S, φ u ∈ T u`. -/
theorem blow_up_lemma_restricted.{u, v} (r Δ : ℕ) {δ γ κ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hκ : 1 ≤ κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α] {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i j : Fin r, (#(V i) : ℝ) ≤ κ * (#(V j) : ℝ)) →
        (∀ i : Fin r, #{u : β | c u = i} ≤ #(V i)) →
        (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) →
        (∀ i : Fin r, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) →
        (∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) →
        ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u :=
  blow_up_lemma_restricted_proved.{u, v} r Δ hδ hγ hκ

/-- Spanning specialization of the restricted Blow-Up Lemma: when the `κ`-balanced clusters `V i`
partition `G` and match exact fiber sizes `#{u : β | c u = i} = #(V i)`, the resulting restricted
copy `φ : H.Copy G` is bijective. -/
theorem blow_up_lemma_restricted_spanning.{u, v} (r Δ : ℕ) {δ γ κ : ℝ}
    (hδ : 0 < δ) (hγ : 0 < γ) (hκ : 1 ≤ κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ α₀ : ℝ, 0 < α₀ ∧
      ∀ {α : Type u} [Fintype α] [DecidableEq α] {β : Type v} [Fintype β]
        (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj]
        (H : SimpleGraph β) [DecidableRel H.Adj]
        (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α),
        (∀ u : β, H.degree u ≤ Δ) →
        (∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j)) →
        (∀ i j : Fin r, (#(V i) : ℝ) ≤ κ * (#(V j) : ℝ)) →
        (∀ i : Fin r, #{u : β | c u = i} = #(V i)) →
        univ.biUnion V = univ →
        (∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j)) →
        (∀ i : Fin r, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) →
        (∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) →
        ∃ φ : H.Copy G, Function.Bijective φ ∧ (∀ u : β, φ u ∈ V (c u)) ∧
          ∀ u ∈ S, φ u ∈ T u := by
  obtain ⟨ε, hε, α₀, hα₀, hblow⟩ := blow_up_lemma_restricted.{u, v} r Δ hδ hγ hκ
  refine ⟨ε, hε, α₀, hα₀,
    fun {α} _ _ {β} _ R G _ H _ V c S T hΔ hdisj hbal hcard hcover hsr hS hT ↦ ?_⟩
  obtain ⟨φ, hφV, hφT⟩ := hblow R G H V c S T hΔ hdisj hbal (fun i ↦ (hcard i).le) hsr hS hT
  have hcard_eq : Fintype.card β = Fintype.card α := by
    calc Fintype.card β
        = ∑ i : Fin r, #{u : β | c u = i} := by
          rw [← card_univ, card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ ↦ mem_univ _)]
      _ = ∑ i : Fin r, #(V i) := sum_congr rfl fun i _ ↦ hcard i
      _ = #(univ.biUnion V) := (card_biUnion fun i _ j _ hij ↦ hdisj i j hij).symm
      _ = Fintype.card α := by rw [hcover]; rfl
  exact ⟨φ, (Fintype.bijective_iff_injective_and_card φ).2 ⟨φ.injective, hcard_eq⟩, hφV, hφT⟩

/-! ### Section 4: Base Cases (under standard Lean axioms) for Restricted Blow-Up -/

section RestrictedBaseCases

private lemma exists_injOn_restrict_aux {α β : Type*} (a₀ : α) {S K : Finset β}
    {T : β → Finset α} (hKS : K ⊆ S) (hT : ∀ u ∈ S, #S ≤ #(T u)) :
    ∃ g : β → α, Set.InjOn g (K : Set β) ∧ ∀ u ∈ K, g u ∈ T u := by
  classical
  induction K using Finset.induction with
  | empty => exact ⟨fun _ ↦ a₀, by simp, by simp⟩
  | @insert u K hu ih =>
    obtain ⟨g, hginj, hgT⟩ := ih ((subset_insert u K).trans hKS)
    have hdiff : (T u \ K.image g).Nonempty := by
      rw [← ne_empty_iff_nonempty]
      intro hemp
      have h1 : #(T u) ≤ #K :=
        (card_le_card (sdiff_eq_empty_iff_subset.mp hemp)).trans card_image_le
      have h2 : #(insert u K) ≤ #S := card_le_card hKS
      have h3 : #S ≤ #(T u) := hT u (hKS (mem_insert_self u K))
      rw [card_insert_of_notMem hu] at h2; omega
    obtain ⟨v, hv⟩ := hdiff
    rw [mem_sdiff, mem_image] at hv
    refine ⟨Function.update g u v, ?_, fun x hx ↦ ?_⟩
    · rw [coe_insert, Set.injOn_insert hu]
      refine ⟨hginj.congr fun x hx ↦
        (Function.update_of_ne (ne_of_mem_of_not_mem hx hu) v g).symm, ?_⟩
      rintro ⟨y, hy, hyEq⟩
      rw [Function.update_self, Function.update_of_ne (ne_of_mem_of_not_mem hy hu) v g] at hyEq
      exact hv.2 ⟨y, hy, hyEq⟩
    · rcases mem_insert.mp hx with rfl | hxK
      · simpa using hv.1
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hxK hu)]; exact hgT x hxK

private lemma exists_embedding_restricted_part {α β : Type*}
    {V₀ : Finset α} {W₀ S₀ : Finset β} {T : β → Finset α}
    (hcard : #W₀ ≤ #V₀) (hS : S₀ ⊆ W₀) (hT : ∀ u ∈ S₀, T u ⊆ V₀ ∧ #S₀ ≤ #(T u)) :
    ∃ f : ↥W₀ ↪ ↥V₀, ∀ u : ↥W₀, u.val ∈ S₀ → (f u).val ∈ T u.val := by
  classical
  rcases S₀.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · have hex : Nonempty (↥W₀ ↪ ↥V₀) := Function.Embedding.nonempty_of_card_le
      (by rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
    exact ⟨Classical.choice hex, fun _ h ↦ False.elim (notMem_empty _ h)⟩
  · obtain ⟨a₀, _⟩ := card_pos.mp (lt_of_lt_of_le (card_pos.mpr ⟨u₀, hu₀⟩) (hT u₀ hu₀).2)
    obtain ⟨g, hginj, hgT⟩ := exists_injOn_restrict_aux a₀ Subset.rfl fun u hu ↦ (hT u hu).2
    have hgV : S₀.image g ⊆ V₀ := image_subset_iff.mpr fun u hu ↦ (hT u hu).1 (hgT u hu)
    have hrem : #(W₀ \ S₀) ≤ #(V₀ \ S₀.image g) := by
      rw [card_sdiff_of_subset hS, card_sdiff_of_subset hgV, card_image_of_injOn hginj]; omega
    let e : ↥(W₀ \ S₀) ↪ ↥(V₀ \ S₀.image g) := Classical.choice <|
      Function.Embedding.nonempty_of_card_le
        (by rw [Fintype.card_coe, Fintype.card_coe]; exact hrem)
    let fFun : ↥W₀ → ↥V₀ := fun u ↦
      if huS : u.val ∈ S₀ then ⟨g u.val, (hT u.val huS).1 (hgT u.val huS)⟩
      else ⟨(e ⟨u.val, mem_sdiff.mpr ⟨u.property, huS⟩⟩).val,
        (mem_sdiff.mp (e ⟨u.val, mem_sdiff.mpr ⟨u.property, huS⟩⟩).property).1⟩
    have hf_inj : Function.Injective fFun := fun u v huv ↦ by
      apply Subtype.ext
      have hval := congrArg Subtype.val huv
      by_cases huS : u.val ∈ S₀ <;> by_cases hvS : v.val ∈ S₀
      · simp only [fFun, huS, hvS, ↓reduceDIte] at hval; exact hginj huS hvS hval
      · simp only [fFun, huS, hvS, ↓reduceDIte] at hval
        exact False.elim ((mem_sdiff.mp (e _).property).2 (hval ▸ mem_image_of_mem g huS))
      · simp only [fFun, huS, hvS, ↓reduceDIte] at hval
        exact False.elim ((mem_sdiff.mp (e _).property).2 (hval.symm ▸ mem_image_of_mem g hvS))
      · simp only [fFun, huS, hvS, ↓reduceDIte] at hval
        exact congrArg (Subtype.val : ↥(W₀ \ S₀) → β) (e.injective (Subtype.ext hval))
    exact ⟨⟨fFun, hf_inj⟩, fun u huS ↦ by simp [fFun, huS, hgT u.val huS]⟩

/-- Complete-partite base case under standard Lean axioms of the restricted Blow-Up Lemma
(arbitrary maximum degree):
when all edges of `R` correspond to complete bipartite pairs between the pairwise-disjoint clusters
`V i` and every restricted vertex `u ∈ S` has at least `#{w ∈ S | c w = c u}` target candidates in
`T u ⊆ V (c u)`, greedy matching inside each cluster produces a cluster-respecting copy `φ` with
`φ u ∈ T u` for all `u ∈ S`. -/
theorem exists_copy_restricted_of_complete_between {α β : Type*} [Fintype β]
    {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α) (H : SimpleGraph β)
    (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hcomp : ∀ i j : Fin r, R.Adj i j → ∀ a ∈ V i, ∀ b ∈ V j, G.Adj a b)
    (hT : ∀ u ∈ S, T u ⊆ V (c u) ∧ #{w ∈ S | c w = c u} ≤ #(T u)) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  let W : Fin r → Finset β := fun i ↦ {u : β | c u = i}
  let S' : Fin r → Finset β := fun i ↦ {u ∈ S | c u = i}
  have hSsub : ∀ i : Fin r, S' i ⊆ W i := fun i u hu ↦
    mem_filter.mpr ⟨mem_univ u, (mem_filter.mp hu).2⟩
  have hTi : ∀ i : Fin r, ∀ u ∈ S' i, T u ⊆ V i ∧ #(S' i) ≤ #(T u) := fun i u hu ↦ by
    rcases mem_filter.mp hu with ⟨huS, hcu⟩; simpa [S', hcu] using hT u huS
  choose f hfT using fun i : Fin r ↦ exists_embedding_restricted_part (hcard i) (hSsub i) (hTi i)
  let g : β → α := fun u ↦ (f (c u) ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩).val
  have hg_mem : ∀ u : β, g u ∈ V (c u) :=
      fun u ↦ (f (c u) ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩).property
  have hg_inj : Function.Injective g := fun u v huv ↦ by
    have hcu : c u = c v := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (c u) (c v) hne) (hg_mem u) (huv ▸ hg_mem v)
    generalize hi : c u = i
    have hj : c v = i := hcu.symm.trans hi
    have hsub : (⟨u, mem_filter.mpr ⟨mem_univ u, hi⟩⟩ : W i) =
        ⟨v, mem_filter.mpr ⟨mem_univ v, hj⟩⟩ := by
      apply (f i).injective; apply Subtype.ext
      have hgu : g u = (f i ⟨u, mem_filter.mpr ⟨mem_univ u, hi⟩⟩).val := by cases hi; rfl
      have hgv : g v = (f i ⟨v, mem_filter.mpr ⟨mem_univ v, hj⟩⟩).val := by cases hj; rfl
      rw [← hgu, ← hgv, huv]
    exact congrArg Subtype.val hsub
  refine ⟨⟨⟨g, fun {u v} huv ↦ hcomp (c u) (c v) (c.map_rel huv) (g u) (hg_mem u) (g v) (hg_mem v)⟩,
    hg_inj⟩, hg_mem, fun u huS ↦
    hfT (c u) ⟨u, mem_filter.mpr ⟨mem_univ u, rfl⟩⟩ (mem_filter.mpr ⟨huS, rfl⟩)⟩

/-- Degree-zero base case under standard Lean axioms (`Δ = 0`) of the restricted Blow-Up Lemma: an
edgeless pattern
graph embeds cluster-respectingly with all target restrictions satisfied into any host graph `G`
whenever the pairwise-disjoint clusters accommodate the fibers and each `u ∈ S` has at least
`#{w ∈ S | c w = c u}` targets in `T u ⊆ V (c u)`. -/
theorem exists_copy_restricted_of_degree_zero {α β : Type*} [Fintype β]
    {r : ℕ} (R : SimpleGraph (Fin r)) (G : SimpleGraph α)
    (H : SimpleGraph β) [DecidableRel H.Adj]
    (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α)
    (hdeg : ∀ u : β, H.degree u = 0)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hT : ∀ u ∈ S, T u ⊆ V (c u) ∧ #{w ∈ S | c w = c u} ≤ #(T u)) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  let c' : H →g (⊥ : SimpleGraph (Fin r)) :=
    { toFun := c
      map_rel' := fun {u v} huv ↦ by
        have hpos : 0 < H.degree u := card_pos.mpr ⟨v, (mem_neighborFinset H u v).mpr huv⟩
        have hzero := hdeg u; omega }
  exact exists_copy_restricted_of_complete_between ⊥ G H V c' S T hdisj hcard
    (fun _ _ h ↦ False.elim h) hT

/-- Small-cluster base case under standard Lean axioms of the restricted Blow-Up Lemma: if `ε < δ`
and every cluster
satisfies `#(V i) * ε ≤ 1`, then `(ε, δ)`-super-regularity along edges of `R` forces complete
adjacency between adjacent clusters and yields a restricted copy whenever every `u ∈ S` satisfies
`T u ⊆ V (c u)` and `#{w ∈ S | c w = c u} ≤ #(T u)`. -/
theorem exists_copy_restricted_of_isSuperRegular_small_clusters {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] {r : ℕ} {ε δ : ℝ}
    (R : SimpleGraph (Fin r)) (G : SimpleGraph α) [DecidableRel G.Adj] (H : SimpleGraph β)
    (V : Fin r → Finset α) (c : H →g R) (S : Finset β) (T : β → Finset α)
    (hεδ : ε < δ) (hsmall : ∀ i : Fin r, (#(V i) : ℝ) * ε ≤ 1)
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (V i) (V j))
    (hcard : ∀ i : Fin r, #{u : β | c u = i} ≤ #(V i))
    (hsr : ∀ i j : Fin r, R.Adj i j → G.IsSuperRegular ε δ (V i) (V j))
    (hT : ∀ u ∈ S, T u ⊆ V (c u) ∧ #{w ∈ S | c w = c u} ≤ #(T u)) :
    ∃ φ : H.Copy G, (∀ u : β, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u :=
  exists_copy_restricted_of_complete_between R G H V c S T hdisj hcard
    (fun i j hij ↦ (hsr i j hij).isCompleteBetween_of_card_le hεδ (hsmall i) (hsmall j)) hT

end RestrictedBaseCases

/-! ### Section 5: Sharpness Counterexamples (under standard Lean axioms) for Restricted Blow-Up -/

section RestrictedSharpness

private lemma degree_matching_fin2 {n : ℕ} (u : Fin 2 × Fin n) :
    (⟨fun x y ↦ x.1 ≠ y.1 ∧ x.2 = y.2, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩,
      ⟨fun _ h ↦ h.1 rfl⟩⟩ : SimpleGraph (Fin 2 × Fin n)).degree u = 1 := by
  let H : SimpleGraph (Fin 2 × Fin n) :=
    ⟨fun x y ↦ x.1 ≠ y.1 ∧ x.2 = y.2, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩
  rcases u with ⟨u1, u2⟩
  have hnb : H.neighborFinset (u1, u2) = {(u1 + 1, u2)} := by
    ext ⟨v1, v2⟩
    simp only [mem_neighborFinset, mem_singleton, Prod.mk.injEq, H]
    exact ⟨fun ⟨hne, heq⟩ ↦ ⟨by fin_cases u1 <;> fin_cases v1 <;> simp_all, heq.symm⟩,
      fun ⟨h1, h2⟩ ↦ ⟨h1 ▸ by fin_cases u1 <;> decide, h2.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, card_singleton]

private lemma completeBipartite_clusters_setup {n : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : δ ≤ 1) :
    let V : Fin 2 → Finset (Fin 2 × Fin n) := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ univ
    (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
    (∀ i : Fin 2, #{u : Fin 2 × Fin n | u.1 = i} = #(V i)) ∧
    (∀ i j : Fin 2, i ≠ j →
      ((⊤ : SimpleGraph (Fin 2)).comap Prod.fst).IsSuperRegular ε δ (V i) (V j)) := by
  intro V
  refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [Finset.disjoint_left]
    exact fun x hx hy ↦ hij ((mem_singleton.mp (mem_product.mp hx).1).symm.trans
      (mem_singleton.mp (mem_product.mp hy).1))
  · have heq : ({u : Fin 2 × Fin n | u.1 = i} : Finset _) = V i := by
      ext ⟨j, k⟩; simp [V, eq_comm]
    rw [heq]
  · refine isSuperRegular_of_complete_between hε hδ fun a ha b hb ↦ ?_
    change a.1 ≠ b.1
    rw [mem_singleton.mp (mem_product.mp ha).1, mem_singleton.mp (mem_product.mp hb).1]
    exact hij

private lemma card_filter_lt_fin {n k : ℕ} (hk : k ≤ n) :
    #(univ.filter fun j : Fin n ↦ j.val < k) = k := by
  let e : Fin k → Fin n := fun j ↦ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩
  have hEq : (univ.filter fun j : Fin n ↦ j.val < k) = univ.image e := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, e]
    exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.isLt⟩
  have he_inj : Function.Injective e := fun _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  rw [hEq, card_image_of_injective _ he_inj, card_fin]

/-- Sharpness of the positive target-density threshold (`γ > 0`): for any `ε > 0`, `δ ≤ 1`, and
`α₀ > 0`, the complete bipartite graph `K_{n, n}` with a single restricted vertex assigned the
empty target set satisfies every hypothesis of `blow_up_lemma_restricted` at `γ = 0`, yet admits
no copy satisfying the target restriction. -/
theorem not_blow_up_restricted_of_empty_target {ε δ α₀ : ℝ}
    (hε : 0 < ε) (hδ : δ ≤ 1) (hα₀ : 0 < α₀) :
    ∃ (n : ℕ) (hn : 1 ≤ n),
      let G : SimpleGraph (Fin 2 × Fin n) := (⊤ : SimpleGraph (Fin 2)).comap Prod.fst
      let H : SimpleGraph (Fin 2 × Fin n) :=
        ⟨fun u v ↦ u.1 ≠ v.1 ∧ u.2 = v.2, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩
      let V : Fin 2 → Finset (Fin 2 × Fin n) := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ univ
      let c : H →g (⊤ : SimpleGraph (Fin 2)) := ⟨Prod.fst, fun h ↦ h.1⟩
      let S : Finset (Fin 2 × Fin n) := {(0, ⟨0, hn⟩)}
      let T : Fin 2 × Fin n → Finset (Fin 2 × Fin n) := fun _ ↦ ∅
      (∀ u, H.degree u = 1) ∧
      (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
      (∀ i : Fin 2, #{u | c u = i} = #(V i)) ∧
      (∀ i j : Fin 2, i ≠ j → G.IsSuperRegular ε δ (V i) (V j)) ∧
      (∀ i : Fin 2, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) ∧
      (∀ u ∈ S, T u ⊆ V (c u) ∧ (0 : ℝ) * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) ∧
      ¬ ∃ φ : H.Copy G, (∀ u, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / α₀)
  refine ⟨max m 1, le_max_right _ _, ?_⟩
  intro G H V c S T
  obtain ⟨hdisj, hcard, hsr⟩ := completeBipartite_clusters_setup (n := max m 1) hε hδ
  have hn_pos : (0 : ℝ) < (max m 1 : ℕ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (le_max_right m 1))
  have hαn : (1 : ℝ) ≤ α₀ * (max m 1 : ℕ) := by
    have hm1 : 1 / α₀ < (max m 1 : ℕ) := hm.trans_le (by exact_mod_cast le_max_left m 1)
    linarith [(div_lt_iff₀ hα₀).mp hm1]
  have hcardV : ∀ i : Fin 2, #(V i) = max m 1 := fun i ↦ by simp [V]
  refine ⟨degree_matching_fin2, hdisj, hcard, hsr, ?_,
    fun _ _ ↦ ⟨empty_subset _, by simp [T]⟩, ?_⟩
  · intro i
    rw [hcardV i]
    fin_cases i
    · change (#({u ∈ S | c u = 0} : Finset _) : ℝ) ≤ α₀ * (max m 1 : ℕ)
      have hS0 : ({u ∈ S | c u = 0} : Finset _) = S := by
        ext ⟨j, k⟩; simp only [S, mem_filter, mem_singleton, Prod.mk.injEq, c,
          and_iff_left_iff_imp]; exact fun h ↦ h.1
      rw [hS0]; simpa [S] using hαn
    · change (#({u ∈ S | c u = 1} : Finset _) : ℝ) ≤ α₀ * (max m 1 : ℕ)
      have hS1 : ({u ∈ S | c u = 1} : Finset _) = ∅ := by
        ext ⟨j, k⟩; simp only [S, mem_filter, mem_singleton, Prod.mk.injEq, c, notMem_empty,
          iff_false]; rintro ⟨⟨rfl, _⟩, h⟩; change (0 : Fin 2) = 1 at h; exact absurd h (by decide)
      rw [hS1]; simpa using mul_nonneg hα₀.le hn_pos.le
  · rintro ⟨_, _, hφT⟩
    exact notMem_empty _ (hφT (0, ⟨0, le_max_right m 1⟩) (mem_singleton_self _))

/-- Sharpness of the restricted-vertex fraction cap (`α₀ ≤ γ`): for any `ε > 0`, `δ ≤ 1`,
`0 < γ < 1`, and `α₀ > γ`, the complete bipartite graph `K_{n, n}` (for large `n`) with `m + 1`
restricted vertices in cluster `0` sharing a common `m`-element target set `A ⊆ V 0` (where
`γ * n ≤ m` and `m + 1 ≤ α₀ * n`) satisfies every hypothesis of `blow_up_lemma_restricted` at
parameters `(ε, δ, γ, α₀)`, yet admits no injective embedding respecting `T`. -/
theorem not_blow_up_restricted_of_large_restricted_set {ε δ γ α₀ : ℝ}
    (hε : 0 < ε) (hδ : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hγα : γ < α₀) :
    ∃ n : ℕ, 2 ≤ n ∧
      let G : SimpleGraph (Fin 2 × Fin n) := (⊤ : SimpleGraph (Fin 2)).comap Prod.fst
      let H : SimpleGraph (Fin 2 × Fin n) :=
        ⟨fun u v ↦ u.1 ≠ v.1 ∧ u.2 = v.2, ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩
      let V : Fin 2 → Finset (Fin 2 × Fin n) := fun i ↦ ({i} : Finset (Fin 2)) ×ˢ univ
      let c : H →g (⊤ : SimpleGraph (Fin 2)) := ⟨Prod.fst, fun h ↦ h.1⟩
      ∃ (S : Finset (Fin 2 × Fin n)) (T : Fin 2 × Fin n → Finset (Fin 2 × Fin n)),
        (∀ u, H.degree u = 1) ∧
        (∀ i j : Fin 2, i ≠ j → Disjoint (V i) (V j)) ∧
        (∀ i : Fin 2, #{u | c u = i} = #(V i)) ∧
        (∀ i j : Fin 2, i ≠ j → G.IsSuperRegular ε δ (V i) (V j)) ∧
        (∀ i : Fin 2, (#{u ∈ S | c u = i} : ℝ) ≤ α₀ * (#(V i) : ℝ)) ∧
        (∀ u ∈ S, T u ⊆ V (c u) ∧ γ * (#(V (c u)) : ℝ) ≤ (#(T u) : ℝ)) ∧
        ¬ ∃ φ : H.Copy G, (∀ u, φ u ∈ V (c u)) ∧ ∀ u ∈ S, φ u ∈ T u := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max (2 / (α₀ - γ)) (2 / (1 - γ)))
  let n : ℕ := max k 2
  have hn_gt_α : 2 / (α₀ - γ) < (n : ℝ) :=
    ((le_max_left _ _).trans_lt hk).trans_le (by exact_mod_cast le_max_left k 2)
  have hn_gt_1 : 2 / (1 - γ) < (n : ℝ) :=
    ((le_max_right _ _).trans_lt hk).trans_le (by exact_mod_cast le_max_left k 2)
  let m : ℕ := Nat.ceil (γ * (n : ℝ))
  have hm_ge : γ * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < γ * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm1_le_α : (m : ℝ) + 1 ≤ α₀ * (n : ℝ) := by
    linarith [(div_lt_iff₀ (sub_pos.mpr hγα)).mp hn_gt_α]
  have hm1_le_n : m + 1 ≤ n := by
    have hmul := (div_lt_iff₀ (sub_pos.mpr hγ1)).mp hn_gt_1
    exact_mod_cast (by push_cast; linarith : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ))
  refine ⟨n, le_max_right k 2, ?_⟩
  intro G H V c
  obtain ⟨hdisj, hcard, hsr⟩ := completeBipartite_clusters_setup (n := n) hε hδ
  let S : Finset (Fin 2 × Fin n) :=
    ({0} : Finset (Fin 2)) ×ˢ (univ.filter fun j : Fin n ↦ j.val < m + 1)
  let A : Finset (Fin 2 × Fin n) :=
    ({0} : Finset (Fin 2)) ×ˢ (univ.filter fun j : Fin n ↦ j.val < m)
  let T : Fin 2 × Fin n → Finset (Fin 2 × Fin n) := fun _ ↦ A
  have hcardV : ∀ i : Fin 2, #(V i) = n := fun i ↦ by simp [V]
  have hcardS : #S = m + 1 := by
    simp only [S, card_product, card_singleton, one_mul]; exact card_filter_lt_fin hm1_le_n
  have hcardA : #A = m := by
    simp only [A, card_product, card_singleton, one_mul]; exact card_filter_lt_fin (by omega)
  refine ⟨S, T, degree_matching_fin2, hdisj, hcard, hsr, ?_, ?_, ?_⟩
  · intro i
    rw [hcardV i]
    fin_cases i
    · change (#({u ∈ S | c u = 0} : Finset _) : ℝ) ≤ α₀ * (n : ℝ)
      have hS0 : ({u ∈ S | c u = 0} : Finset _) = S := by
        ext ⟨j, k⟩
        simp only [S, mem_filter, mem_product, mem_singleton, mem_univ, true_and, c,
          and_iff_left_iff_imp]; exact fun h ↦ h.1
      rw [hS0, hcardS]; push_cast; exact hm1_le_α
    · change (#({u ∈ S | c u = 1} : Finset _) : ℝ) ≤ α₀ * (n : ℝ)
      have hS1 : ({u ∈ S | c u = 1} : Finset _) = ∅ := by
        ext ⟨j, k⟩
        simp only [S, mem_filter, mem_product, mem_singleton, mem_univ, true_and, c,
          notMem_empty, iff_false]
        rintro ⟨⟨rfl, _⟩, h⟩; change (0 : Fin 2) = 1 at h; exact absurd h (by decide)
      rw [hS1, card_empty, Nat.cast_zero]
      exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  · intro u hu
    have hcu : c u = 0 := mem_singleton.mp (mem_product.mp hu).1
    rw [hcu]
    refine ⟨fun x hx ↦ ?_, by rw [hcardV 0]; simpa [T, hcardA] using hm_ge⟩
    simp only [T, A, V, mem_product, mem_singleton, mem_filter, mem_univ, and_true] at hx ⊢
    exact hx.1
  · rintro ⟨φ, _, hφT⟩
    have hle : #(S.image φ) ≤ #A := card_le_card (image_subset_iff.mpr fun u hu ↦ hφT u hu)
    have hφ_inj : Function.Injective (φ : Fin 2 × Fin n → _) := fun _ _ h ↦ φ.injective h
    rw [card_image_of_injective _ hφ_inj, hcardS, hcardA] at hle; omega

end RestrictedSharpness

end SimpleGraph
