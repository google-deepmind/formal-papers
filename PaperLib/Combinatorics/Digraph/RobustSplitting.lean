module

public import PaperLib.Combinatorics.Digraph.DirectedRegularity

import PaperLib.Probability.Concentration.UniformSubset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sequential Random Partitioning and Splitting of Robust Out-Expanders

This module proves the sequential hypergeometric random partition lemma and the robust
out-expander splitting lemma in Lean with standard axioms,
building on `PaperLib.Combinatorics.Digraph.DirectedRegularity` and
`PaperLib.Probability.Concentration.UniformSubset`:

1. **Sequential random partition**: `ProbabilityTheory.exists_sequential_powersetCard_partition`
   iteratively samples exact-size subsets via `Finset.powersetCard` concentration to partition a
   finite ground set while preserving the densities of an arbitrary finite family of target sets.
2. **Splitting robust out-expanders**: `Digraph.exists_split_robustOutExpander_of_bounds` and
   `Digraph.exists_split_robustOutExpander` establish that in the hierarchy
   `0 < 1/n₀ ≪ ν' ≪ ε ≪ ν ≪ τ ≪ τ' ≪ η`, every sufficiently large `n`-vertex robust
   `(ν, τ)`-out-expander `G` with `δ^0(G) ≥ η * n` admits a partition `{W₀, W₁, ..., W_t}` for
   any prescribed `W₀` (`|W₀| ≤ ε^(1/4) * n`) and sizes `m_i ≥ ε^(1/3) * n` such that each
   `G[W_i]` is a robust `(ν', τ')`-out-expander and every vertex sends and receives at least
   `η * m_i / 4` arcs to/from each `W_i`.

## Main declarations

* `ProbabilityTheory.exists_sequential_powersetCard_partition`
* `Digraph.exists_split_robustOutExpander_of_bounds`
* `Digraph.exists_split_robustOutExpander`
-/

@[expose] public section

open Finset Fintype

/-! ### Section 1: Sequential Random Partition via Hypergeometric Concentration -/

namespace ProbabilityTheory

private lemma exp_neg_lt_four_div_sq {x : ℝ} (hx : 0 < x) : Real.exp (-x) < 4 / x ^ 2 := by
  have hx2 : 0 < x / 2 := by linarith
  have h1 : x / 2 < Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  have h2 : (x / 2) ^ 2 < Real.exp x := by
    calc (x / 2) ^ 2 < (Real.exp (x / 2)) ^ 2 := pow_lt_pow_left₀ h1 hx2.le (by norm_num)
      _ = Real.exp x := by rw [← Real.exp_natCast_mul]; congr 1; ring
  rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos x) (sq_pos_of_pos hx)]
  linarith [show (x / 2) ^ 2 = x ^ 2 / 4 by ring]

private lemma exists_powersetCard_inter_close {V ι : Type*} [DecidableEq V] [Fintype ι]
    {A : Finset V} {q : ℕ} (hq : 0 < q) (hqA : q ≤ #A) (B : ι → Finset V) {δ : ι → ℝ}
    (hδ : ∀ b : ι, 0 ≤ δ b) (hub : ∑ b : ι, 2 * Real.exp (-2 * (δ b) ^ 2 * (q : ℝ)) < 1) :
    ∃ Q ∈ A.powersetCard q, ∀ b : ι,
      |(#(Q ∩ B b) : ℝ) - (q : ℝ) * (#(B b ∩ A) : ℝ) / (#A : ℝ)| < δ b * (q : ℝ) := by
  let Ω : Finset (Finset V) := A.powersetCard q
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) :=
    Nat.cast_pos.mpr (by rw [card_powersetCard]; exact Nat.choose_pos hqA)
  let Bad : ι → Finset (Finset V) := fun b ↦
    Ω.filter fun Q ↦ δ b * (q : ℝ) ≤ |(#(Q ∩ B b) : ℝ) - (q : ℝ) * (#(B b ∩ A) : ℝ) / (#A : ℝ)|
  have htail : ∀ b : ι, (#(Bad b) : ℝ) / (#Ω : ℝ) ≤ 2 * Real.exp (-2 * (δ b) ^ 2 * (q : ℝ)) := by
    intro b
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have h1 := powersetCard_card_inter_tail (A := A) (B := B b ∩ A) inter_subset_right
      hq hqA (mul_nonneg (hδ b) hq_pos.le)
    have hflt : Ω.filter (fun Q ↦ δ b * (q : ℝ) ≤
        |(#(Q ∩ (B b ∩ A)) : ℝ) - (q : ℝ) * (#(B b ∩ A) : ℝ) / (#A : ℝ)|) = Bad b := by
      ext Q; simp only [Bad, mem_filter, Ω, mem_powersetCard]
      refine and_congr_right fun ⟨hQA, _⟩ ↦ ?_
      rw [show Q ∩ (B b ∩ A) = Q ∩ B b by
        ext x; simp only [mem_inter]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hQA h1⟩⟩]
    rw [hflt] at h1
    refine h1.trans_eq ?_; congr 1; field_simp [hq_pos.ne']
  have hsum_bad : (#(univ.biUnion Bad) : ℝ) < (#Ω : ℝ) := by
    have hle2 : (#(univ.biUnion Bad) : ℝ) ≤ ∑ b : ι, (#(Bad b) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have hle3 : ∑ b : ι, (#(Bad b) : ℝ) ≤
        (∑ b : ι, 2 * Real.exp (-2 * (δ b) ^ 2 * (q : ℝ))) * (#Ω : ℝ) := by
      rw [sum_mul]; exact sum_le_sum fun b _ ↦ (div_le_iff₀ hΩ_pos).mp (htail b)
    exact (hle2.trans hle3).trans_lt (by nlinarith)
  have hdiff_pos : 0 < #(Ω \ univ.biUnion Bad) := by
    have h1 : #(univ.biUnion Bad) < #Ω := by exact_mod_cast hsum_bad
    have h2 := card_sdiff_add_card_inter Ω (univ.biUnion Bad)
    have h3 : #(Ω ∩ univ.biUnion Bad) ≤ #(univ.biUnion Bad) := card_le_card inter_subset_right
    omega
  obtain ⟨Q, hQ⟩ := Finset.card_pos.mp hdiff_pos
  rcases mem_sdiff.mp hQ with ⟨hQΩ, hQnBad⟩
  refine ⟨Q, hQΩ, fun b ↦ by_contra fun hge ↦ ?_⟩
  push Not at hge
  exact hQnBad (mem_biUnion.mpr ⟨b, mem_univ _, mem_filter.mpr ⟨hQΩ, hge⟩⟩)

private lemma exists_sequential_powersetCard_partition_aux {V ι : Type*} [DecidableEq V]
    (B : ι → Finset V) {δ : ι → ℝ} (hδ : ∀ b, 0 < δ b) {M_max m_min : ℝ} (hm_min : 0 < m_min) :
    ∀ (t : ℕ), 0 < t → ∀ (A : Finset V) (m : Fin t → ℕ),
      ∑ i : Fin t, m i = #A → (#A : ℝ) ≤ M_max → (∀ i : Fin t, m_min ≤ (m i : ℝ)) →
      (∀ (A_cur : Finset V) (q : ℕ), A_cur ⊆ A → m_min ≤ (q : ℝ) → q ≤ #A_cur →
        ∃ Q ∈ A_cur.powersetCard q, ∀ b : ι,
          |(#(Q ∩ B b) : ℝ) - (q : ℝ) * (#(B b ∩ A_cur) : ℝ) / (#A_cur : ℝ)| < δ b * (q : ℝ)) →
      ∃ W : Fin t → Finset V,
        (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧ univ.biUnion W = A ∧
        (∀ i : Fin t, #(W i) = m i) ∧
        (∀ i : Fin t, ∀ b : ι,
          |(#(W i ∩ B b) : ℝ) / (m i : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)| ≤
            δ b * (1 + ((t - 1 : ℕ) : ℝ) * (M_max / m_min))) := by
  intro t
  induction t with
  | zero => intro ht; omega
  | succ t ih =>
    intro _ A m hsum hAM hm_ge hstep
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨fun _ ↦ A, fun i j hij ↦ (hij (Fin.ext (by omega))).elim,
        by ext x; simp, fun i ↦ by rw [show i = 0 from Fin.ext (by omega)]; simpa using hsum.symm,
        fun i b ↦ ?_⟩
      have hm0 : #A = m 0 := by simpa using hsum.symm
      rw [show i = 0 from Fin.ext (by omega), ← hm0, inter_comm A (B b), sub_self, abs_zero]
      exact mul_nonneg (hδ b).le (by simp)
    · have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have hsum_succ : m 0 + ∑ j : Fin t, m j.succ = #A := by
        simpa [Fin.sum_univ_succ] using hsum
      have hm0_le : m 0 ≤ #A := by omega
      have hm0_pos : (0 : ℝ) < (m 0 : ℝ) := lt_of_lt_of_le hm_min (hm_ge 0)
      obtain ⟨Q, hQΩ, hQclose⟩ := hstep A (m 0) Subset.rfl (hm_ge 0) hm0_le
      rcases mem_powersetCard.mp hQΩ with ⟨hQA, hQcard⟩
      let A' : Finset V := A \ Q
      let m' : Fin t → ℕ := Fin.tail m
      have hA_sum : #A' + m 0 = #A := by
        have h1 := card_sdiff_add_card_inter A Q
        rwa [inter_eq_right.mpr hQA, hQcard] at h1
      have hsum' : ∑ j : Fin t, m' j = #A' := by dsimp [m', Fin.tail]; omega
      obtain ⟨W', hW'disj, hW'union, hW'card, hW'close⟩ :=
        ih ht_pos A' m' hsum' ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans hAM)
          (fun j ↦ hm_ge j.succ) fun A_cur q hsub hq hqA ↦
          hstep A_cur q (hsub.trans sdiff_subset) hq hqA
      let W : Fin (t + 1) → Finset V := Fin.cons Q W'
      have hA'_ge : m_min ≤ (#A' : ℝ) := by
        let j0 : Fin t := ⟨0, ht_pos⟩
        have hle : m' j0 ≤ #A' := hsum' ▸ single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ j0)
        exact (hm_ge j0.succ).trans (Nat.cast_le.mpr hle)
      have hA'_pos : (0 : ℝ) < (#A' : ℝ) := lt_of_lt_of_le hm_min hA'_ge
      have hA_pos : (0 : ℝ) < (#A : ℝ) := lt_of_lt_of_le hm0_pos (Nat.cast_le.mpr hm0_le)
      refine ⟨W, ?_, ?_, fun i ↦ Fin.cases hQcard hW'card i, fun i b ↦ Fin.cases ?_ (fun i' ↦ ?_) i⟩
      · refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) fun j' _ ↦
          disjoint_sdiff_self_right.mono_right (hW'union ▸ subset_biUnion_of_mem W' (mem_univ j')))
          (fun i' ↦ Fin.cases (fun _ ↦ (disjoint_sdiff_self_right.mono_right
            (hW'union ▸ subset_biUnion_of_mem W' (mem_univ i'))).symm)
            fun j' h ↦ hW'disj i' j' (fun h' ↦ h (congrArg Fin.succ h')))
      · ext x; simp only [mem_biUnion, mem_univ, true_and]
        refine ⟨fun ⟨i, hi⟩ ↦ Fin.cases (fun hiQ ↦ hQA hiQ) (fun i' hiW' ↦
          sdiff_subset (hW'union ▸ mem_biUnion.mpr ⟨i', mem_univ _, hiW'⟩)) i hi, fun hxA ↦ ?_⟩
        by_cases hxQ : x ∈ Q
        · exact ⟨0, hxQ⟩
        · have hxW' : x ∈ univ.biUnion W' := hW'union.symm ▸ mem_sdiff.mpr ⟨hxA, hxQ⟩
          obtain ⟨i', _, hi'⟩ := mem_biUnion.mp hxW'
          exact ⟨i'.succ, hi'⟩
      · have h1 : |(#(Q ∩ B b) : ℝ) / (m 0 : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)| < δ b := by
          rw [show (#(Q ∩ B b) : ℝ) / (m 0 : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ) =
              ((#(Q ∩ B b) : ℝ) - (m 0 : ℝ) * (#(B b ∩ A) : ℝ) / (#A : ℝ)) / (m 0 : ℝ) by
            field_simp [hm0_pos.ne'], abs_div, abs_of_pos hm0_pos, div_lt_iff₀ hm0_pos]
          exact hQclose b
        have h2 : (1 : ℝ) ≤ 1 + ((t + 1 - 1 : ℕ) : ℝ) * (M_max / m_min) := by
          have : 0 ≤ M_max / m_min := div_nonneg (hA_pos.le.trans hAM) hm_min.le
          simpa using mul_nonneg (Nat.cast_nonneg t) this
        exact h1.le.trans ((mul_one (δ b)).symm.trans_le (mul_le_mul_of_nonneg_left h2 (hδ b).le))
      · have hdisj : Disjoint (B b ∩ A') (Q ∩ B b) :=
          disjoint_sdiff_self_left.mono inter_subset_right inter_subset_left
        have hun : (B b ∩ A') ∪ (Q ∩ B b) = B b ∩ A := by
          ext x; simp only [mem_union, mem_inter, A', mem_sdiff]; tauto
        have hcard_sum_r : (#(B b ∩ A') : ℝ) + (#(Q ∩ B b) : ℝ) = (#(B b ∩ A) : ℝ) := by
          exact_mod_cast (by rw [← card_union_of_disjoint hdisj, hun] :
            #(B b ∩ A') + #(Q ∩ B b) = #(B b ∩ A))
        have hA_sum_r : (#A' : ℝ) + (m 0 : ℝ) = (#A : ℝ) := by exact_mod_cast hA_sum
        have hsum_eq : (#A' : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ)) +
            (m 0 : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ)) = (#(B b ∩ A) : ℝ) := by
          rw [← add_mul, hA_sum_r, mul_div_cancel₀ _ hA_pos.ne']
        have hnum : (#(B b ∩ A') : ℝ) - (#A' : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ)) =
            -((#(Q ∩ B b) : ℝ) - (m 0 : ℝ) * (#(B b ∩ A) : ℝ) / (#A : ℝ)) := by
          rw [mul_div_assoc]; linarith
        have hnum_abs : |(#(B b ∩ A') : ℝ) - (#A' : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ))| <
            δ b * (m 0 : ℝ) := by rw [hnum, abs_neg]; exact hQclose b
        have hp_diff : |(#(B b ∩ A') : ℝ) / (#A' : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)| ≤
            δ b * (M_max / m_min) := by
          calc |(#(B b ∩ A') : ℝ) / (#A' : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)|
              = |(#(B b ∩ A') : ℝ) - (#A' : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ))| / (#A' : ℝ) := by
                rw [show (#(B b ∩ A') : ℝ) / (#A' : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ) =
                    ((#(B b ∩ A') : ℝ) - (#A' : ℝ) * ((#(B b ∩ A) : ℝ) / (#A : ℝ))) / (#A' : ℝ) by
                  field_simp [hA'_pos.ne'], abs_div, abs_of_pos hA'_pos]
            _ ≤ (δ b * (m 0 : ℝ)) / (#A' : ℝ) := div_le_div_of_nonneg_right hnum_abs.le hA'_pos.le
            _ ≤ (δ b * M_max) / m_min :=
                div_le_div₀ (mul_nonneg (hδ b).le (hA_pos.le.trans hAM))
                  (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hm0_le).trans hAM) (hδ b).le)
                  hm_min hA'_ge
            _ = δ b * (M_max / m_min) := by ring
        have htri := (abs_sub_le ((#(W' i' ∩ B b) : ℝ) / (m' i' : ℝ))
          ((#(B b ∩ A') : ℝ) / (#A' : ℝ)) ((#(B b ∩ A) : ℝ) / (#A : ℝ))).trans
          (add_le_add (hW'close i' b) hp_diff)
        have hcast_t : ((t + 1 - 1 : ℕ) : ℝ) = ((t - 1 : ℕ) : ℝ) + 1 := by
          have : t + 1 - 1 = (t - 1) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        calc |(#(W i'.succ ∩ B b) : ℝ) / (m i'.succ : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)|
            = |(#(W' i' ∩ B b) : ℝ) / (m' i' : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)| := rfl
          _ ≤ δ b * (1 + ((t - 1 : ℕ) : ℝ) * (M_max / m_min)) + δ b * (M_max / m_min) := htri
          _ = δ b * (1 + ((t + 1 - 1 : ℕ) : ℝ) * (M_max / m_min)) := by rw [hcast_t]; ring

/-- **Sequential hypergeometric random partition**: given a nonempty finite set `A : Finset V`,
a partition specification `m : Fin t → ℕ` with `∑ i, m i = #A` and `∀ i, ρ * #A ≤ m i` (`0 < ρ`),
a finite family of target sets `B : ι → Finset V`, and per-set tolerances `tol : ι → ℝ` with
`0 < tol_min ≤ tol b`, if the exponential union bound
`#ι * 2 * exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * #A)) < 1` holds, then `A` admits a partition
`W : Fin t → Finset V` with `#(W i) = m i` preserving all target ratios within `tol b`. -/
theorem exists_sequential_powersetCard_partition {V ι : Type*} [DecidableEq V] [Fintype ι]
    {t : ℕ} (ht : 0 < t) {A : Finset V} (hA : 0 < #A) (m : Fin t → ℕ)
    (hsum : ∑ i : Fin t, m i = #A) (B : ι → Finset V) {tol : ι → ℝ} {ρ tol_min : ℝ}
    (hρ : 0 < ρ) (htol_min : 0 < tol_min) (htol_le : ∀ b : ι, tol_min ≤ tol b)
    (hm_ge : ∀ i : Fin t, ρ * (#A : ℝ) ≤ (m i : ℝ))
    (hub : (Fintype.card ι : ℝ) * 2 *
      Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A : ℝ))) < 1) :
    ∃ W : Fin t → Finset V,
      (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧
      univ.biUnion W = A ∧
      (∀ i : Fin t, #(W i) = m i) ∧
      (∀ i : Fin t, ∀ b : ι,
        |(#(W i ∩ B b) : ℝ) / (m i : ℝ) - (#(B b ∩ A) : ℝ) / (#A : ℝ)| < tol b) := by
  let δ : ι → ℝ := fun b ↦ tol b * ρ ^ 2 / 2
  have hδ : ∀ b, 0 < δ b := fun b ↦ by
    have : 0 < tol b := htol_min.trans_le (htol_le b); dsimp [δ]; positivity
  have hA_pos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA
  have hm_min_pos : 0 < ρ * (#A : ℝ) := mul_pos hρ hA_pos
  have ht_le_inv : (t : ℝ) ≤ 1 / ρ := by
    rw [le_div_iff₀ hρ]
    have hsum_ge : (t : ℝ) * (ρ * (#A : ℝ)) ≤ (#A : ℝ) := by
      calc (t : ℝ) * (ρ * (#A : ℝ)) = ∑ _i : Fin t, (ρ * (#A : ℝ)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin t, (m i : ℝ) := sum_le_sum fun i _ ↦ hm_ge i
        _ = (#A : ℝ) := by exact_mod_cast hsum
    nlinarith
  have hfactor : 1 + ((t - 1 : ℕ) : ℝ) * ((#A : ℝ) / (ρ * (#A : ℝ))) ≤ 1 / ρ ^ 2 := by
    have hr : (#A : ℝ) / (ρ * (#A : ℝ)) = 1 / ρ := by field_simp [hA_pos.ne', hρ.ne']
    have ht1 : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by exact_mod_cast Nat.cast_sub ht
    rw [hr, ht1]
    calc 1 + ((t : ℝ) - 1) * (1 / ρ) = (ρ + (t : ℝ) - 1) / ρ := by field_simp [hρ.ne']; ring
      _ ≤ (t : ℝ) / ρ := div_le_div_of_nonneg_right (by
          have : ρ * (#A : ℝ) ≤ (#A : ℝ) := (hm_ge ⟨0, ht⟩).trans (Nat.cast_le.mpr
            (by rw [← hsum]; exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ _)))
          nlinarith) hρ.le
      _ ≤ (1 / ρ) / ρ := div_le_div_of_nonneg_right ht_le_inv hρ.le
      _ = 1 / ρ ^ 2 := by ring
  obtain ⟨W, hdisj, hunion, hcard, hclose⟩ :=
    exists_sequential_powersetCard_partition_aux B hδ hm_min_pos t ht A m hsum le_rfl hm_ge
      fun A_cur q _ hq hqA ↦ by
        refine exists_powersetCard_inter_close (by exact_mod_cast (lt_of_lt_of_le hm_min_pos hq))
          hqA B (fun b ↦ (hδ b).le) ?_
        have hterm : ∀ b : ι, 2 * Real.exp (-2 * (δ b) ^ 2 * (q : ℝ)) ≤
            2 * Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A : ℝ))) := fun b ↦ by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have hδ_le : tol_min * ρ ^ 2 / 2 ≤ δ b := by
            dsimp [δ]; exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (htol_le b) (sq_nonneg _)) (by norm_num)
          have hsq := pow_le_pow_left₀ (by positivity) hδ_le 2
          nlinarith
        calc ∑ b : ι, 2 * Real.exp (-2 * (δ b) ^ 2 * (q : ℝ))
            ≤ ∑ _b : ι, 2 * Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A : ℝ))) :=
              sum_le_sum fun b _ ↦ hterm b
          _ = (Fintype.card ι : ℝ) * 2 *
                Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A : ℝ))) := by
              rw [sum_const, card_univ, nsmul_eq_mul]; ring
          _ < 1 := hub
  refine ⟨W, hdisj, hunion, hcard, fun i b ↦ ?_⟩
  have h1 := hclose i b
  have h2 := mul_le_mul_of_nonneg_left hfactor (hδ b).le
  have h3 : δ b * (1 / ρ ^ 2) = tol b / 2 := by dsimp [δ]; field_simp [hρ.ne']
  have htol_pos : 0 < tol b := htol_min.trans_le (htol_le b)
  linarith

end ProbabilityTheory

/-! ### Section 2: Lifting Expansion and Splitting Robust Out-Expanders -/

namespace Digraph

section SplitRobust

private lemma ncard_inNeighborSet_induce_eq {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    (W : Finset V) (S' : Finset ↑(W : Set V)) (x : ↑(W : Set V)) :
    ((D.induce (W : Set V)).inNeighborSet x ∩ (S' : Set ↑(W : Set V))).ncard =
      #((S'.map ⟨Subtype.val, Subtype.val_injective⟩).filter fun u ↦ D.Adj u x.val) := by
  let e : ↑(W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hmap : ((D.induce (W : Set V)).inNeighborSet x ∩ (S' : Set ↑(W : Set V))).image Subtype.val =
      (((S'.map e).filter fun u ↦ D.Adj u x.val) : Set V) := by
    ext u
    simp only [Set.mem_image, Set.mem_inter_iff, mem_inNeighborSet_iff, induce_adj, mem_coe,
      mem_filter, mem_map, e, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨y, ⟨hyx, hyS⟩, hyu⟩ ↦ ⟨⟨y, hyS, hyu⟩, hyu ▸ hyx⟩,
      fun ⟨⟨y, hyS, hyu⟩, hux⟩ ↦ ⟨y, ⟨hyu ▸ hux, hyS⟩, hyu⟩⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hmap, Set.ncard_coe_finset]

private lemma isRobustOutExpander_induce_finset_iff {V : Type*} (D : Digraph V)
    [DecidableRel D.Adj] (W : Finset V) {ν τ : ℝ} :
    (D.induce (W : Set V)).IsRobustOutExpander ν τ ↔
      ∀ S : Finset V, S ⊆ W → τ * (#W : ℝ) ≤ (#S : ℝ) → (#S : ℝ) ≤ (1 - τ) * (#W : ℝ) →
        (#S : ℝ) + ν * (#W : ℝ) ≤
          (#(W.filter fun v ↦ ν * (#W : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)) : ℝ) := by
  classical
  rw [isRobustOutExpander_iff]
  let e : ↑(W : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hWcard : Fintype.card ↑(W : Set V) = #W := Fintype.card_coe W
  refine ⟨fun h S hSW hlow hhigh ↦ ?_, fun h S' hlow hhigh ↦ ?_⟩
  · let S' : Finset ↑(W : Set V) := W.attach.filter fun x ↦ x.val ∈ S
    have hS'map : S'.map e = S := by
      ext v; simp only [mem_map, S', mem_filter, e, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨x, ⟨_, hxS⟩, hxv⟩ ↦ hxv ▸ hxS, fun hv ↦ ⟨⟨v, hSW hv⟩, ⟨mem_attach _ _, hv⟩, rfl⟩⟩
    have hS'card : #S' = #S := by rw [← hS'map, card_map]
    have hexp := h S' (by rw [hWcard, hS'card]; exact hlow) (by rw [hWcard, hS'card]; exact hhigh)
    have hRN_sub : ((D.induce (W : Set V)).robustOutNeighborhood ν S').map e ⊆
        W.filter fun v ↦ ν * (#W : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ) := fun v hv ↦ by
      rcases mem_map.mp hv with ⟨x, hxRN, rfl⟩
      have hx := mem_robustOutNeighborhood_iff.mp hxRN
      rw [hWcard, ncard_inNeighborSet_induce_eq, hS'map] at hx
      exact mem_filter.mpr ⟨x.property, hx⟩
    have hle : (#((D.induce (W : Set V)).robustOutNeighborhood ν S') : ℝ) ≤ _ :=
      Nat.cast_le.mpr (card_map e ▸ card_le_card hRN_sub)
    rw [hWcard, hS'card] at hexp; exact hexp.trans hle
  · let S : Finset V := S'.map e
    have hScard : #S = #S' := card_map e
    have hexp := h S (fun v hv ↦ let ⟨x, _, hxv⟩ := mem_map.mp hv; hxv ▸ x.property)
      (by rw [← hWcard, hScard]; exact hlow) (by rw [← hWcard, hScard]; exact hhigh)
    have hRN_map : W.filter (fun v ↦ ν * (#W : ℝ) ≤ (#(S.filter fun u ↦ D.Adj u v) : ℝ)) ⊆
        ((D.induce (W : Set V)).robustOutNeighborhood ν S').map e := fun v hv ↦ by
      rcases mem_filter.mp hv with ⟨hvW, hdeg⟩
      refine mem_map.mpr ⟨⟨v, hvW⟩, mem_robustOutNeighborhood_iff.mpr ?_, rfl⟩
      rw [hWcard, ncard_inNeighborSet_induce_eq]; exact hdeg
    have hle : _ ≤ (#((D.induce (W : Set V)).robustOutNeighborhood ν S') : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hRN_map).trans_eq (card_map e))
    rw [hWcard]; rw [hScard] at hexp; exact hexp.trans hle

private lemma split_card_S_ub {V : Type*} [DecidableEq V] {W S : Finset V} {k : ℕ}
    (Vcl : Fin k → Finset V) {L δ_u δ_miss α : ℝ}
    (hVcl_sub : ∀ j : Fin k, Vcl j ⊆ W)
    (hVcl_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (Vcl j₁) (Vcl j₂))
    (hVcl_ub : ∀ j : Fin k, (#(Vcl j) : ℝ) ≤ (1 + δ_u) * L)
    (hmiss : (#(W \ univ.biUnion Vcl) : ℝ) ≤ δ_miss * (#W : ℝ))
    (hSW : S ⊆ W) (hα0 : 0 < α) :
    let Q := univ.filter fun j : Fin k ↦ α * (#(Vcl j) : ℝ) ≤ (#(S ∩ Vcl j) : ℝ)
    (#S : ℝ) ≤ (δ_miss + α) * (#W : ℝ) + (#Q : ℝ) * ((1 + δ_u) * L) := by
  intro Q
  have hS_split : S ⊆ (W \ univ.biUnion Vcl) ∪ (Q.biUnion Vcl) ∪
      ((univ \ Q).biUnion fun j ↦ S ∩ Vcl j) := fun v hv ↦ by
    by_cases hvU : v ∈ (univ : Finset (Fin k)).biUnion Vcl
    · obtain ⟨j, _, hvj⟩ := mem_biUnion.mp hvU
      by_cases hjQ : j ∈ Q
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j, hjQ, hvj⟩))
      · exact mem_union_right _ (mem_biUnion.mpr
          ⟨j, mem_sdiff.mpr ⟨mem_univ _, hjQ⟩, mem_inter.mpr ⟨hv, hvj⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hSW hv, hvU⟩))
  have hc : (#S : ℝ) ≤ (#(W \ univ.biUnion Vcl) : ℝ) + (#(Q.biUnion Vcl) : ℝ) +
      (#((univ \ Q).biUnion fun j ↦ S ∩ Vcl j) : ℝ) := by
    exact_mod_cast (card_le_card hS_split).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hVcl_sum : (∑ j : Fin k, (#(Vcl j) : ℝ)) ≤ (#W : ℝ) := by
    have hle : #(univ.biUnion Vcl) ≤ #W := card_le_card (biUnion_subset.mpr fun j _ ↦ hVcl_sub j)
    rw [card_biUnion (fun a _ b _ hab ↦ hVcl_disj a b hab)] at hle; exact_mod_cast hle
  have hQ_sum : (#(Q.biUnion Vcl) : ℝ) ≤ (#Q : ℝ) * ((1 + δ_u) * L) := by
    rw [card_biUnion (fun a _ b _ hab ↦ hVcl_disj a b hab), Nat.cast_sum]
    calc ∑ j ∈ Q, (#(Vcl j) : ℝ) ≤ ∑ _j ∈ Q, ((1 + δ_u) * L) := sum_le_sum fun j _ ↦ hVcl_ub j
      _ = (#Q : ℝ) * ((1 + δ_u) * L) := by rw [sum_const, nsmul_eq_mul]
  have hNQ_sum : (#((univ \ Q).biUnion fun j ↦ S ∩ Vcl j) : ℝ) ≤ α * (#W : ℝ) := by
    calc (#((univ \ Q).biUnion fun j ↦ S ∩ Vcl j) : ℝ)
        ≤ ∑ j ∈ univ \ Q, (#(S ∩ Vcl j) : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ j ∈ univ \ Q, α * (#(Vcl j) : ℝ) := sum_le_sum fun j hj ↦ by
          have hj_not := (mem_sdiff.mp hj).2
          rw [mem_filter, not_and, not_le] at hj_not; exact (hj_not (mem_univ _)).le
      _ = α * ∑ j ∈ univ \ Q, (#(Vcl j) : ℝ) := by rw [← mul_sum]
      _ ≤ α * ∑ j : Fin k, (#(Vcl j) : ℝ) := mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ ↦ Nat.cast_nonneg _)) hα0.le
      _ ≤ α * (#W : ℝ) := mul_le_mul_of_nonneg_left hVcl_sum hα0.le
  linarith

private lemma cluster_good_subset_RN {V : Type*} [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {W : Finset V} (S : Finset V) {k : ℕ} (hk0 : 0 < k)
    (Vcl : Fin k → Finset V) (R : Digraph (Fin k))
    {ε' d' ν_R L δ_u δ_cov α ν' : ℝ}
    (hVcl_sub : ∀ j : Fin k, Vcl j ⊆ W)
    (hVcl_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (Vcl j₁) (Vcl j₂))
    (hL_pos : 0 < L) (hVcl_lb : ∀ j : Fin k, (1 - δ_u) * L ≤ (#(Vcl j) : ℝ))
    (hkL_lb : (1 - δ_cov) * (#W : ℝ) ≤ (k : ℝ) * L) (hkL_ub : (k : ℝ) * L ≤ (#W : ℝ))
    (hR_pairs : ∀ j j' : Fin k, R.Adj j j' →
      G.IsDirUniform ε' (Vcl j) (Vcl j') ∧ d' ≤ G.dirPairDensity (Vcl j) (Vcl j'))
    (hε'0 : 0 < ε') (hνR0 : 0 < ν_R) (hδu_half : δ_u ≤ 1 / 2) (hα0 : 0 < α)
    (hε'_α : ε' ≤ α) (hd'_ε : ε' ≤ d')
    (hν'_1 : ν' ≤ (ν_R / 2) * (d' - ε') * α * (1 - δ_u) * (1 - δ_cov)) :
    let Q := univ.filter fun j : Fin k ↦ α * (#(Vcl j) : ℝ) ≤ (#(S ∩ Vcl j) : ℝ)
    let RN := W.filter fun v ↦ ν' * (#W : ℝ) ≤ (#(S.filter fun u ↦ G.Adj u v) : ℝ)
    ∀ j' ∈ R.robustOutNeighborhood ν_R Q, ∃ Bad : Finset V, Bad ⊆ Vcl j' ∧
      (#Bad : ℝ) < 2 * ε' * (#(Vcl j') : ℝ) ∧ Vcl j' \ Bad ⊆ RN := by
  classical
  intro Q RN j' hj'
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hnW_pos : (0 : ℝ) < (#W : ℝ) := lt_of_lt_of_le (mul_pos hk_pos hL_pos) hkL_ub
  let Q_in : Finset (Fin k) := Q.filter fun j ↦ R.Adj j j'
  have hQin_card : ν_R * (k : ℝ) ≤ (#Q_in : ℝ) := by
    have h1 := mem_robustOutNeighborhood_iff.mp hj'
    rw [Fintype.card_fin] at h1
    have hnc : (R.inNeighborSet j' ∩ (Q : Set (Fin k))).ncard = #Q_in := by
      rw [← Set.ncard_coe_finset]; congr 1; ext j; simp [Q_in, and_comm]
    rwa [hnc] at h1
  have hQin_pos : 0 < #Q_in := by exact_mod_cast lt_of_lt_of_le (mul_pos hνR0 hk_pos) hQin_card
  have hVcl_pos : ∀ a : Fin k, 0 < #(Vcl a) := fun a ↦ by
    exact_mod_cast lt_of_lt_of_le (mul_pos (by linarith) hL_pos) (hVcl_lb a)
  let Bad_pair : Fin k → Finset V := fun j ↦
    (Vcl j').filter fun v ↦ (#((S ∩ Vcl j).filter fun u ↦ G.Adj u v) : ℝ) <
      (d' - ε') * (#(S ∩ Vcl j) : ℝ)
  have hBad_pair : ∀ j ∈ Q_in, (#(Bad_pair j) : ℝ) < (#(Vcl j') : ℝ) * ε' := fun j hj ↦ by
    have hSj_lb : (#(Vcl j) : ℝ) * ε' ≤ (#(S ∩ Vcl j) : ℝ) :=
      ((mul_comm (#(Vcl j) : ℝ) ε').trans_le
        (mul_le_mul_of_nonneg_right hε'_α (Nat.cast_nonneg _))).trans
        (mem_filter.mp (mem_filter.mp hj).1).2
    have hSj_pos : 0 < #(S ∩ Vcl j) := by
      exact_mod_cast lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (hVcl_pos j)) hε'0) hSj_lb
    have hadj := (mem_filter.mp hj).2
    exact card_filter_in_lt_of_isDirUniform G hε'0 (hR_pairs j j' hadj).1 (hR_pairs j j' hadj).2
      inter_subset_right hSj_lb hSj_pos (hVcl_pos j')
  let Bad : Finset V := (Vcl j').filter fun v ↦
    (1 / 2 : ℝ) * (#Q_in : ℝ) ≤ (#(Q_in.filter fun j ↦ v ∈ Bad_pair j) : ℝ)
  have hBad_card : (#Bad : ℝ) < 2 * ε' * (#(Vcl j') : ℝ) := by
    have hdouble :
        (#Bad : ℝ) * ((1 / 2 : ℝ) * (#Q_in : ℝ)) < (#Q_in : ℝ) * ((#(Vcl j') : ℝ) * ε') :=
      calc (#Bad : ℝ) * ((1 / 2 : ℝ) * (#Q_in : ℝ))
          = ∑ _v ∈ Bad, ((1 / 2 : ℝ) * (#Q_in : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ Bad, (#(Q_in.filter fun j ↦ v ∈ Bad_pair j) : ℝ) :=
            sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
        _ ≤ ∑ v ∈ Vcl j', (#(Q_in.filter fun j ↦ v ∈ Bad_pair j) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.cast_nonneg _)
        _ = ∑ j ∈ Q_in, (#((Vcl j').filter fun v ↦ v ∈ Bad_pair j) : ℝ) := by
            rw [← Nat.cast_sum]; simp_rw [card_filter]; rw [sum_comm, Nat.cast_sum]
        _ = ∑ j ∈ Q_in, (#(Bad_pair j) : ℝ) := sum_congr rfl fun j _ ↦ by
            rw [filter_mem_eq_inter, inter_eq_right.mpr (filter_subset _ _)]
        _ < ∑ _j ∈ Q_in, ((#(Vcl j') : ℝ) * ε') :=
            sum_lt_sum_of_nonempty (Finset.card_pos.mp hQin_pos) hBad_pair
        _ = (#Q_in : ℝ) * ((#(Vcl j') : ℝ) * ε') := by rw [sum_const, nsmul_eq_mul]
    have hQin_pos_r : (0 : ℝ) < (#Q_in : ℝ) := Nat.cast_pos.mpr hQin_pos
    nlinarith
  refine ⟨Bad, filter_subset _ _, hBad_card, fun v hv ↦ ?_⟩
  rcases mem_sdiff.mp hv with ⟨hvV, hvnBad⟩
  refine mem_filter.mpr ⟨hVcl_sub j' hvV, ?_⟩
  let Good_v : Finset (Fin k) := Q_in.filter fun j ↦ v ∉ Bad_pair j
  have hGood_v_lb : (ν_R / 2) * (k : ℝ) ≤ (#Good_v : ℝ) := by
    have hbad_lt : (#(Q_in.filter fun j ↦ v ∈ Bad_pair j) : ℝ) < (1 / 2 : ℝ) * (#Q_in : ℝ) :=
      by_contra fun hge ↦ hvnBad (mem_filter.mpr ⟨hvV, not_lt.mp hge⟩)
    have hpart := sum_filter_add_sum_filter_not Q_in (fun j ↦ v ∈ Bad_pair j) (fun _ ↦ (1 : ℕ))
    simp only [sum_const, smul_eq_mul, mul_one] at hpart
    have hpart_r : (#(Q_in.filter fun j ↦ v ∈ Bad_pair j) : ℝ) + (#Good_v : ℝ) = (#Q_in : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hdisj :
      (Good_v : Set (Fin k)).PairwiseDisjoint fun j ↦ (S ∩ Vcl j).filter fun u ↦ G.Adj u v :=
    fun j₁ _ j₂ _ hne ↦ (hVcl_disj j₁ j₂ hne).mono
      ((filter_subset _ _).trans inter_subset_right) ((filter_subset _ _).trans inter_subset_right)
  have hsub_S : (Good_v.biUnion fun j ↦ (S ∩ Vcl j).filter fun u ↦ G.Adj u v) ⊆
      S.filter fun u ↦ G.Adj u v := fun u hu ↦ by
    obtain ⟨j, _, huj⟩ := mem_biUnion.mp hu
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp huj).1).1, (mem_filter.mp huj).2⟩
  have hcard_ge : (∑ j ∈ Good_v, (#((S ∩ Vcl j).filter fun u ↦ G.Adj u v) : ℝ)) ≤
      (#(S.filter fun u ↦ G.Adj u v) : ℝ) := by
    rw [← Nat.cast_sum, ← card_biUnion hdisj]; exact Nat.cast_le.mpr (card_le_card hsub_S)
  have hpt_j : ∀ j ∈ Good_v, (d' - ε') * α * (1 - δ_u) * L ≤
      (#((S ∩ Vcl j).filter fun u ↦ G.Adj u v) : ℝ) := fun j hj ↦ by
    rcases mem_filter.mp hj with ⟨hjQin, hvnBp⟩
    have hge1 : (d' - ε') * (#(S ∩ Vcl j) : ℝ) ≤ (#((S ∩ Vcl j).filter fun u ↦ G.Adj u v) : ℝ) :=
      by_contra fun hlt ↦ hvnBp (mem_filter.mpr ⟨hvV, not_le.mp hlt⟩)
    have hge2 := (mul_le_mul_of_nonneg_left (hVcl_lb j) hα0.le).trans
      (mem_filter.mp (mem_filter.mp hjQin).1).2
    have : 0 ≤ d' - ε' := by linarith
    calc (d' - ε') * α * (1 - δ_u) * L = (d' - ε') * (α * ((1 - δ_u) * L)) := by ring
      _ ≤ (d' - ε') * (#(S ∩ Vcl j) : ℝ) := mul_le_mul_of_nonneg_left hge2 this
      _ ≤ _ := hge1
  have hsum_ge : (#Good_v : ℝ) * ((d' - ε') * α * (1 - δ_u) * L) ≤
      ∑ j ∈ Good_v, (#((S ∩ Vcl j).filter fun u ↦ G.Adj u v) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hpt_j
  have hnn : 0 ≤ (d' - ε') * α * (1 - δ_u) * L := by
    have : 0 ≤ d' - ε' := by linarith
    have : 0 ≤ 1 - δ_u := by linarith
    positivity
  have hfinal : ν' * (#W : ℝ) ≤ ((ν_R / 2) * (k : ℝ)) * ((d' - ε') * α * (1 - δ_u) * L) := by
    have hnn' : 0 ≤ (ν_R / 2) * (d' - ε') * α * (1 - δ_u) := by
      have : 0 ≤ d' - ε' := by linarith
      have : 0 ≤ 1 - δ_u := by linarith
      positivity
    calc ν' * (#W : ℝ) ≤ ((ν_R / 2) * (d' - ε') * α * (1 - δ_u) * (1 - δ_cov)) * (#W : ℝ) :=
          mul_le_mul_of_nonneg_right hν'_1 hnW_pos.le
      _ ≤ (ν_R / 2) * (d' - ε') * α * (1 - δ_u) * ((k : ℝ) * L) := by
          rw [mul_assoc _ (1 - δ_cov)]; exact mul_le_mul_of_nonneg_left hkL_lb hnn'
      _ = ((ν_R / 2) * (k : ℝ)) * ((d' - ε') * α * (1 - δ_u) * L) := by ring
  exact hfinal.trans ((mul_le_mul_of_nonneg_right hGood_v_lb hnn).trans (hsum_ge.trans hcard_ge))

private lemma isRobustOutExpander_induce_of_reduced {V : Type*} [DecidableEq V]
    (G : Digraph V) {W : Finset V} {k : ℕ} (hk0 : 0 < k)
    (Vcl : Fin k → Finset V) (R : Digraph (Fin k))
    {ε' d' ν_R τ_R γ_R L δ_u δ_cov δ_miss α ν' τ' : ℝ}
    (hVcl_sub : ∀ j : Fin k, Vcl j ⊆ W)
    (hVcl_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (Vcl j₁) (Vcl j₂))
    (hL_pos : 0 < L)
    (hVcl_size : ∀ j : Fin k, (1 - δ_u) * L ≤ (#(Vcl j) : ℝ) ∧ (#(Vcl j) : ℝ) ≤ (1 + δ_u) * L)
    (hkL_lb : (1 - δ_cov) * (#W : ℝ) ≤ (k : ℝ) * L) (hkL_ub : (k : ℝ) * L ≤ (#W : ℝ))
    (hmiss : (#(W \ univ.biUnion Vcl) : ℝ) ≤ δ_miss * (#W : ℝ))
    (hR_pairs : ∀ j j' : Fin k, R.Adj j j' →
      G.IsDirUniform ε' (Vcl j) (Vcl j') ∧ d' ≤ G.dirPairDensity (Vcl j) (Vcl j'))
    (hR_exp : R.IsRobustOutExpander ν_R τ_R)
    (hR_in : ∀ j' : Fin k, γ_R * (k : ℝ) ≤ (R.inDegree j' : ℝ))
    (hε'0 : 0 < ε') (hνR0 : 0 < ν_R) (hδu0 : 0 ≤ δ_u) (hδu_half : δ_u ≤ 1 / 2)
    (hα0 : 0 < α) (hα_τ : α ≤ τ' / 4) (hδmiss_τ : δ_miss ≤ τ' / 4)
    (hε'_α : ε' ≤ α) (hτR_lb : τ_R ≤ τ' / 3) (hτR_γ : τ_R + ν_R ≤ γ_R) (hd'_ε : ε' ≤ d')
    (hν'_1 : ν' ≤ (ν_R / 2) * (d' - ε') * α * (1 - δ_u) * (1 - δ_cov))
    (hν'_2 : ν' ≤ ν_R * (1 - δ_u) * (1 - δ_cov) - 2 * δ_u - δ_miss - α - 2 * ε')
    (hν'_3 : ν' ≤ τ' - δ_miss - 2 * ε') :
    (G.induce (W : Set V)).IsRobustOutExpander ν' τ' := by
  classical
  rw [isRobustOutExpander_induce_finset_iff]
  intro S hSW hS_low hS_high
  let n_W : ℝ := (#W : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hnW_pos : 0 < n_W := lt_of_lt_of_le (mul_pos hk_pos hL_pos) hkL_ub
  let Q : Finset (Fin k) := univ.filter fun j ↦ α * (#(Vcl j) : ℝ) ≤ (#(S ∩ Vcl j) : ℝ)
  have hS_ub := split_card_S_ub Vcl hVcl_sub hVcl_disj (fun j ↦ (hVcl_size j).2) hmiss hSW hα0
  change (#S : ℝ) ≤ (δ_miss + α) * n_W + (#Q : ℝ) * ((1 + δ_u) * L) at hS_ub
  have hQ_lb : τ_R * (k : ℝ) ≤ (#Q : ℝ) := by
    have h1 : (τ' / 2) * ((k : ℝ) * L) ≤ (#Q : ℝ) * ((1 + δ_u) * L) :=
      (mul_le_mul_of_nonneg_left hkL_ub (by linarith)).trans (by nlinarith)
    have hQL : (τ' / 2) * (k : ℝ) ≤ (#Q : ℝ) * (1 + δ_u) :=
      le_of_mul_le_mul_right (by linarith) hL_pos
    nlinarith
  set T : Finset (Fin k) := R.robustOutNeighborhood ν_R Q
  have hT_case : ((#Q : ℝ) + ν_R * (k : ℝ) ≤ (#T : ℝ)) ∨ T = univ := by
    by_cases hQ_high : (#Q : ℝ) ≤ (1 - τ_R) * (k : ℝ)
    · have hexp := isRobustOutExpander_iff.mp hR_exp Q
        (by simpa using hQ_lb) (by simpa using hQ_high)
      rw [Fintype.card_fin] at hexp; exact Or.inl hexp
    · push Not at hQ_high; rw [sub_mul, one_mul] at hQ_high; right; ext j'
      simp only [mem_univ, iff_true, mem_robustOutNeighborhood_iff, Fintype.card_fin, T]
      have hncQ : (R.inNeighborSet j' ∩ (Q : Set (Fin k))).ncard =
          #(Q.filter fun x ↦ R.Adj x j') := by
        rw [← Set.ncard_coe_finset]; congr 1; ext x; simp [and_comm]
      have hle_sum : R.inDegree j' ≤ #(Q.filter fun x ↦ R.Adj x j') + #(univ \ Q) := by
        rw [R.inDegree_eq_card_filter]
        calc #(univ.filter fun x ↦ R.Adj x j')
            ≤ #(Q.filter (fun x ↦ R.Adj x j') ∪ (univ \ Q)) := card_le_card fun x hx ↦ by
              by_cases hxQ : x ∈ Q
              · exact mem_union_left _ (mem_filter.mpr ⟨hxQ, (mem_filter.mp hx).2⟩)
              · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _, hxQ⟩)
          _ ≤ _ := card_union_le _ _
      have hcomp : (#(univ \ Q) : ℝ) = (k : ℝ) - (#Q : ℝ) := by
        have hs := card_sdiff_add_card_inter (univ : Finset (Fin k)) Q
        rw [univ_inter, card_univ, Fintype.card_fin] at hs
        have hcast : (#(univ \ Q) : ℝ) + (#Q : ℝ) = (k : ℝ) := by exact_mod_cast hs
        linarith
      have hle_r : (R.inDegree j' : ℝ) ≤
          ((R.inNeighborSet j' ∩ (Q : Set (Fin k))).ncard : ℝ) + (#(univ \ Q) : ℝ) := by
        rw [hncQ]; exact_mod_cast hle_sum
      have hk_γ : τ_R * (k : ℝ) + ν_R * (k : ℝ) ≤ γ_R * (k : ℝ) := by
        rw [← add_mul]; exact mul_le_mul_of_nonneg_right hτR_γ hk_pos.le
      linarith [hR_in j', hk_γ]
  set RN : Finset V := W.filter fun v ↦ ν' * n_W ≤ (#(S.filter fun u ↦ G.Adj u v) : ℝ)
  have hGood_in_RN := cluster_good_subset_RN G S hk0 Vcl R hVcl_sub hVcl_disj hL_pos
    (fun j ↦ (hVcl_size j).1) hkL_lb hkL_ub hR_pairs hε'0 hνR0 hδu_half hα0 hε'_α hd'_ε hν'_1
  choose Bad_T hBad_sub hBad_lt hBad_RN using hGood_in_RN
  have hRN_lb_T : ∑ j' ∈ T, (#(Vcl j') : ℝ) - 2 * ε' * n_W ≤ (#RN : ℝ) := by
    let F : Fin k → Finset V := fun j' ↦ if hj' : j' ∈ T then Vcl j' \ Bad_T j' hj' else ∅
    have hsub : T.biUnion F ⊆ RN := fun v hv ↦ by
      obtain ⟨j', hj', hvj'⟩ := mem_biUnion.mp hv
      simp only [F, hj', ↓reduceDIte] at hvj'; exact hBad_RN j' hj' hvj'
    have hdisj : (T : Set (Fin k)).PairwiseDisjoint F := fun a ha b hb hab ↦ by
      change Disjoint (F a) (F b)
      have ha' : a ∈ T := mem_coe.mp ha; have hb' : b ∈ T := mem_coe.mp hb
      simp only [F, ha', hb', ↓reduceDIte]
      exact (hVcl_disj a b hab).mono sdiff_subset sdiff_subset
    have hcard_ge : ∑ j' ∈ T, (#(F j') : ℝ) ≤ (#RN : ℝ) := by
      rw [← Nat.cast_sum, ← card_biUnion hdisj]; exact Nat.cast_le.mpr (card_le_card hsub)
    have hterm_ge : ∀ j' ∈ T, (1 - 2 * ε') * (#(Vcl j') : ℝ) ≤ (#(F j') : ℝ) := fun j' hj' ↦ by
      simp only [F, hj', ↓reduceDIte]
      have hsd := card_sdiff_add_card_inter (Vcl j') (Bad_T j' hj')
      rw [inter_eq_right.mpr (hBad_sub j' hj')] at hsd
      have hcast : (#(Vcl j' \ Bad_T j' hj') : ℝ) + (#(Bad_T j' hj') : ℝ) = (#(Vcl j') : ℝ) := by
        exact_mod_cast hsd
      linarith [hBad_lt j' hj']
    have hVcl_sum_T : ∑ j' ∈ T, (#(Vcl j') : ℝ) ≤ n_W := by
      have h1 : ∑ j' ∈ T, #(Vcl j') ≤ #W :=
        (card_biUnion (fun a _ b _ hab ↦ hVcl_disj a b hab)).symm.trans_le
          (card_le_card (biUnion_subset.mpr fun j _ ↦ hVcl_sub j))
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr h1
    calc ∑ j' ∈ T, (#(Vcl j') : ℝ) - 2 * ε' * n_W
        ≤ ∑ j' ∈ T, (#(Vcl j') : ℝ) - 2 * ε' * ∑ j' ∈ T, (#(Vcl j') : ℝ) := by
          linarith [mul_le_mul_of_nonneg_left hVcl_sum_T (by positivity : 0 ≤ 2 * ε')]
      _ = ∑ j' ∈ T, ((1 - 2 * ε') * (#(Vcl j') : ℝ)) := by rw [← mul_sum]; ring
      _ ≤ ∑ j' ∈ T, (#(F j') : ℝ) := sum_le_sum hterm_ge
      _ ≤ (#RN : ℝ) := hcard_ge
  rcases hT_case with hT_exp | hT_univ
  · have hT_sum_lb : (#T : ℝ) * ((1 - δ_u) * L) ≤ ∑ j' ∈ T, (#(Vcl j') : ℝ) := by
      calc (#T : ℝ) * ((1 - δ_u) * L)
          = ∑ _j' ∈ T, ((1 - δ_u) * L) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ j' ∈ T, (#(Vcl j') : ℝ) := sum_le_sum fun j' _ ↦ (hVcl_size j').1
    have hdiff_L : (#T : ℝ) * ((1 - δ_u) * L) - (#Q : ℝ) * ((1 + δ_u) * L) ≥
        (ν_R * (1 - δ_u) * (1 - δ_cov) - 2 * δ_u) * n_W := by
      have h1 : (#T : ℝ) * ((1 - δ_u) * L) ≥ ((#Q : ℝ) + ν_R * (k : ℝ)) * ((1 - δ_u) * L) :=
        mul_le_mul_of_nonneg_right hT_exp (by positivity [show 0 ≤ 1 - δ_u by linarith])
      have hQk : (#Q : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (card_le_univ Q).trans_eq (Fintype.card_fin k)
      have hQL_ub : (#Q : ℝ) * L ≤ n_W := (mul_le_mul_of_nonneg_right hQk hL_pos.le).trans hkL_ub
      calc (#T : ℝ) * ((1 - δ_u) * L) - (#Q : ℝ) * ((1 + δ_u) * L)
          ≥ ((#Q : ℝ) + ν_R * (k : ℝ)) * ((1 - δ_u) * L) - (#Q : ℝ) * ((1 + δ_u) * L) := by
            linarith
        _ = ν_R * (1 - δ_u) * ((k : ℝ) * L) - 2 * δ_u * ((#Q : ℝ) * L) := by ring
        _ ≥ ν_R * (1 - δ_u) * ((1 - δ_cov) * n_W) - 2 * δ_u * n_W := by
            have : 0 ≤ ν_R * (1 - δ_u) := mul_nonneg hνR0.le (by linarith); nlinarith
        _ = (ν_R * (1 - δ_u) * (1 - δ_cov) - 2 * δ_u) * n_W := by ring
    linarith [mul_le_mul_of_nonneg_right hν'_2 hnW_pos.le]
  · rw [hT_univ] at hRN_lb_T
    have huniv_Vcl : (1 - δ_miss) * n_W ≤ ∑ j' : Fin k, (#(Vcl j') : ℝ) := by
      have hsd := card_sdiff_add_card_inter W (univ.biUnion Vcl)
      have hinter : #(W ∩ univ.biUnion Vcl) = ∑ j' : Fin k, #(Vcl j') := by
        rw [inter_eq_right.mpr (biUnion_subset.mpr fun j _ ↦ hVcl_sub j),
          card_biUnion (fun a _ b _ hab ↦ hVcl_disj a b hab)]
      rw [hinter] at hsd
      have hcast : (#(W \ univ.biUnion Vcl) : ℝ) + (∑ j' : Fin k, (#(Vcl j') : ℝ)) = n_W := by
        dsimp only [n_W]; rw [← Nat.cast_sum]; exact_mod_cast hsd
      linarith
    linarith [mul_le_mul_of_nonneg_right hν'_3 hnW_pos.le]

private lemma rpow_le_rpow_sixth {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {p : ℝ}
    (hp : 1 / 6 ≤ p) : ε ^ p ≤ ε ^ ((1 : ℝ) / 6) :=
  Real.rpow_le_rpow_of_exponent_ge hε0 hε1 hp

private lemma split_induce_step {V : Type*} [DecidableEq V] (G : Digraph V)
    {ν' ε d c_eps ν τ τ' η : ℝ} {n k m_cl m_i : ℕ}
    {A₀ W_i : Finset V} {U : Fin k → Finset V} {R : Digraph (Fin k)}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hν0 : 0 < ν) (hτ'0 : 0 < τ')
    (hτ'_ub : τ' ≤ 1 / 2) (hν_ub : ν ≤ τ)
    (hc_half : c_eps ≤ 1 / 2) (hc_τ' : c_eps ≤ τ' / 16) (hc_ν : c_eps ≤ ν / 256)
    (hc_d : c_eps ≤ d / 4) (hε16 : ε ^ ((1 : ℝ) / 6) ≤ c_eps)
    (hε_le_16 : ε ≤ ε ^ ((1 : ℝ) / 6)) (hsq_le_16 : Real.sqrt ε ≤ ε ^ ((1 : ℝ) / 6))
    (hτ_ub1 : τ ≤ τ' / 12) (hτ_ub2 : τ ≤ η / 32)
    (hν'_ub2 : ν' ≤ ν / 8)
    (hν'_ub3 : ν' ≤ (3 / 64) * ν * d * min (τ' / 4) (ν / 32))
    (hn_pos_r : (0 : ℝ) < (n : ℝ)) (hn'_pos : 0 < #A₀) (hn'_le_n : (#A₀ : ℝ) ≤ (n : ℝ))
    (hk0 : 0 < k) (hm_cl4 : 4 ≤ m_cl)
    (hm_ge : ε ^ ((1 : ℝ) / 3) * (n : ℝ) ≤ (m_i : ℝ)) (hW_card : #W_i = m_i)
    (hW_sub : W_i ⊆ A₀) (hU_sub : ∀ j : Fin k, U j ⊆ A₀)
    (hU_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (U j₁) (U j₂))
    (hU_card : ∀ j : Fin k, #(U j) = m_cl)
    (hA₀_miss : (#(A₀ \ univ.biUnion U) : ℝ) ≤ 4 * Real.sqrt ε * (#A₀ : ℝ))
    (hU_miss_r : (#A₀ : ℝ) - (k : ℝ) * (m_cl : ℝ) ≤ 4 * Real.sqrt ε * (#A₀ : ℝ))
    (hR_pairs : ∀ j j' : Fin k, R.Adj j j' →
      G.IsDirUniform ε (U j) (U j') ∧ d ≤ G.dirPairDensity (U j) (U j'))
    (hR_exp4 : R.IsRobustOutExpander (ν / 4) (4 * τ))
    (hνR_in : ∀ j' : Fin k, (η / 4) * (k : ℝ) ≤ (R.inDegree j' : ℝ))
    (hclose : ∀ j : Fin k,
      |(#(W_i ∩ U j) : ℝ) / (m_i : ℝ) - (m_cl : ℝ) / (#A₀ : ℝ)| <
        ε * ((m_cl : ℝ) / (#A₀ : ℝ))) :
    (G.induce (W_i : Set V)).IsRobustOutExpander ν' τ' := by
  let ρ : ℝ := ε ^ ((1 : ℝ) / 3)
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε0 _
  have hε_lt_half : ε ≤ 1 / 2 := hε_le_16.trans (hε16.trans hc_half)
  let δ_s : ℝ := (1 - ε) * ρ
  have hδs_pos : 0 < δ_s := mul_pos (by linarith) hρ0
  have hδs_half : δ_s ≤ 1 / 2 := by
    have hρ_half : ρ ≤ 1 / 2 :=
      (rpow_le_rpow_sixth hε0 hε1 (by norm_num)).trans (hε16.trans hc_half)
    have h1 : (1 - ε) * ρ ≤ 1 * (1 / 2) := mul_le_mul (by linarith) hρ_half hρ0.le zero_le_one
    linarith
  have hε_le_δs : ε ≤ δ_s := by
    have h1 : ε = ε ^ ((2 : ℝ) / 3) * ρ := by dsimp [ρ]; rw [← Real.rpow_add hε0]; norm_num
    have h2 : ε ^ ((2 : ℝ) / 3) ≤ 1 - ε := by
      have := rpow_le_rpow_sixth hε0 hε1 (by norm_num : (1 : ℝ) / 6 ≤ 2 / 3); linarith
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hρ0.le
  let ε' : ℝ := ε / δ_s
  have hε'_le_16 : ε' ≤ ε ^ ((1 : ℝ) / 6) := by
    have hprod : ε = ε ^ ((1 : ℝ) / 6) * (Real.sqrt ε * ρ) := by
      dsimp [ρ]; rw [Real.sqrt_eq_rpow, ← mul_assoc, ← Real.rpow_add hε0, ← Real.rpow_add hε0]
      norm_num
    have hsq_half : Real.sqrt ε ≤ 1 - ε := by linarith
    rw [show ε' = ε / δ_s from rfl, div_le_iff₀ hδs_pos]
    calc ε = ε ^ ((1 : ℝ) / 6) * (Real.sqrt ε * ρ) := hprod
      _ ≤ ε ^ ((1 : ℝ) / 6) * ((1 - ε) * ρ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_half hρ0.le)
            (Real.rpow_nonneg hε0.le _)
      _ = ε ^ ((1 : ℝ) / 6) * δ_s := rfl
  let L : ℝ := (m_i : ℝ) * (m_cl : ℝ) / (#A₀ : ℝ)
  let α : ℝ := min (τ' / 4) (ν / 32)
  have hm_i_pos : (0 : ℝ) < (m_i : ℝ) := lt_of_lt_of_le (mul_pos hρ0 hn_pos_r) hm_ge
  have hA₀_pos_r : (0 : ℝ) < (#A₀ : ℝ) := Nat.cast_pos.mpr hn'_pos
  have hVcl_size : ∀ j : Fin k,
      (1 - ε) * L ≤ (#(W_i ∩ U j) : ℝ) ∧ (#(W_i ∩ U j) : ℝ) ≤ (1 + ε) * L := fun j ↦ by
    rcases abs_lt.mp (hclose j) with ⟨hcl_l, hcl_r⟩
    have hmul_l := mul_lt_mul_of_pos_right hcl_l hm_i_pos
    have hmul_r := mul_lt_mul_of_pos_right hcl_r hm_i_pos
    rw [sub_mul, div_mul_cancel₀ _ hm_i_pos.ne'] at hmul_l hmul_r
    have hL_eq : (m_cl : ℝ) / (#A₀ : ℝ) * (m_i : ℝ) = L := by dsimp [L]; ring
    have hεL_eq : ε * ((m_cl : ℝ) / (#A₀ : ℝ)) * (m_i : ℝ) = ε * L := by dsimp [L]; ring
    exact ⟨by linarith, by linarith⟩
  have hVcl_slice : ∀ j j' : Fin k, R.Adj j j' →
      G.IsDirUniform ε' (W_i ∩ U j) (W_i ∩ U j') ∧
        d - ε ≤ G.dirPairDensity (W_i ∩ U j) (W_i ∩ U j') := fun j j' hadj ↦ by
    have hcl : ∀ a : Fin k, δ_s * (#(U a) : ℝ) ≤ (#(W_i ∩ U a) : ℝ) := fun a ↦ by
      have h2 : ρ * (#A₀ : ℝ) ≤ (m_i : ℝ) :=
        (mul_le_mul_of_nonneg_left hn'_le_n hρ0.le).trans hm_ge
      have hmA : ρ ≤ (m_i : ℝ) / (#A₀ : ℝ) := (le_div_iff₀ hA₀_pos_r).mpr h2
      rw [hU_card a]
      calc δ_s * (m_cl : ℝ) = ((1 - ε) * ρ) * (m_cl : ℝ) := rfl
        _ ≤ ((1 - ε) * ((m_i : ℝ) / (#A₀ : ℝ))) * (m_cl : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmA (by linarith)) (Nat.cast_nonneg _)
        _ = (1 - ε) * L := by dsimp [L]; ring
        _ ≤ (#(W_i ∩ U a) : ℝ) := (hVcl_size a).1
    exact (hR_pairs j j' hadj).1.slice_of_le_half (hR_pairs j j' hadj).2 hε0 hε_le_δs hδs_half
      inter_subset_right inter_subset_right (hcl j) (hcl j')
  have hW_miss : (#(W_i \ univ.biUnion fun j ↦ W_i ∩ U j) : ℝ) ≤
      (4 * ε ^ ((1 : ℝ) / 6)) * (#W_i : ℝ) := by
    have hsub : (W_i \ univ.biUnion fun j ↦ W_i ∩ U j) ⊆ A₀ \ univ.biUnion U := fun v hv ↦ by
      rcases mem_sdiff.mp hv with ⟨hvW, hvN⟩
      refine mem_sdiff.mpr ⟨hW_sub hvW, fun hvU ↦ ?_⟩
      obtain ⟨j, _, hvUj⟩ := mem_biUnion.mp hvU
      exact hvN (mem_biUnion.mpr ⟨j, mem_univ _, mem_inter.mpr ⟨hvW, hvUj⟩⟩)
    have h1 : (#(W_i \ univ.biUnion fun j ↦ W_i ∩ U j) : ℝ) ≤ 4 * Real.sqrt ε * (n : ℝ) :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans
        (hA₀_miss.trans (mul_le_mul_of_nonneg_left hn'_le_n (by positivity)))
    have hsq_eq : Real.sqrt ε = ε ^ ((1 : ℝ) / 6) * ρ := by
      dsimp [ρ]; rw [Real.sqrt_eq_rpow, ← Real.rpow_add hε0]; norm_num
    have h2 : 4 * Real.sqrt ε * (n : ℝ) ≤ (4 * ε ^ ((1 : ℝ) / 6)) * (m_i : ℝ) :=
      calc 4 * Real.sqrt ε * (n : ℝ)
          = (4 * ε ^ ((1 : ℝ) / 6)) * (ρ * (n : ℝ)) := by rw [hsq_eq]; ring
        _ ≤ (4 * ε ^ ((1 : ℝ) / 6)) * (m_i : ℝ) :=
            mul_le_mul_of_nonneg_left hm_ge (by positivity)
    rw [hW_card]; exact h1.trans h2
  have hL_pos : 0 < L :=
    div_pos (mul_pos hm_i_pos (by exact_mod_cast (by omega : 0 < m_cl))) hA₀_pos_r
  have hkL_lb : (1 - 4 * Real.sqrt ε) * (#W_i : ℝ) ≤ (k : ℝ) * L := by
    rw [hW_card]
    have h1 : (1 - 4 * Real.sqrt ε) * (#A₀ : ℝ) ≤ (k : ℝ) * (m_cl : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1
      (div_nonneg (Nat.cast_nonneg m_i) (Nat.cast_nonneg #A₀))
    calc (1 - 4 * Real.sqrt ε) * (m_i : ℝ)
        = (1 - 4 * Real.sqrt ε) * (#A₀ : ℝ) * ((m_i : ℝ) / (#A₀ : ℝ)) := by
          rw [mul_assoc, mul_div_cancel₀ _ hA₀_pos_r.ne']
      _ ≤ (k : ℝ) * (m_cl : ℝ) * ((m_i : ℝ) / (#A₀ : ℝ)) := h2
      _ = (k : ℝ) * L := by dsimp [L]; ring
  have hkL_ub : (k : ℝ) * L ≤ (#W_i : ℝ) := by
    rw [hW_card]
    have hkm_le : (k : ℝ) * (m_cl : ℝ) ≤ (#A₀ : ℝ) := by
      have hbi : #(univ.biUnion U : Finset V) = k * m_cl := by
        rw [card_biUnion fun a _ b _ hab ↦ hU_disj a b hab]
        simp_rw [hU_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      exact_mod_cast (hbi ▸ card_le_card (biUnion_subset.mpr fun j _ ↦ hU_sub j))
    calc (k : ℝ) * L = ((k : ℝ) * (m_cl : ℝ)) * ((m_i : ℝ) / (#A₀ : ℝ)) := by dsimp [L]; ring
      _ ≤ (#A₀ : ℝ) * ((m_i : ℝ) / (#A₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hkm_le (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (m_i : ℝ) := mul_div_cancel₀ _ hA₀_pos_r.ne'
  have hα0 : 0 < α := lt_min (by positivity) (by positivity)
  have hd_pos : 0 ≤ d := by linarith [hε0, hε_le_16, hε16, hc_d]
  have h1ε : 7 / 8 ≤ 1 - ε := by linarith
  have h1sq : 7 / 8 ≤ 1 - 4 * Real.sqrt ε := by linarith
  have hν'_1_ok : ν' ≤ ((ν / 4) / 2) * ((d - ε) - ε') * α * (1 - ε) * (1 - 4 * Real.sqrt ε) := by
    have hd_lb : d / 2 ≤ (d - ε) - ε' := by linarith
    have hν8_nn : 0 ≤ ν / 8 := by positivity
    have hνd_le : (ν / 8) * (d / 2) ≤ ((ν / 4) / 2) * ((d - ε) - ε') := by
      rw [show (ν / 4) / 2 = ν / 8 by ring]
      exact mul_le_mul_of_nonneg_left hd_lb hν8_nn
    have h12 : (ν / 8) * (d / 2) * α * (7 / 8) ≤ ((ν / 4) / 2) * ((d - ε) - ε') * α * (1 - ε) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hνd_le hα0.le) h1ε (by norm_num)
        (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hα0.le)
    have h1 := mul_le_mul h12 h1sq (by norm_num)
      (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith)) hα0.le) (by linarith))
    have ha : (ν / 8) * (d / 2) * α * (7 / 8) * (7 / 8) = (49 / 1024 : ℝ) * (ν * d * α) := by ring
    have hνdα : 0 ≤ ν * d * α := mul_nonneg (mul_nonneg hν0.le hd_pos) hα0.le
    linarith
  have hν'_2_ok : ν' ≤ (ν / 4) * (1 - ε) * (1 - 4 * Real.sqrt ε) - 2 * ε -
      4 * ε ^ ((1 : ℝ) / 6) - α - 2 * ε' := by
    have h1 : (49 / 256 : ℝ) * ν ≤ (ν / 4) * (1 - ε) * (1 - 4 * Real.sqrt ε) := by
      have hprod : (7 / 8 : ℝ) * (7 / 8) ≤ (1 - ε) * (1 - 4 * Real.sqrt ε) :=
        mul_le_mul h1ε h1sq (by norm_num) (by linarith)
      calc (49 / 256 : ℝ) * ν = (ν / 4) * ((7 / 8) * (7 / 8)) := by ring
        _ ≤ (ν / 4) * ((1 - ε) * (1 - 4 * Real.sqrt ε)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (ν / 4) * (1 - ε) * (1 - 4 * Real.sqrt ε) := by ring
    have hα_ν : α ≤ ν / 32 := min_le_right _ _
    linarith
  have hε'_α : ε' ≤ α :=
    hε'_le_16.trans (hε16.trans (le_min (hc_τ'.trans (by linarith)) (hc_ν.trans (by linarith))))
  exact isRobustOutExpander_induce_of_reduced G hk0 (fun j ↦ W_i ∩ U j) R
    (fun _ ↦ inter_subset_left)
    (fun j₁ j₂ hj ↦ (hU_disj j₁ j₂ hj).mono inter_subset_right inter_subset_right)
    hL_pos hVcl_size hkL_lb hkL_ub hW_miss hVcl_slice hR_exp4 hνR_in
    (div_pos hε0 hδs_pos) (by positivity) hε0.le hε_lt_half
    hα0 (min_le_left _ _) (by linarith)
    hε'_α (by linarith) (by linarith) (by linarith) hν'_1_ok hν'_2_ok (by linarith)

private lemma split_deg_step {V : Type*} [Fintype V] [DecidableEq V]
    {W₀ W_i S_nb : Finset V} {m_i : ℕ} {η δ : ℝ} (hη0 : 0 < η)
    (hm_i_pos : (0 : ℝ) < (m_i : ℝ)) (hA₀_pos : 0 < #(univ \ W₀))
    (hδ_η : δ ≤ η / 96) (hW₀ : (#W₀ : ℝ) ≤ δ * (Fintype.card V : ℝ))
    (hSdeg : η * (Fintype.card V : ℝ) ≤ (#S_nb : ℝ))
    (hclose : |(#(W_i ∩ S_nb) : ℝ) / (m_i : ℝ) -
      (#(S_nb ∩ (univ \ W₀)) : ℝ) / (#(univ \ W₀) : ℝ)| < η / 4) :
    (η / 4) * (m_i : ℝ) ≤ (#(W_i ∩ S_nb) : ℝ) := by
  have hn'_le_n : (#(univ \ W₀) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (card_le_univ (univ \ W₀)).trans_eq card_univ
  have hSA : (η - δ) * (Fintype.card V : ℝ) ≤ (#(S_nb ∩ (univ \ W₀)) : ℝ) := by
    have hsd := card_sdiff_add_card_inter S_nb W₀
    have hdis : S_nb \ W₀ = S_nb ∩ (univ \ W₀) := by
      ext u; simp only [mem_sdiff, mem_inter, mem_univ, true_and]
    rw [hdis] at hsd
    have hle : (#(S_nb ∩ W₀) : ℝ) ≤ (#W₀ : ℝ) :=
      Nat.cast_le.mpr (card_le_card inter_subset_right)
    have hcast : (#(S_nb ∩ (univ \ W₀)) : ℝ) + (#(S_nb ∩ W₀) : ℝ) = (#S_nb : ℝ) := by
      exact_mod_cast hsd
    linarith
  have hrat : η - δ ≤ (#(S_nb ∩ (univ \ W₀)) : ℝ) / (#(univ \ W₀) : ℝ) := by
    rw [le_div_iff₀ (by exact_mod_cast hA₀_pos)]
    exact (mul_le_mul_of_nonneg_left hn'_le_n (by linarith)).trans hSA
  have hlow : η / 4 < (#(W_i ∩ S_nb) : ℝ) / (m_i : ℝ) := by linarith [(abs_lt.mp hclose).1]
  exact ((lt_div_iff₀ hm_i_pos).mp hlow).le

/-- **Splitting robust out-expanders** (explicit-bounds form): under explicit smallness bounds
matching `0 < 1/n₀ ≪ ν' ≪ ε ≪ ν ≪ τ ≪ τ' ≪ η`, any sufficiently large `n`-vertex robust
`(ν, τ)`-out-expander `G` with `δ^0(G) ≥ η * n` admits a partition `{W₀, W₁, ..., W_t}` of `V(G)`
for any prescribed `W₀` of size at most `ε^(1/4) * n` and sizes `m_i ≥ ε^(1/3) * n` such that each
`G[W_i]` is a robust `(ν', τ')`-out-expander and every vertex of `G` has outdegree and indegree at
least `η * m_i / 4` into each `W_i`. -/
theorem exists_split_robustOutExpander_of_bounds.{u}
    {ν' ε ν τ τ' η : ℝ}
    (hε0 : 0 < ε) (hν0 : 0 < ν) (hτ0 : 0 < τ) (hτ'0 : 0 < τ') (hη0 : 0 < η)
    (hτ'_ub : τ' ≤ 1 / 2)
    (hτ_ub : τ ≤ min (τ' / 12) ((min η 1) / 32))
    (hν_ub : ν ≤ τ)
    (hε_ub : ε ≤ (min (1 / 2) (min (τ' / 16) (min ((min η 1) / 96)
      (min (ν / 256) (min (ν ^ 2 / 192) ((min ((min η 1) / 32) (ν ^ 2 / 64)) / 4)))))) ^ 6)
    (hν'_ub : ν' ≤ min (τ' / 2) (min (ν / 8)
      ((3 / 64) * ν * (min ((min η 1) / 32) (ν ^ 2 / 64)) * (min (τ' / 4) (ν / 32))))) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧
      ∀ {V : Type u} [Fintype V] (G : Digraph V),
        n₀ ≤ Fintype.card V →
        G.IsRobustOutExpander ν τ →
        η * (Fintype.card V : ℝ) ≤ (G.minSemidegree : ℝ) →
        ∀ {t : ℕ} (m : Fin t → ℕ) (W₀ : Finset V),
          (∀ i : Fin t, ε ^ ((1 : ℝ) / 3) * (Fintype.card V : ℝ) ≤ (m i : ℝ)) →
          (#W₀ : ℝ) ≤ ε ^ ((1 : ℝ) / 4) * (Fintype.card V : ℝ) →
          #W₀ + ∑ i : Fin t, m i = Fintype.card V →
          ∃ W : Fin t → Finset V,
            (∀ i : Fin t, Disjoint W₀ (W i)) ∧
            (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧
            (∀ v : V, v ∈ W₀ ∨ ∃ i : Fin t, v ∈ W i) ∧
            (∀ i : Fin t, #(W i) = m i) ∧
            (∀ i : Fin t, (G.induce (W i : Set V)).IsRobustOutExpander ν' τ') ∧
            (∀ i : Fin t, ∀ x : V,
              (η / 4) * (m i : ℝ) ≤ ((G.outNeighborSet x ∩ (W i : Set V)).ncard : ℝ) ∧
              (η / 4) * (m i : ℝ) ≤ ((G.inNeighborSet x ∩ (W i : Set V)).ncard : ℝ)) := by
  set η₁ : ℝ := min η 1 with hη₁_def
  set d : ℝ := min (η₁ / 32) (ν ^ 2 / 64) with hd_def
  set c_eps : ℝ := min (1 / 2) (min (τ' / 16) (min (η₁ / 96)
    (min (ν / 256) (min (ν ^ 2 / 192) (d / 4))))) with hc_eps_def
  have hη₁0 : 0 < η₁ := lt_min hη0 zero_lt_one
  have hd0 : 0 < d := lt_min (by positivity) (by positivity)
  have hc0 : 0 < c_eps := lt_min (by norm_num) (lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))))
  have hc_half : c_eps ≤ 1 / 2 := min_le_left _ _
  have hε1 : ε ≤ 1 := hε_ub.trans (pow_le_one₀ hc0.le (hc_half.trans (by norm_num)))
  have hε16 : ε ^ ((1 : ℝ) / 6) ≤ c_eps := by
    have hpow : ε ≤ c_eps ^ (6 : ℝ) := (Real.rpow_natCast c_eps 6).symm ▸ hε_ub
    calc ε ^ ((1 : ℝ) / 6) ≤ (c_eps ^ (6 : ℝ)) ^ ((1 : ℝ) / 6) :=
          Real.rpow_le_rpow hε0.le hpow (by norm_num)
      _ = c_eps := by rw [← Real.rpow_mul hc0.le]; norm_num
  have hε_le_16 : ε ≤ ε ^ ((1 : ℝ) / 6) :=
    (Real.rpow_one ε).symm.trans_le (rpow_le_rpow_sixth hε0 hε1 (by norm_num : (1 : ℝ) / 6 ≤ 1))
  have hsq_le_16 : Real.sqrt ε ≤ ε ^ ((1 : ℝ) / 6) :=
    (Real.sqrt_eq_rpow ε).trans_le (rpow_le_rpow_sixth hε0 hε1 (by norm_num : (1 : ℝ) / 6 ≤ 1 / 2))
  have hε14_le_16 : ε ^ ((1 : ℝ) / 4) ≤ ε ^ ((1 : ℝ) / 6) :=
    rpow_le_rpow_sixth hε0 hε1 (by norm_num)
  have hc_τ' : c_eps ≤ τ' / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_η : c_eps ≤ η₁ / 96 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc_ν : c_eps ≤ ν / 256 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hc_ν2 : c_eps ≤ ν ^ 2 / 192 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hc_d : c_eps ≤ d / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hsqrt_red : Real.sqrt ε ≤ min ((ν / 2) / 16) ((η₁ / 2) / 48) :=
    le_min (by linarith) (by linarith)
  have hd_ub_red : d + ε + 2 * Real.sqrt ε ≤ min ((η₁ / 2) / 8) ((ν / 2) ^ 2 / 8) :=
    le_min (by linarith [min_le_left (η₁ / 32) (ν ^ 2 / 64)])
      (by linarith [min_le_right (η₁ / 32) (ν ^ 2 / 64)])
  obtain ⟨N₁, T_max, hT_pos, hred⟩ :=
    exists_regular_reduced_robustOutExpander.{u} (τ := 2 * τ) 1
      hε0 hd0 (by positivity) (by linarith) (by positivity) (by linarith [min_le_right η 1])
      hsqrt_red hd_ub_red
  set ρ : ℝ := ε ^ ((1 : ℝ) / 3) with hρ_def
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hε0 _
  set tol_min : ℝ := min (η₁ / 4) (ε / (2 * (T_max : ℝ))) with htol_min_def
  have hT_pos_r : (0 : ℝ) < (T_max : ℝ) := Nat.cast_pos.mpr hT_pos
  have htol_pos : 0 < tol_min := lt_min (by positivity) (by positivity)
  set c_exp : ℝ := (tol_min * ρ ^ 2 / 2) ^ 2 * ρ with hc_exp_def
  have hc_exp : 0 < c_exp := by positivity
  let n₀ : ℕ := max 1 (max (2 * N₁) (Nat.ceil (24 / c_exp ^ 2) + 1))
  refine ⟨n₀, le_max_left _ _, fun {V} _ G hn₀ hGexp hGdeg {t} m W₀ hm_ge hW₀ hm_sum ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := by omega
  have hneV : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hη1 : η ≤ 1 := by
    let v₀ : V := hneV.some
    have h1 := hGdeg.trans (Nat.cast_le.mpr (G.minSemidegree_le_outDegree v₀))
    have h2 : (G.outDegree v₀ : ℝ) ≤ (n : ℝ) := by
      rw [outDegree_eq_card_filter]; exact_mod_cast (card_filter_le _ _).trans_eq card_univ
    nlinarith
  have hη_eq : η₁ = η := min_eq_left hη1
  set A₀ : Finset V := univ \ W₀ with hA₀_def
  have hA₀_card : #A₀ = n - #W₀ := by rw [hA₀_def, card_sdiff_of_subset (subset_univ _), card_univ]
  have hn'_sum : ∑ i : Fin t, m i = #A₀ := by omega
  have hW₀_half : (#W₀ : ℝ) ≤ (n : ℝ) / 2 := by
    have h14 : ε ^ ((1 : ℝ) / 4) ≤ 1 / 2 := hε14_le_16.trans (hε16.trans hc_half)
    exact hW₀.trans ((mul_le_mul_of_nonneg_right h14 hn_pos_r.le).trans_eq (by ring))
  have hn'_ge_half : (n : ℝ) / 2 ≤ (#A₀ : ℝ) := by
    have hW₀_le : #W₀ ≤ n := (card_le_univ W₀).trans_eq card_univ
    have hcast : (#A₀ : ℝ) = (n : ℝ) - (#W₀ : ℝ) := by
      rw [hA₀_card, Nat.cast_sub hW₀_le]
    linarith
  have hn'_pos : 0 < #A₀ := by exact_mod_cast (by linarith : (0 : ℝ) < (#A₀ : ℝ))
  have hn'_le_n : (#A₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (card_le_univ A₀).trans_eq card_univ
  have ht_pos : 0 < t := by
    by_contra ht0; have : t = 0 := by omega
    subst this; simp at hn'_sum; omega
  have hcard_compl : Fintype.card ↑((W₀ : Set V)ᶜ) = #A₀ := by
    rw [← card_univ, hA₀_def]
    exact card_bij (fun x _ ↦ x.val) (fun x _ ↦ mem_sdiff.mpr ⟨mem_univ x.val, x.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (mem_sdiff.mp hv).2⟩, mem_univ _, rfl⟩)
  set G' : Digraph ↑((W₀ : Set V)ᶜ) := G.induce (W₀ : Set V)ᶜ with hG'_def
  have hW₀_ne : ((W₀ : Set V)ᶜ).Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hn'_pos; rw [hA₀_def] at hv
    exact ⟨v, (mem_sdiff.mp hv).2⟩
  have hG'_exp : G'.IsRobustOutExpander (ν / 2) (2 * τ) := by
    have hε14_nn : 0 ≤ ε ^ ((1 : ℝ) / 4) := Real.rpow_nonneg hε0.le _
    have hε14_half : ε ^ ((1 : ℝ) / 4) ≤ 1 / 2 := hε14_le_16.trans (hε16.trans hc_half)
    have hε14_ν : ε ^ ((1 : ℝ) / 4) ≤ ν / 2 := hε14_le_16.trans (hε16.trans (by linarith))
    have hparam := (isRobustOutExpander_iff_isRobustParamOutExpander.mp hGexp).induce_compl
      hW₀ hε14_nn (by linarith) (by linarith) hν0.le hτ0.le
    have h1sub : 1 / 2 ≤ 1 - ε ^ ((1 : ℝ) / 4) := by linarith
    have hτ_div : τ / (1 - ε ^ ((1 : ℝ) / 4)) ≤ 2 * τ :=
      (div_le_iff₀ (by linarith)).mpr
        ((by ring : τ = (2 * τ) * (1 / 2)).le.trans
          (mul_le_mul_of_nonneg_left h1sub (by positivity)))
    exact isRobustOutExpander_iff_isRobustParamOutExpander.mpr
      (hparam.mono le_rfl (by linarith) (by linarith) hτ_div)
  have hG'_deg : (η₁ / 2) * (Fintype.card ↑((W₀ : Set V)ᶜ) : ℝ) ≤ (G'.minSemidegree : ℝ) := by
    have hε14_η : ε ^ ((1 : ℝ) / 4) ≤ η / 2 := by
      rw [← hη_eq]; exact hε14_le_16.trans (hε16.trans (by linarith))
    have h1 := sub_mul_card_compl_le_minSemidegree_induce_compl hW₀_ne hGdeg hW₀ (by linarith)
    have h2 : η₁ / 2 ≤ η - ε ^ ((1 : ℝ) / 4) := by rw [hη_eq]; linarith
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have hN₁_le : N₁ ≤ Fintype.card ↑((W₀ : Set V)ᶜ) := by
    rw [hcard_compl]
    have h1 : (2 * N₁ : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hn₀)
    exact_mod_cast (by linarith : (N₁ : ℝ) ≤ (#A₀ : ℝ))
  obtain ⟨k, m_cl, U', R, _, hk0, hkT, hm_cl4, hU'disj, hU'card, hU'miss, _, hR'pairs, hR_exp,
      hR_deg⟩ :=
    hred G' hN₁_le hG'_exp hG'_deg
  let emb : ↑((W₀ : Set V)ᶜ) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  set U : Fin k → Finset V := fun j ↦ (U' j).map emb with hU_def
  have hU_sub : ∀ j : Fin k, U j ⊆ A₀ := fun j v hv ↦ by
    rw [hU_def] at hv; rcases mem_map.mp hv with ⟨x, _, rfl⟩
    rw [hA₀_def]; exact mem_sdiff.mpr ⟨mem_univ _, x.property⟩
  have hU_disj : ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → Disjoint (U j₁) (U j₂) := fun j₁ j₂ hj ↦
    Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
      rw [hU_def] at hv₁ hv₂
      rcases mem_map.mp hv₁ with ⟨x₁, hx₁, rfl⟩; rcases mem_map.mp hv₂ with ⟨x₂, hx₂, hx⟩
      exact Finset.disjoint_left.mp (hU'disj j₁ j₂ hj) hx₁ (emb.injective hx ▸ hx₂)
  have hU_card : ∀ j : Fin k, #(U j) = m_cl := fun j ↦ by
    rw [hU_def]; exact (card_map emb).trans (hU'card j)
  have hA₀_miss : (#(A₀ \ univ.biUnion U) : ℝ) ≤ 4 * Real.sqrt ε * (#A₀ : ℝ) := by
    have hbi : #(univ.biUnion U : Finset V) = k * m_cl := by
      rw [card_biUnion fun a _ b _ hab ↦ hU_disj a b hab]
      simp_rw [hU_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have hsub : univ.biUnion U ⊆ A₀ := biUnion_subset.mpr fun j _ ↦ hU_sub j
    have hs : (#(A₀ \ univ.biUnion U) : ℝ) = (#A₀ : ℝ) - (k : ℝ) * (m_cl : ℝ) := by
      rw [card_sdiff_of_subset hsub, hbi]; exact_mod_cast Nat.cast_sub (hbi ▸ card_le_card hsub)
    rw [hcard_compl] at hU'miss; linarith
  have hR_pairs : ∀ j j' : Fin k, R.Adj j j' →
      G.IsDirUniform ε (U j) (U j') ∧ d ≤ G.dirPairDensity (U j) (U j') := fun j j' hadj ↦ by
    rw [hU_def]
    exact ⟨(isDirUniform_induce_map_iff G W₀ (U' j) (U' j')).mp (hR'pairs j j' hadj).1,
      (dirPairDensity_induce_map G W₀ (U' j) (U' j')) ▸ (hR'pairs j j' hadj).2⟩
  set B : (Bool × V) ⊕ Fin k → Finset V := Sum.elim (fun bx ↦
    if bx.1 then univ.filter (fun u ↦ G.Adj u bx.2) else univ.filter (fun v ↦ G.Adj bx.2 v)) U
    with hB_def
  set tol : (Bool × V) ⊕ Fin k → ℝ :=
    Sum.elim (fun _ ↦ η₁ / 4) (fun _ ↦ ε * ((m_cl : ℝ) / (#A₀ : ℝ))) with htol_def
  have h4sq : 4 * Real.sqrt ε ≤ 1 / 2 := by linarith
  have hkm_A₀ : (#A₀ : ℝ) / 2 ≤ (k : ℝ) * (m_cl : ℝ) := by
    rw [hcard_compl] at hU'miss
    have h1 := mul_le_mul_of_nonneg_right h4sq (Nat.cast_nonneg #A₀)
    linarith
  have htol_le : ∀ b : (Bool × V) ⊕ Fin k, tol_min ≤ tol b := by
    rintro (bx | j)
    · rw [htol_min_def, htol_def]; exact min_le_left _ _
    · rw [htol_min_def, htol_def, Sum.elim_inr]
      refine (min_le_right _ _).trans ?_
      have hm_cl_lb : (#A₀ : ℝ) / (2 * (T_max : ℝ)) ≤ (m_cl : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hkT_r : (k : ℝ) * (m_cl : ℝ) ≤ (T_max : ℝ) * (m_cl : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkT) (Nat.cast_nonneg _)
        linarith [hkm_A₀]
      have h1 : 1 / (2 * (T_max : ℝ)) ≤ (m_cl : ℝ) / (#A₀ : ℝ) :=
        (div_le_div_iff₀ (by positivity) (by exact_mod_cast hn'_pos)).mpr
          ((one_mul (#A₀ : ℝ)).trans_le ((div_le_iff₀ (by positivity)).mp hm_cl_lb))
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h1 hε0.le
  have hub : (Fintype.card ((Bool × V) ⊕ Fin k) : ℝ) * 2 *
      Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A₀ : ℝ))) < 1 := by
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m_cl : ℝ) := by exact_mod_cast (by omega : 1 ≤ m_cl)
      have hkm_le : (k : ℝ) * (m_cl : ℝ) ≤ (#A₀ : ℝ) := by
        have hbi : #(univ.biUnion U : Finset V) = k * m_cl := by
          rw [card_biUnion fun a _ b _ hab ↦ hU_disj a b hab]
          simp_rw [hU_card, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
        exact_mod_cast (hbi ▸ card_le_card (biUnion_subset.mpr fun j _ ↦ hU_sub j))
      exact ((mul_one (k : ℝ)).symm.trans_le
        (mul_le_mul_of_nonneg_left hm1 (Nat.cast_nonneg _))).trans (hkm_le.trans hn'_le_n)
    have hcard_le : (Fintype.card ((Bool × V) ⊕ Fin k) : ℝ) ≤ 3 * (n : ℝ) := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast; linarith
    have hexp_le : Real.exp (-2 * (tol_min * ρ ^ 2 / 2) ^ 2 * (ρ * (#A₀ : ℝ))) ≤
        Real.exp (-(c_exp * (n : ℝ))) := Real.exp_le_exp.mpr (by
      have heq : c_exp * (n : ℝ) = (2 * (tol_min * ρ ^ 2 / 2) ^ 2 * ρ) * ((n : ℝ) / 2) := by
        rw [hc_exp_def]; ring
      have hle := mul_le_mul_of_nonneg_left hn'_ge_half
        (by positivity : 0 ≤ 2 * (tol_min * ρ ^ 2 / 2) ^ 2 * ρ)
      linarith)
    have hexp_lt := ProbabilityTheory.exp_neg_lt_four_div_sq (mul_pos hc_exp hn_pos_r)
    have hn_gt : 24 / c_exp ^ 2 < (n : ℝ) := by
      have h1 : Nat.ceil (24 / c_exp ^ 2) + 1 ≤ n :=
        (le_max_right _ _).trans ((le_max_right _ _).trans hn₀)
      have h2 := Nat.le_ceil (24 / c_exp ^ 2)
      have h3 : (Nat.ceil (24 / c_exp ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      linarith
    have h24 : 3 * (n : ℝ) * 2 * (4 / (c_exp * (n : ℝ)) ^ 2) < 1 := by
      have hpos_den : 0 < c_exp ^ 2 * (n : ℝ) := by positivity
      have heq : 3 * (n : ℝ) * 2 * (4 / (c_exp * (n : ℝ)) ^ 2) = 24 / (c_exp ^ 2 * (n : ℝ)) := by
        rw [eq_div_iff hpos_den.ne', mul_pow,
          show 3 * (n : ℝ) * 2 * (4 / (c_exp ^ 2 * (n : ℝ) ^ 2)) * (c_exp ^ 2 * (n : ℝ)) =
            24 * ((c_exp ^ 2 * (n : ℝ) ^ 2) / (c_exp ^ 2 * (n : ℝ) ^ 2)) by ring,
          div_self (by positivity), mul_one]
      rw [heq, div_lt_one hpos_den]
      exact (div_lt_iff₀' (sq_pos_of_pos hc_exp)).mp hn_gt
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hcard_le (by norm_num))
      (hexp_le.trans hexp_lt.le) (Real.exp_pos _).le (by positivity)).trans_lt h24
  obtain ⟨W, hW_disj, hW_union, hW_card, hW_close⟩ :=
    ProbabilityTheory.exists_sequential_powersetCard_partition ht_pos hn'_pos m hn'_sum B
      hρ0 htol_pos htol_le
      (fun i ↦ (hm_ge i).trans' (mul_le_mul_of_nonneg_left hn'_le_n hρ0.le)) hub
  have hW_sub : ∀ i : Fin t, W i ⊆ A₀ := fun i ↦ hW_union ▸ subset_biUnion_of_mem W (mem_univ i)
  refine ⟨W, fun i ↦ by
      rw [hA₀_def] at hW_sub; exact disjoint_sdiff_self_right.mono_right (hW_sub i),
    hW_disj, fun v ↦ ?_, hW_card, fun i ↦ ?_, fun i x ↦ ?_⟩
  · by_cases hv : v ∈ W₀
    · exact Or.inl hv
    · have hvA : v ∈ A₀ := by rw [hA₀_def]; exact mem_sdiff.mpr ⟨mem_univ v, hv⟩
      rw [← hW_union] at hvA
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp hvA
      exact Or.inr ⟨i, hi⟩
  · have hνR_in : ∀ j' : Fin k, (η / 4) * (k : ℝ) ≤ (R.inDegree j' : ℝ) := fun j' ↦ by
      have h := (hR_deg j').2
      rwa [hη_eq, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h
    have hR_exp4 : R.IsRobustOutExpander (ν / 4) (4 * τ) := by
      rwa [div_div, show (2 : ℝ) * 2 = 4 by norm_num,
        show (2 : ℝ) * (2 * τ) = 4 * τ by ring] at hR_exp
    have hbase3 : ν' ≤ (3 / 64) * ν * d * min (τ' / 4) (ν / 32) :=
      hν'_ub.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact split_induce_step G hε0 hε1 hν0 hτ'0 hτ'_ub hν_ub hc_half hc_τ' hc_ν hc_d
      hε16 hε_le_16 hsq_le_16
      (hτ_ub.trans (min_le_left _ _)) (hη_eq ▸ (hτ_ub.trans (min_le_right _ _)))
      (hν'_ub.trans ((min_le_right _ _).trans (min_le_left _ _)))
      hbase3 hn_pos_r hn'_pos hn'_le_n hk0 hm_cl4 (hm_ge i) (hW_card i) (hW_sub i)
      hU_sub hU_disj hU_card hA₀_miss (by rwa [hcard_compl] at hU'miss) hR_pairs hR_exp4 hνR_in
      fun j ↦ by
        have hcl := hW_close i (Sum.inr j)
        have hUa : #(U j ∩ A₀) = m_cl := by rw [inter_eq_left.mpr (hU_sub j), hU_card j]
        rwa [hB_def, htol_def, Sum.elim_inr, Sum.elim_inr, hUa] at hcl
  · have hdeg_pt := (real_le_minSemidegree_iff.mp hGdeg) x
    have hτ_η : ε ^ ((1 : ℝ) / 4) ≤ η / 96 := hε14_le_16.trans (hε16.trans (hη_eq ▸ hc_η))
    have hm_i_pos : (0 : ℝ) < (m i : ℝ) := lt_of_lt_of_le (mul_pos hρ0 hn_pos_r) (hm_ge i)
    have h_out : (#(W i ∩ univ.filter (fun v ↦ G.Adj x v)) : ℝ) =
        ((G.outNeighborSet x ∩ (W i : Set V)).ncard : ℝ) := by
      congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [and_comm]
    have h_in : (#(W i ∩ univ.filter (fun u ↦ G.Adj u x)) : ℝ) =
        ((G.inNeighborSet x ∩ (W i : Set V)).ncard : ℝ) := by
      congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    have hcl_out := hW_close i (Sum.inl (false, x))
    rw [hB_def, htol_def, Sum.elim_inl, Sum.elim_inl, hη_eq, hA₀_def] at hcl_out
    simp only [Bool.false_eq_true, ↓reduceIte] at hcl_out
    have hcl_in := hW_close i (Sum.inl (true, x))
    rw [hB_def, htol_def, Sum.elim_inl, Sum.elim_inl, hη_eq, hA₀_def] at hcl_in
    simp only [↓reduceIte] at hcl_in
    have h1 := split_deg_step hη0 hm_i_pos (hA₀_def ▸ hn'_pos) hτ_η hW₀
      (by rw [← G.outDegree_eq_card_filter]; exact hdeg_pt.1) hcl_out
    have h2 := split_deg_step hη0 hm_i_pos (hA₀_def ▸ hn'_pos) hτ_η hW₀
      (by rw [← G.inDegree_eq_card_filter]; exact hdeg_pt.2) hcl_in
    rw [h_out] at h1; rw [h_in] at h2; exact ⟨h1, h2⟩

/-- **Splitting robust out-expanders**: in the parameter hierarchy
`0 < 1/n₀ ≪ ν' ≪ ε ≪ ν ≪ τ ≪ τ' ≪ η`, every sufficiently large `n`-vertex robust
`(ν, τ)`-out-expander `G` with `δ^0(G) ≥ η * n` admits a partition `{W₀, W₁, ..., W_t}` of `V(G)`
for any prescribed `W₀` (`|W₀| ≤ ε^(1/4) * n`) and sizes `m_i ≥ ε^(1/3) * n` such that each
`G[W_i]` is a robust `(ν', τ')`-out-expander and every vertex of `G` sends and receives at least
`η * m_i / 4` arcs to/from each `W_i`. -/
theorem exists_split_robustOutExpander.{u} {η : ℝ} (hη : 0 < η) :
    ∃ τ'_max : ℝ, 0 < τ'_max ∧
      ∀ {τ' : ℝ}, 0 < τ' → τ' ≤ τ'_max →
        ∃ τ_max : ℝ, 0 < τ_max ∧
          ∀ {τ : ℝ}, 0 < τ → τ ≤ τ_max →
            ∃ ν_max : ℝ, 0 < ν_max ∧
              ∀ {ν : ℝ}, 0 < ν → ν ≤ ν_max →
                ∃ ε_max : ℝ, 0 < ε_max ∧
                  ∀ {ε : ℝ}, 0 < ε → ε ≤ ε_max →
                    ∃ ν'_max : ℝ, 0 < ν'_max ∧
                      ∀ {ν' : ℝ}, 0 < ν' → ν' ≤ ν'_max →
                        ∃ n₀ : ℕ, 1 ≤ n₀ ∧
                          ∀ {V : Type u} [Fintype V] (G : Digraph V),
                            n₀ ≤ Fintype.card V →
                            G.IsRobustOutExpander ν τ →
                            η * (Fintype.card V : ℝ) ≤ (G.minSemidegree : ℝ) →
                            ∀ {t : ℕ} (m : Fin t → ℕ) (W₀ : Finset V),
                              (∀ i : Fin t, ε ^ ((1 : ℝ) / 3) * (Fintype.card V : ℝ) ≤ (m i : ℝ)) →
                              (#W₀ : ℝ) ≤ ε ^ ((1 : ℝ) / 4) * (Fintype.card V : ℝ) →
                              #W₀ + ∑ i : Fin t, m i = Fintype.card V →
                              ∃ W : Fin t → Finset V,
                                (∀ i : Fin t, Disjoint W₀ (W i)) ∧
                                (∀ i j : Fin t, i ≠ j → Disjoint (W i) (W j)) ∧
                                (∀ v : V, v ∈ W₀ ∨ ∃ i : Fin t, v ∈ W i) ∧
                                (∀ i : Fin t, #(W i) = m i) ∧
                                (∀ i : Fin t, (G.induce (W i : Set V)).IsRobustOutExpander ν' τ') ∧
                                (∀ i : Fin t, ∀ x : V,
                                  (η / 4) * (m i : ℝ) ≤
                                    ((G.outNeighborSet x ∩ (W i : Set V)).ncard : ℝ) ∧
                                  (η / 4) * (m i : ℝ) ≤
                                    ((G.inNeighborSet x ∩ (W i : Set V)).ncard : ℝ)) := by
  refine ⟨1 / 2, by norm_num, fun {τ'} hτ'0 hτ'_ub ↦ ?_⟩
  refine ⟨min (τ' / 12) ((min η 1) / 32), by positivity [lt_min hη zero_lt_one],
    fun {τ} hτ0 hτ_ub ↦ ?_⟩
  refine ⟨τ, hτ0, fun {ν} hν0 hν_ub ↦ ?_⟩
  let c_eps : ℝ := min (1 / 2) (min (τ' / 16) (min ((min η 1) / 96)
    (min (ν / 256) (min (ν ^ 2 / 192) ((min ((min η 1) / 32) (ν ^ 2 / 64)) / 4)))))
  refine ⟨c_eps ^ 6, by positivity [lt_min hη zero_lt_one], fun {ε} hε0 hε_ub ↦ ?_⟩
  let ν'_max : ℝ := min (τ' / 2) (min (ν / 8)
    ((3 / 64) * ν * (min ((min η 1) / 32) (ν ^ 2 / 64)) * (min (τ' / 4) (ν / 32))))
  refine ⟨ν'_max, by positivity [lt_min hη zero_lt_one], fun {ν'} _ hν'_ub ↦ ?_⟩
  exact exists_split_robustOutExpander_of_bounds.{u} hε0 hν0 hτ0 hτ'0 hη
    hτ'_ub hτ_ub hν_ub hε_ub hν'_ub

end SplitRobust

end Digraph
