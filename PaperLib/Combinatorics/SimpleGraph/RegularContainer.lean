/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.Positivity

/-!
# Regular-Graph Independent Set Containers and Binary Entropy Tail Bounds

Reusable combinatorics and elementary analysis providing the Sapozhenko / Alon--Spencer
container theorem for independent sets in finite regular simple graphs, together with the
natural-logarithm binary entropy function and the standard binomial tail bound, all proved
unconditionally under standard Lean axioms.

## Main definitions

- `Real.binEntropyNat`: the natural-logarithm binary entropy
  `H(x) = -x * Real.log x - (1 - x) * Real.log (1 - x)`.

## Main results

- `SimpleGraph.exists_regular_container_finset`: Sapozhenko / Alon--Spencer container theorem
  for independent sets in finite `d`-regular simple graphs (`1 ≤ d`, `0 < δ < 2`).
- `Real.binEntropyNat_def`, `Real.binEntropyNat_zero`, `Real.binEntropyNat_one`,
  `Real.binEntropyNat_one_sub`, `Real.binEntropyNat_nonneg`,
  `Real.binEntropyNat_le_mul_one_sub_log`, `Real.binEntropyNat_le_five_mul_sqrt`: defining
  identity, symmetries, nonnegativity, and logarithmic / square-root upper bounds.
- `Real.sum_choose_le_exp_mul_binEntropyNat`: binary-entropy upper bound on the lower binomial
  tail `∑ i ≤ k, C(n, i) ≤ exp(n * H(k / n))` for `1 ≤ k` and `2 * k ≤ n`.
- `SimpleGraph.exists_regular_container_finset_top_fin_two`, `Real.binEntropyNat_half`,
  `Real.sum_choose_two_one_le_exp_binEntropyNat`: concrete non-vacuity witnesses.

## References

- A. A. Sapozhenko, *On the number of independent sets in expanders*, Diskret. Mat. **13**
  (2001), no. 1, 56–62; English transl., Discrete Math. Appl. **11** (2001), no. 2, 155–161.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley, Hoboken, NJ, 2016.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* Noga Alon, Ehud Friedgut, Gil Kalai, Guy Kindler, *The Success Probability in Levine’s Hat
  Problem, and Independent Sets in Graphs*, arXiv:2208.06858 (2022) (source licensed under CC BY
  4.0).

## Tags

simple graph, regular graph, independent set, container method, binary entropy, binomial tail
-/

public section

namespace SimpleGraph

/-! ### 1. Regular-Graph Independent Set Containers -/

section RegularContainer

variable {V : Type*}

/-- High-degree vertices inside a remaining subset `U` with respect to threshold `δ * d`. -/
private noncomputable def highDegVertices (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (U : Finset V) : Finset V :=
  U.filter fun v ↦ δ * (d : ℝ) ≤ ((U.filter (G.Adj v)).card : ℝ)

private lemma highDegVertices_subset (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (U : Finset V) :
    highDegVertices G δ d U ⊆ U :=
  Finset.filter_subset _ _

/-- Canonical minimum element of a nonempty `Finset V` under an enumeration `e : V ≃ Fin n`. -/
private def pickMin {n : ℕ} (e : V ≃ Fin n) (A : Finset V) (hA : A.Nonempty) : V :=
  e.symm ((A.image e).min' (hA.image e))

private lemma pickMin_mem {n : ℕ} (e : V ≃ Fin n) (A : Finset V) (hA : A.Nonempty) :
    pickMin e A hA ∈ A := by
  have hmem : (A.image e).min' (hA.image e) ∈ A.image e := Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨a, ha, hea⟩
  simpa [pickMin, ← hea] using ha

private lemma card_sdiff_singleton_pickMin_lt [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} {d : ℕ} {n : ℕ} {e : V ≃ Fin n} {U : Finset V}
    (hH : (highDegVertices G δ d U).Nonempty) :
    (U \ {pickMin e (highDegVertices G δ d U) hH}).card < U.card := by
  have hvU : pickMin e (highDegVertices G δ d U) hH ∈ U :=
    highDegVertices_subset G δ d U (pickMin_mem e _ hH)
  rw [Finset.sdiff_singleton_eq_erase]
  exact Finset.card_erase_lt_of_mem hvU

private lemma card_sdiff_insert_pickMin_lt [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} {d : ℕ} {e : V ≃ Fin (Fintype.card V)} {U : Finset V}
    (hH : (highDegVertices G δ d U).Nonempty) :
    (U \ insert (pickMin e (highDegVertices G δ d U) hH)
      (G.neighborFinset (pickMin e (highDegVertices G δ d U) hH))).card < U.card := by
  set v := pickMin e (highDegVertices G δ d U) hH
  have hsub : U \ insert v (G.neighborFinset v) ⊆ U \ {v} :=
    Finset.sdiff_subset_sdiff_right U
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v _))
  exact lt_of_le_of_lt (Finset.card_le_card hsub) (card_sdiff_singleton_pickMin_lt G hH)

/-- Deterministic greedy fingerprint-and-container extraction parameterized by a target set `A`,
accumulated fingerprint `S`, and remaining pool `U`. -/
private noncomputable def runContainer [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) (A : Finset V)
    (S U : Finset V) : Finset V × Finset V :=
  if hH : (highDegVertices G δ d U).Nonempty then
    let v := pickMin e (highDegVertices G δ d U) hH
    if v ∈ A then
      runContainer G δ d e A (insert v S) (U \ insert v (G.neighborFinset v))
    else
      runContainer G δ d e A S (U \ {v})
  else
    (S, U)
termination_by U.card
decreasing_by
  · exact card_sdiff_insert_pickMin_lt G hH
  · exact card_sdiff_singleton_pickMin_lt G hH

private lemma runContainer_of_not_nonempty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} {d : ℕ} {e : V ≃ Fin (Fintype.card V)} {A S U : Finset V}
    (hH : ¬(highDegVertices G δ d U).Nonempty) :
    runContainer G δ d e A S U = (S, U) := by
  rw [runContainer, dite_eq_right hH]

private lemma runContainer_of_mem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} {d : ℕ} {e : V ≃ Fin (Fintype.card V)} {A S U : Finset V}
    (hH : (highDegVertices G δ d U).Nonempty)
    (hv : pickMin e (highDegVertices G δ d U) hH ∈ A) :
    runContainer G δ d e A S U =
      runContainer G δ d e A (insert (pickMin e (highDegVertices G δ d U) hH) S)
        (U \ insert (pickMin e (highDegVertices G δ d U) hH)
          (G.neighborFinset (pickMin e (highDegVertices G δ d U) hH))) := by
  rw [runContainer, dite_eq_left hH]
  dsimp only
  rw [ite_eq_left hv]

private lemma runContainer_of_notMem [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {δ : ℝ} {d : ℕ} {e : V ≃ Fin (Fintype.card V)} {A S U : Finset V}
    (hH : (highDegVertices G δ d U).Nonempty)
    (hv : pickMin e (highDegVertices G δ d U) hH ∉ A) :
    runContainer G δ d e A S U =
      runContainer G δ d e A S (U \ {pickMin e (highDegVertices G δ d U) hH}) := by
  rw [runContainer, dite_eq_left hH]
  dsimp only
  rw [ite_eq_right hv]

private lemma runContainer_fst_subset_self [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) (A : Finset V) :
    ∀ (U S : Finset V), S ⊆ (runContainer G δ d e A S U).1 := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · by_cases hvA : pickMin e (highDegVertices G δ d U) hH ∈ A
      · rw [runContainer_of_mem G hH hvA]
        have hlt := hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)
        exact (Finset.subset_insert _ S).trans (ih _ hlt _ rfl _)
      · rw [runContainer_of_notMem G hH hvA]
        have hlt := hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)
        exact ih _ hlt _ rfl S
    · rw [runContainer_of_not_nonempty G hH]

private lemma runContainer_fst_subset_union [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) (A : Finset V) :
    ∀ (U S : Finset V), (runContainer G δ d e A S U).1 ⊆ S ∪ A := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · by_cases hvA : pickMin e (highDegVertices G δ d U) hH ∈ A
      · rw [runContainer_of_mem G hH hvA]
        have hlt := hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)
        refine (ih _ hlt _ rfl _).trans ?_
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert] at hx ⊢
        rcases hx with (rfl | hxS) | hxA
        · exact Or.inr hvA
        · exact Or.inl hxS
        · exact Or.inr hxA
      · rw [runContainer_of_notMem G hH hvA]
        have hlt := hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)
        exact ih _ hlt _ rfl S
    · rw [runContainer_of_not_nonempty G hH]
      exact Finset.subset_union_left

private lemma runContainer_eq_of_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) {A B : Finset V} :
    ∀ (U S : Finset V),
      (runContainer G δ d e A S U).1 ⊆ B → B ⊆ A →
      runContainer G δ d e B S U = runContainer G δ d e A S U := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S hSB hBA
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · set v := pickMin e (highDegVertices G δ d U) hH
      by_cases hvB : v ∈ B
      · have hvA : v ∈ A := hBA hvB
        rw [runContainer_of_mem G hH hvB, runContainer_of_mem G hH hvA]
        rw [runContainer_of_mem G hH hvA] at hSB
        exact ih _ (hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)) _ rfl _ hSB hBA
      · by_cases hvA : v ∈ A
        · rw [runContainer_of_mem G hH hvA] at hSB
          have hv_mem : v ∈
              (runContainer G δ d e A (insert v S) (U \ insert v (G.neighborFinset v))).1 :=
            runContainer_fst_subset_self G δ d e A _ _ (Finset.mem_insert_self _ _)
          exact absurd (hSB hv_mem) hvB
        · rw [runContainer_of_notMem G hH hvB, runContainer_of_notMem G hH hvA]
          rw [runContainer_of_notMem G hH hvA] at hSB
          exact ih _ (hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)) _ rfl _ hSB hBA
    · rw [runContainer_of_not_nonempty G hH, runContainer_of_not_nonempty G hH]

private lemma runContainer_snd_highDeg_empty [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) (A : Finset V) :
    ∀ (U S : Finset V), highDegVertices G δ d (runContainer G δ d e A S U).2 = ∅ := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · by_cases hvA : pickMin e (highDegVertices G δ d U) hH ∈ A
      · rw [runContainer_of_mem G hH hvA]
        exact ih _ (hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)) _ rfl _
      · rw [runContainer_of_notMem G hH hvA]
        exact ih _ (hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)) _ rfl _
    · rw [runContainer_of_not_nonempty G hH]
      exact Finset.not_nonempty_iff_eq_empty.mp hH

private lemma card_sdiff_insert_neighborFinset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U : Finset V} {v : V} (hv : v ∈ U) :
    (U \ insert v (G.neighborFinset v)).card + ((U.filter (G.Adj v)).card + 1) = U.card := by
  have hsub : insert v (U.filter (G.Adj v)) ⊆ U := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_filter] at hw
    rcases hw with rfl | ⟨hwU, _⟩
    · exact hv
    · exact hwU
  have hsdiff : U \ insert v (G.neighborFinset v) = U \ insert v (U.filter (G.Adj v)) := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_insert, SimpleGraph.mem_neighborFinset,
      Finset.mem_filter]
    tauto
  have hv_not_mem : v ∉ U.filter (G.Adj v) := by
    simp
  rw [hsdiff, ← Finset.card_insert_of_notMem hv_not_mem]
  exact Finset.card_sdiff_add_card_eq_card hsub

private lemma runContainer_card_invariant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) (A : Finset V) :
    ∀ (U S : Finset V),
      Disjoint S U →
      (S.card : ℝ) * (δ * (d : ℝ)) + (U.card : ℝ) ≤ (Fintype.card V : ℝ) →
      ((runContainer G δ d e A S U).1.card : ℝ) * (δ * (d : ℝ)) +
        ((runContainer G δ d e A S U).2.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S hDisj hInv
    rw [← hU] at hInv
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · set v := pickMin e (highDegVertices G δ d U) hH
      by_cases hvA : v ∈ A
      · rw [runContainer_of_mem G hH hvA]
        have hvH : v ∈ highDegVertices G δ d U := pickMin_mem e _ hH
        have hvU : v ∈ U := highDegVertices_subset G δ d U hvH
        have hdeg : δ * (d : ℝ) ≤ ((U.filter (G.Adj v)).card : ℝ) :=
          (Finset.mem_filter.mp hvH).2
        have hvS : v ∉ S := Finset.disjoint_right.mp hDisj hvU
        have hlt := hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)
        have hDisj' : Disjoint (insert v S) (U \ insert v (G.neighborFinset v)) := by
          rw [Finset.disjoint_insert_left]
          refine ⟨by simp, hDisj.mono_right Finset.sdiff_subset⟩
        have hcard_eq := card_sdiff_insert_neighborFinset G hvU
        have hcard_real :
            ((U \ insert v (G.neighborFinset v)).card : ℝ) +
              ((U.filter (G.Adj v)).card : ℝ) + 1 = (U.card : ℝ) := by
          exact_mod_cast hcard_eq
        have hInv' :
            ((insert v S).card : ℝ) * (δ * (d : ℝ)) +
              ((U \ insert v (G.neighborFinset v)).card : ℝ) ≤ (Fintype.card V : ℝ) := by
          rw [Finset.card_insert_of_notMem hvS, Nat.cast_add, Nat.cast_one]
          linarith
        exact ih _ hlt _ rfl _ hDisj' hInv'
      · rw [runContainer_of_notMem G hH hvA]
        have hlt := hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)
        have hDisj' : Disjoint S (U \ {v}) := hDisj.mono_right Finset.sdiff_subset
        have hcard_le : ((U \ {v}).card : ℝ) ≤ (U.card : ℝ) := by
          exact_mod_cast Finset.card_le_card Finset.sdiff_subset
        exact ih _ hlt _ rfl S hDisj' (by linarith)
    · rw [runContainer_of_not_nonempty G hH]
      exact hInv

private lemma runContainer_fst_card_le [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ0 : 0 < δ)
    (e : V ≃ Fin (Fintype.card V)) (A : Finset V) :
    ((runContainer G δ d e A ∅ Finset.univ).1.card : ℝ) ≤
      (Fintype.card V : ℝ) / (δ * (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hδd_pos : 0 < δ * (d : ℝ) := mul_pos hδ0 hd_pos
  have hInv := runContainer_card_invariant G δ d e A Finset.univ ∅
    (Finset.disjoint_empty_left _) (by simp)
  rw [le_div_iff₀ hδd_pos]
  have hU_nonneg : (0 : ℝ) ≤ ((runContainer G δ d e A ∅ Finset.univ).2.card : ℝ) :=
    Nat.cast_nonneg _
  linarith

private lemma runContainer_indep_subset [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (δ : ℝ) (d : ℕ) (e : V ≃ Fin (Fintype.card V)) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    ∀ (U S : Finset V),
      I ⊆ S ∪ U →
      I ⊆ (runContainer G δ d e I S U).1 ∪ (runContainer G δ d e I S U).2 := by
  intro U
  induction hU : U.card using Nat.strong_induction_on generalizing U with
  | ind k ih =>
    intro S hIU
    by_cases hH : (highDegVertices G δ d U).Nonempty
    · set v := pickMin e (highDegVertices G δ d U) hH
      by_cases hvI : v ∈ I
      · rw [runContainer_of_mem G hH hvI]
        have hlt := hU ▸ card_sdiff_insert_pickMin_lt G hH (e := e)
        refine ih _ hlt _ rfl _ ?_
        intro w hwI
        rcases Finset.mem_union.mp (hIU hwI) with hwS | hwU
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hwS)
        · by_cases hwv : w = v
          · exact Finset.mem_union_left _ (hwv ▸ Finset.mem_insert_self v S)
          · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwU, ?_⟩)
            simp only [Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
            exact ⟨hwv, hI hvI hwI (Ne.symm hwv)⟩
      · rw [runContainer_of_notMem G hH hvI]
        have hlt := hU ▸ card_sdiff_singleton_pickMin_lt G hH (e := e)
        refine ih _ hlt _ rfl S ?_
        intro w hwI
        rcases Finset.mem_union.mp (hIU hwI) with hwS | hwU
        · exact Finset.mem_union_left _ hwS
        · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hwU, ?_⟩)
          simp only [Finset.mem_singleton]
          rintro rfl
          exact hvI hwI
    · rw [runContainer_of_not_nonempty G hH]
      exact hIU

private lemma double_count_cut_edges (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    ∑ u ∈ A, (B.filter (G.Adj u)).card = ∑ w ∈ B, (A.filter (G.Adj w)).card := by
  have hsum_left : ∑ u ∈ A, (B.filter (G.Adj u)).card =
      ((A ×ˢ B).filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.card_filter]
  have hsum_right : ∑ w ∈ B, (A.filter (G.Adj w)).card =
      ((B ×ˢ A).filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Finset.card_filter]
  rw [hsum_left, hsum_right]
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, G.adj_symm hp.2⟩
  · intro p₁ _ p₂ _ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  · intro q hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, G.adj_symm hq.2⟩

private lemma card_le_div_two_sub_of_highDeg_empty [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [G.LocallyFinite] {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) {δ : ℝ} (hδ2 : δ < 2) {U : Finset V}
    (hEmpty : highDegVertices G δ d U = ∅) :
    (U.card : ℝ) ≤ (Fintype.card V : ℝ) / (2 - δ) := by
  classical
  have hsub_deg : ∀ u ∈ U,
      (1 - δ) * (d : ℝ) ≤ ((Uᶜ.filter (G.Adj u)).card : ℝ) := by
    intro u hu
    have hnotH : u ∉ highDegVertices G δ d U := by simp [hEmpty]
    have hlt : ((U.filter (G.Adj u)).card : ℝ) < δ * (d : ℝ) := by
      simpa [highDegVertices, hu, not_le] using hnotH
    have hpart :
        (U.filter (G.Adj u)).card + (Uᶜ.filter (G.Adj u)).card = d := by
      have hdisj : Disjoint (U.filter (G.Adj u)) (Uᶜ.filter (G.Adj u)) :=
        (disjoint_compl_right (a := U)).mono (Finset.filter_subset _ _)
          (Finset.filter_subset _ _)
      have hunion :
          U.filter (G.Adj u) ∪ Uᶜ.filter (G.Adj u) = G.neighborFinset u := by
        ext w
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
          SimpleGraph.mem_neighborFinset]
        by_cases hw : w ∈ U <;> simp [hw]
      rw [← Finset.card_union_of_disjoint hdisj, hunion,
        SimpleGraph.card_neighborFinset_eq_degree, hreg u]
    have hpart_real :
        ((U.filter (G.Adj u)).card : ℝ) + ((Uᶜ.filter (G.Adj u)).card : ℝ) = (d : ℝ) := by
      exact_mod_cast hpart
    linarith
  have hlower :
      (1 - δ) * (d : ℝ) * (U.card : ℝ) ≤
        ∑ u ∈ U, ((Uᶜ.filter (G.Adj u)).card : ℝ) := by
    calc (1 - δ) * (d : ℝ) * (U.card : ℝ)
        = ∑ _u ∈ U, ((1 - δ) * (d : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ u ∈ U, ((Uᶜ.filter (G.Adj u)).card : ℝ) := Finset.sum_le_sum hsub_deg
  have hupper_nat :
      ∑ u ∈ U, (Uᶜ.filter (G.Adj u)).card ≤ (Fintype.card V - U.card) * d := by
    rw [double_count_cut_edges G U Uᶜ]
    calc ∑ w ∈ Uᶜ, (U.filter (G.Adj w)).card
        ≤ ∑ _w ∈ Uᶜ, d := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hsub : U.filter (G.Adj w) ⊆ G.neighborFinset w := by
            intro u hu
            exact (SimpleGraph.mem_neighborFinset G w u).mpr (Finset.mem_filter.mp hu).2
          simpa [SimpleGraph.card_neighborFinset_eq_degree, hreg w] using
            Finset.card_le_card hsub
      _ = Uᶜ.card * d := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Fintype.card V - U.card) * d := by rw [Finset.card_compl]
  have hupper :
      ∑ u ∈ U, ((Uᶜ.filter (G.Adj u)).card : ℝ) ≤
        ((Fintype.card V : ℝ) - (U.card : ℝ)) * (d : ℝ) := by
    have hcard_le : U.card ≤ Fintype.card V := Finset.card_le_univ U
    have hcast :
        (((∑ u ∈ U, (Uᶜ.filter (G.Adj u)).card : ℕ) : ℝ)) ≤
          (((Fintype.card V - U.card) * d : ℕ) : ℝ) := by
      exact_mod_cast hupper_nat
    rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hcard_le] at hcast
    exact hcast
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have h2δ_pos : 0 < 2 - δ := by linarith
  have hmul : (2 - δ) * (U.card : ℝ) * (d : ℝ) ≤ (Fintype.card V : ℝ) * (d : ℝ) := by
    linarith
  have hle : (2 - δ) * (U.card : ℝ) ≤ (Fintype.card V : ℝ) :=
    le_of_mul_le_mul_right hmul hd_pos
  rw [le_div_iff₀ h2δ_pos]
  linarith

/-- **Sapozhenko / Alon--Spencer Regular-Graph Independent Set Container Theorem**:
In a finite `d`-regular simple graph `G` with `d ≥ 1` and parameter `0 < δ < 2`, there exists
a family `𝒞` of vertex containers of cardinality at most
`∑_{i=0}^{⌊|V|/(δ d)⌋} C(|V|, i)`, each of size at most `|V| / (δ d) + |V| / (2 - δ)`,
such that every independent set of `G` is contained in some `C ∈ 𝒞`. -/
theorem exists_regular_container_finset [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∃ 𝒞 : Finset (Finset V),
      𝒞.card ≤
        ∑ i ∈ Finset.range (Nat.floor ((Fintype.card V : ℝ) / (δ * (d : ℝ))) + 1),
          (Fintype.card V).choose i ∧
      (∀ C ∈ 𝒞,
        (C.card : ℝ) ≤
          (Fintype.card V : ℝ) / (δ * (d : ℝ)) + (Fintype.card V : ℝ) / (2 - δ)) ∧
      ∀ I : Finset V, G.IsIndepSet (I : Set V) → ∃ C ∈ 𝒞, I ⊆ C := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let n : ℕ := Fintype.card V
  let m : ℕ := Nat.floor ((n : ℝ) / (δ * (d : ℝ)))
  let ℱ : Finset (Finset V) :=
    (Finset.range (m + 1)).biUnion fun i ↦ (Finset.univ : Finset V).powersetCard i
  let containerOf : Finset V → Finset V := fun S ↦
    let p := runContainer G δ d e S ∅ Finset.univ
    p.1 ∪ p.2
  refine ⟨ℱ.image containerOf, ?_, ?_, ?_⟩
  -- Step 1: Bound the number of containers by the size of `ℱ`.
  · calc (ℱ.image containerOf).card
        ≤ ℱ.card := Finset.card_image_le
      _ ≤ ∑ i ∈ Finset.range (m + 1), ((Finset.univ : Finset V).powersetCard i).card :=
          Finset.card_biUnion_le
      _ = ∑ i ∈ Finset.range (m + 1), n.choose i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.card_powersetCard, Finset.card_univ]
  -- Step 2: Bound each container's cardinality via the invariant and edge counting.
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨S, _, rfl⟩
    set p := runContainer G δ d e S ∅ Finset.univ
    have hS_bound : (p.1.card : ℝ) ≤ (n : ℝ) / (δ * (d : ℝ)) :=
      runContainer_fst_card_le G hd hδ0 e S
    have hU_bound : (p.2.card : ℝ) ≤ (n : ℝ) / (2 - δ) :=
      card_le_div_two_sub_of_highDeg_empty G hd hreg hδ2
        (runContainer_snd_highDeg_empty G δ d e S Finset.univ ∅)
    have hunion : ((p.1 ∪ p.2).card : ℝ) ≤ (p.1.card : ℝ) + (p.2.card : ℝ) := by
      exact_mod_cast Finset.card_union_le p.1 p.2
    linarith
  -- Step 3: Cover every independent set `I` using its greedy fingerprint `p.1 ∈ ℱ`.
  · intro I hI
    set p := runContainer G δ d e I ∅ Finset.univ
    have hS_le_real : (p.1.card : ℝ) ≤ (n : ℝ) / (δ * (d : ℝ)) :=
      runContainer_fst_card_le G hd hδ0 e I
    have hS_le_m : p.1.card ≤ m := Nat.le_floor hS_le_real
    have hp1_mem : p.1 ∈ ℱ := by
      refine Finset.mem_biUnion.mpr ⟨p.1.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hS_le_m),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩
    have hp1_sub_I : p.1 ⊆ I := by
      simpa using runContainer_fst_subset_union G δ d e I Finset.univ ∅
    have hrecon : runContainer G δ d e p.1 ∅ Finset.univ = p :=
      runContainer_eq_of_subset G δ d e Finset.univ ∅ Finset.Subset.rfl hp1_sub_I
    refine ⟨containerOf p.1, Finset.mem_image_of_mem containerOf hp1_mem, ?_⟩
    change I ⊆ (runContainer G δ d e p.1 ∅ Finset.univ).1 ∪
      (runContainer G δ d e p.1 ∅ Finset.univ).2
    rw [hrecon]
    exact runContainer_indep_subset G δ d e hI Finset.univ ∅ (by simp)

/-- Nontrivial witness for `SimpleGraph.exists_regular_container_finset` on the `1`-regular
complete graph `K_2 = (⊤ : SimpleGraph (Fin 2))` with `δ = 1`. -/
theorem exists_regular_container_finset_top_fin_two :
    ∃ 𝒞 : Finset (Finset (Fin 2)),
      𝒞.card ≤ 4 ∧
      (∀ C ∈ 𝒞, (C.card : ℝ) ≤ 4) ∧
      ∀ I : Finset (Fin 2), (⊤ : SimpleGraph (Fin 2)).IsIndepSet (I : Set (Fin 2)) →
        ∃ C ∈ 𝒞, I ⊆ C := by
  have hreg : (⊤ : SimpleGraph (Fin 2)).IsRegularOfDegree 1 := by
    intro v
    simp
  rcases exists_regular_container_finset (⊤ : SimpleGraph (Fin 2)) (d := 1) le_rfl hreg
      (δ := 1) zero_lt_one one_lt_two with ⟨𝒞, hcard, hsz, hcov⟩
  refine ⟨𝒞, ?_, ?_, hcov⟩
  · have hfloor : Nat.floor ((Fintype.card (Fin 2) : ℝ) / ((1 : ℝ) * (1 : ℕ))) = 2 := by
      norm_num
    rw [hfloor] at hcard
    have hsum : ∑ i ∈ Finset.range (2 + 1), (Fintype.card (Fin 2)).choose i = 4 := by
      simp [Finset.sum_range_succ]
    omega
  · intro C hC
    have h := hsz C hC
    norm_num at h
    exact_mod_cast h

end RegularContainer

end SimpleGraph

/-! ### 2. Binary Entropy and Binomial Tail Bound -/

namespace Real

/-- The natural-logarithm binary entropy `H(x) = -x log x - (1 - x) log (1 - x)`. -/
@[expose] noncomputable def binEntropyNat (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

/-- Defining formula for `Real.binEntropyNat`. -/
theorem binEntropyNat_def (x : ℝ) :
    binEntropyNat x = -x * Real.log x - (1 - x) * Real.log (1 - x) :=
  rfl

/-- `Real.binEntropyNat 0 = 0`. -/
@[simp]
theorem binEntropyNat_zero : binEntropyNat 0 = 0 := by
  simp [binEntropyNat_def]

/-- `Real.binEntropyNat 1 = 0`. -/
@[simp]
theorem binEntropyNat_one : binEntropyNat 1 = 0 := by
  simp [binEntropyNat_def]

/-- Symmetry of binary entropy: `H(1 - x) = H(x)`. -/
@[simp]
theorem binEntropyNat_one_sub (x : ℝ) : binEntropyNat (1 - x) = binEntropyNat x := by
  simp only [binEntropyNat_def, sub_sub_cancel]
  ring

/-- Nonnegativity of `Real.binEntropyNat` on `[0, 1]`. -/
theorem binEntropyNat_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binEntropyNat x := by
  rw [binEntropyNat_def]
  have hx_log_nonpos : x * Real.log x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hx0 (Real.log_nonpos hx0 hx1)
  have h1x_log_nonpos : (1 - x) * Real.log (1 - x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  linarith

private lemma neg_log_one_sub_le {x : ℝ} (hx1 : x < 1) :
    -Real.log (1 - x) ≤ x / (1 - x) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog_inv : -Real.log (1 - x) ≤ 1 / (1 - x) - 1 := by
    simpa [Real.log_inv, one_div] using Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
  have hsimp : 1 / (1 - x) - 1 = x / (1 - x) := by
    field_simp [h1x_pos.ne']
    ring
  linarith

/-- Elementary logarithmic upper bound `H(x) ≤ x (1 - log x)` for `x ∈ (0, 1)`. -/
theorem binEntropyNat_le_mul_one_sub_log {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binEntropyNat x ≤ x * (1 - Real.log x) := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog_inv := neg_log_one_sub_le hx1
  have hdiv : ((1 - x) / x) * (-Real.log (1 - x)) ≤ 1 := by
    calc ((1 - x) / x) * (-Real.log (1 - x))
        ≤ ((1 - x) / x) * (x / (1 - x)) :=
          mul_le_mul_of_nonneg_left hlog_inv (div_nonneg h1x_pos.le hx0.le)
      _ = 1 := by field_simp [hx0.ne', h1x_pos.ne']
  have hmul : binEntropyNat x / x ≤ 1 - Real.log x := by
    rw [binEntropyNat_def]
    have hsplit :
        (-x * Real.log x - (1 - x) * Real.log (1 - x)) / x =
          ((1 - x) / x) * (-Real.log (1 - x)) - Real.log x := by
      field_simp [hx0.ne']
      ring
    linarith
  rw [mul_comm]
  exact (div_le_iff₀ hx0).mp hmul

/-- Elementary square-root upper bound `H(x) ≤ 5 √x` for `x ∈ (0, 1)`. -/
theorem binEntropyNat_le_five_mul_sqrt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    binEntropyNat x ≤ 5 * √x := by
  rw [binEntropyNat_def]
  have hsq_pos : 0 < √x := Real.sqrt_pos.mpr hx0
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have hlog_x : -x * Real.log x ≤ 2 * √x := by
    have hlog_eq : Real.log x = 2 * Real.log (√x) := by
      conv_lhs => rw [← Real.sq_sqrt hx0.le]
      rw [Real.log_pow]
      ring
    have hlog_inv : -Real.log (√x) ≤ 1 / √x - 1 := by
      simpa [Real.log_inv, one_div] using Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have hmul : 2 * x * (-Real.log (√x)) ≤ 2 * x * (1 / √x - 1) :=
      mul_le_mul_of_nonneg_left hlog_inv (by positivity)
    have hsimp : 2 * x * (1 / √x) = 2 * √x := by
      have hsq : √x * √x = x := Real.mul_self_sqrt hx0.le
      field_simp [hsq_pos.ne']
      linarith
    nlinarith
  have hlog_1x : -(1 - x) * Real.log (1 - x) ≤ √x := by
    have hmul : (1 - x) * (-Real.log (1 - x)) ≤ (1 - x) * (x / (1 - x)) :=
      mul_le_mul_of_nonneg_left (neg_log_one_sub_le hx1) h1x_pos.le
    have hsimp : (1 - x) * (x / (1 - x)) = x := by
      field_simp [h1x_pos.ne']
    have hx_le_sqrt : x ≤ √x := by
      have hsq_le_one : √x ≤ 1 := Real.sqrt_le_one.mpr hx1.le
      nlinarith [Real.mul_self_sqrt hx0.le]
    linarith
  linarith

/-- **Binary-Entropy Binomial Tail Bound**: for `1 ≤ k` and `2 * k ≤ n`,
`∑_{i=0}^{k} C(n, i) ≤ exp(n * H(k / n))`. -/
theorem sum_choose_le_exp_mul_binEntropyNat {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k ≤ n) :
    (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) ≤
      Real.exp ((n : ℝ) * binEntropyNat ((k : ℝ) / (n : ℝ))) := by
  have hk_le_n : k ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set p : ℝ := (k : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := div_pos hk_pos hn_pos
  have h2p_le_one : 2 * p ≤ 1 := by
    rw [show 2 * p = (2 * (k : ℝ)) / (n : ℝ) by ring, div_le_one hn_pos]
    exact_mod_cast hkn
  have hp_le_1p : p ≤ 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hweight_pos : 0 < p ^ k * (1 - p) ^ (n - k) :=
    mul_pos (pow_pos hp_pos k) (pow_pos h1p_pos (n - k))
  have hnp : (n : ℝ) * p = (k : ℝ) := mul_div_cancel₀ _ hn_pos.ne'
  have hn1p : (n : ℝ) * (1 - p) = ((n - k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk_le_n]
    linarith
  -- Step 1: Identify `exp(n * H(p))` as the reciprocal of `p ^ k * (1 - p) ^ (n - k)`.
  have hexp_mul :
      Real.exp ((n : ℝ) * binEntropyNat p) * (p ^ k * (1 - p) ^ (n - k)) = 1 := by
    have hpow_p : p ^ k = Real.exp ((k : ℝ) * Real.log p) := by
      rw [exp_natCast_mul, Real.exp_log hp_pos]
    have hpow_1p : (1 - p) ^ (n - k) = Real.exp (((n - k : ℕ) : ℝ) * Real.log (1 - p)) := by
      rw [exp_natCast_mul, Real.exp_log h1p_pos]
    rw [hpow_p, hpow_1p, ← Real.exp_add, ← Real.exp_add, binEntropyNat_def]
    have hzero :
        (n : ℝ) * (-p * Real.log p - (1 - p) * Real.log (1 - p)) +
          ((k : ℝ) * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p)) = 0 := by
      rw [← hnp, ← hn1p]
      ring
    rw [hzero, Real.exp_zero]
  -- Step 2: Bound the weighted lower binomial tail by `(p + (1 - p)) ^ n = 1`.
  have hsum_mul :
      (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) * (p ^ k * (1 - p) ^ (n - k)) ≤ 1 := by
    rw [Finset.sum_mul]
    calc ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (p ^ k * (1 - p) ^ (n - k))
        ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hpow_le : p ^ (k - i) ≤ (1 - p) ^ (k - i) :=
            pow_le_pow_left₀ hp_pos.le hp_le_1p (k - i)
          have hterm : p ^ k * (1 - p) ^ (n - k) ≤ p ^ i * (1 - p) ^ (n - i) := by
            have hk_eq : i + (k - i) = k := Nat.add_sub_cancel' hik
            have hni_eq : (k - i) + (n - k) = n - i := by omega
            have hp_eq : p ^ k = p ^ i * p ^ (k - i) := by
              conv_lhs => rw [← hk_eq, pow_add]
            have h1p_eq : (1 - p) ^ (n - i) = (1 - p) ^ (k - i) * (1 - p) ^ (n - k) := by
              conv_lhs => rw [← hni_eq, pow_add]
            rw [hp_eq, h1p_eq]
            have hfac_nonneg : 0 ≤ p ^ i * (1 - p) ^ (n - k) := by positivity
            nlinarith
          exact mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (p ^ i * (1 - p) ^ (n - i)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ hk_le_n)) ?_
          intro i _ _
          positivity
      _ = (p + (1 - p)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = 1 := by simp
  -- Step 3: Cancel the positive weight `p ^ k * (1 - p) ^ (n - k)`.
  have hbound :
      (∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) * (p ^ k * (1 - p) ^ (n - k)) ≤
        Real.exp ((n : ℝ) * binEntropyNat p) * (p ^ k * (1 - p) ^ (n - k)) := by
    linarith
  exact le_of_mul_le_mul_right hbound hweight_pos

/-- Exact value witness: `Real.binEntropyNat (1 / 2) = Real.log 2`. -/
theorem binEntropyNat_half : binEntropyNat (1 / 2) = Real.log 2 := by
  rw [binEntropyNat_def]
  have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hsub, one_div, Real.log_inv]
  ring

/-- Nontrivial witness for `Real.sum_choose_le_exp_mul_binEntropyNat` at `n = 2`, `k = 1`:
`C(2, 0) + C(2, 1) = 3 ≤ exp(2 * H(1 / 2)) = 4`. -/
theorem sum_choose_two_one_le_exp_binEntropyNat :
    (∑ i ∈ Finset.range 2, ((2 : ℕ).choose i : ℝ)) ≤
      Real.exp ((2 : ℝ) * binEntropyNat (1 / 2)) ∧
      Real.exp ((2 : ℝ) * binEntropyNat (1 / 2)) = 4 := by
  refine ⟨?_, ?_⟩
  · simpa using sum_choose_le_exp_mul_binEntropyNat (n := 2) (k := 1) le_rfl (by omega)
  · rw [binEntropyNat_half,
      show (2 : ℝ) * Real.log 2 = ((2 : ℕ) : ℝ) * Real.log 2 by norm_num,
      exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num

end Real
