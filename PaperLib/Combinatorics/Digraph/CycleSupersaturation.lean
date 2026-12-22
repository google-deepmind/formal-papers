module

public import PaperLib.Combinatorics.Digraph.DirectedRegularity
public import PaperLib.Combinatorics.Digraph.ShortCycle
public import PaperLib.Combinatorics.Digraph.Subgraph
public import PaperLib.Combinatorics.ExtremalGraphTheory.HypergraphTuran
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSupersaturation
import PaperLib.Combinatorics.Regularity.PartiteCounting
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cycle Supersaturation and Directed Cycle Blowups in Dense Digraphs

Quantitative cycle supersaturation and polylogarithmic directed cycle blowup containment theorems
for finite directed graphs with linear minimum outdegree:

1. **Oriented regular cluster digraph via Hall's Marriage Theorem**
   (`Digraph.exists_oriented_regular_reduced_of_minOutDegree`): every sufficiently large finite
   oriented digraph `D` with `δ^+(D) ≥ α |V|` admits pairwise-disjoint clusters `U_i` of size
   `≥ m` (`|V| ≤ 2 T_max m`) and an oriented reduced digraph `R` on `k ≤ T_max` vertices with
   `δ^+(R) ≥ (α - ε) k` whose arcs represent `(ε₀, d)`-directed-regular pairs.
2. **Directed `ℓ`-cycle counting along regular blowup chains**
   (`Digraph.card_directedCycleTuples_of_isDirUniform`,
   `Digraph.exists_finset_indexedCycle_ge_of_isDirUniform`): along any `ℓ`-cycle (`ℓ ≥ 3`) of
   directed `ε₀`-regular pairs of density `≥ d` on pairwise-disjoint clusters, there are at least
   `(d^ℓ - ℓ ε₀) ∏ |W_i|` directed `ℓ`-cycle tuples and distinct `D.IndexedCycle ℓ`.
3. **Hypergraph-to-blowup alignment**
   (`Digraph.exists_copy_directedCycleBlowup_of_completeMultipartite_embeds`): any embedded
   `K^{(ℓ)}_{b,…,b}` in an `ℓ`-uniform hypergraph supported on directed `ℓ`-cycles across
   pairwise-disjoint clusters `W_0, …, W_{ℓ-1}` yields a copy of `directedCycleBlowup ℓ b` in `D`.
4. **Main cycle supersaturation theorems** for arbitrary finite loopless digraphs with
   `δ^+(D) ≥ α |V|` (`0 < α < 1`, `0 < ε < α`):
   - `Digraph.exists_card_indexedCycle_ge_mul_pow_of_minOutDegree`: at least `c |V|^ℓ` directed
     `ℓ`-cycles for some `2 ≤ ℓ < 2 / (α - ε)`.
   - `Digraph.exists_copy_directedCycleBlowup_polylog_of_minOutDegree`: a copy of
     `directedCycleBlowup ℓ b` for some `2 ≤ ℓ < 2 / (α - ε)` and
     `b ≥ c (log |V|)^{1 / (ℓ - 1)}`.
5. **Non-vacuity and sharpness witnesses**: concrete verification (with standard axioms only) on
   `directedCycleBlowup 3 2` and `directedCycleBlowup 3 m`, and negative witnesses on
   `(⊥ : Digraph (Fin 3))`.

## Main declarations

- `Digraph.exists_oriented_regular_reduced_of_minOutDegree`
- `Digraph.card_directedCycleTuples_of_isDirUniform`,
  `Digraph.exists_finset_indexedCycle_ge_of_isDirUniform`
- `Digraph.exists_copy_directedCycleBlowup_of_completeMultipartite_embeds`
- `Digraph.exists_card_indexedCycle_ge_mul_pow_of_minOutDegree`,
  `Digraph.exists_copy_directedCycleBlowup_polylog_of_minOutDegree`
- `Digraph.directedCycleBlowup_three_two_regular_cycle_witness`,
  `Digraph.exists_oriented_minOutDegree_one_third_witness`,
  `Digraph.bot_fin3_no_directedCycle_witness`

## References

* Andrzej Grzesik, Vojtěch Rödl, Jan Volec, *Subgraphs with a positive minimum semidegree in
  digraphs with large outdegree*, arXiv:2408.06015 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function SzemerediRegularity

namespace Digraph

/-! ### Section 1: Oriented Regular Reduced Digraph via Hall's Marriage Theorem -/

section OrientedReduced

private lemma stepBound_iterate_mono_local {i j : ℕ} (hij : i ≤ j) (k : ℕ) :
    stepBound^[i] k ≤ stepBound^[j] k := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_stepBound _)

private lemma dirPairDensity_add_symm_le_one {V : Type*} {D : Digraph V} (hD : D.IsOriented)
    (A B : Finset V) : D.dirPairDensity A B + D.dirPairDensity B A ≤ 1 := by
  by_cases hA : #A = 0
  · rw [Finset.card_eq_zero.mp hA, dirPairDensity_empty_left, dirPairDensity_empty_right]; norm_num
  · by_cases hB : #B = 0
    · rw [Finset.card_eq_zero.mp hB, dirPairDensity_empty_left, dirPairDensity_empty_right]
      norm_num
    · have hprod : (0 : ℝ) < (#A : ℝ) * (#B : ℝ) := mul_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hA)) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hB))
      have harc : (D.arcCountBetween A B : ℝ) + (D.arcCountBetween B A : ℝ) ≤
          (#A : ℝ) * (#B : ℝ) := by exact_mod_cast D.arcCountBetween_add_symm_le_mul hD A B
      rw [dirPairDensity_def, dirPairDensity_def, mul_comm (#B : ℝ) (#A : ℝ), ← add_div,
        div_le_one hprod]
      exact harc

private lemma arcCountBetween_le_mul_local {V : Type*} (D : Digraph V) (A B : Finset V) :
    (D.arcCountBetween A B : ℝ) ≤ (#A : ℝ) * (#B : ℝ) := by
  classical
  rw [arcCountBetween_eq_card_filter]
  exact_mod_cast (card_filter_le _ _).trans_eq (card_product A B)

private lemma arcCountBetween_le_of_dirPairDensity_lt {V : Type*} (D : Digraph V) {d : ℝ}
    (A B : Finset V) (hlt : D.dirPairDensity A B < d) :
    (D.arcCountBetween A B : ℝ) ≤ d * (#A : ℝ) * (#B : ℝ) := by
  by_cases h0 : (#A : ℝ) * (#B : ℝ) = 0
  · rcases mul_eq_zero.mp h0 with hA | hB
    · simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hA)]
    · simp [card_eq_zero.mp (Nat.cast_eq_zero.mp hB)]
  · have h1 : 0 < (#A : ℝ) * (#B : ℝ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    rw [dirPairDensity_def, div_lt_iff₀ h1] at hlt; linarith

private lemma sum_parts_arcCountBetween_local {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : Finpartition (univ : Finset V)) (A : Finset V) :
    ∑ B ∈ P.parts, D.arcCountBetween A B = ∑ u ∈ A, D.outDegree u := by
  classical
  have hnc : ∀ B : Finset V, D.arcCountBetween A B = ∑ u ∈ A, #(B.filter fun w ↦ D.Adj u w) :=
    fun B ↦ by
      rw [D.arcCountBetween_eq_sum_outNeighbor]; refine sum_congr rfl fun u _ ↦ ?_
      rw [← Set.ncard_coe_finset]; congr 1; ext w; simp [and_comm]
  simp_rw [hnc]; rw [sum_comm]; refine sum_congr rfl fun u _ ↦ ?_
  have hpart : (univ.filter fun w : V ↦ D.Adj u w) =
      P.parts.biUnion fun B ↦ B.filter fun w ↦ D.Adj u w := by
    ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
    exact ⟨fun h ↦ let ⟨B, hBp, hwB⟩ := P.exists_mem (mem_univ w); ⟨B, hBp, hwB, h⟩,
      fun ⟨_, _, _, h⟩ ↦ h⟩
  rw [D.outDegree_eq_card_filter, hpart, card_biUnion]
  exact fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono (filter_subset _ _) (filter_subset _ _)

private lemma hall_orient_reduced_digraph {k q : ℕ} (y : Fin k → Fin k → ℝ)
    (hy0 : ∀ i j, 0 ≤ y i j) (hy_diag : ∀ i, y i i = 0)
    (hy_symm : ∀ i j, y i j + y j i ≤ 1)
    (hy_row : ∀ i : Fin k, (q : ℝ) ≤ ∑ j : Fin k, y i j) :
    ∃ R : Digraph (Fin k), R.IsOriented ∧ (∀ i : Fin k, q ≤ R.outDegree i) ∧
      ∀ i j : Fin k, R.Adj i j → 0 < y i j := by
  classical
  let r : Fin k × Fin q → Sym2 (Fin k) → Prop :=
    fun p e ↦ ∃ j : Fin k, e = s(p.1, j) ∧ 0 < y p.1 j
  have hhall : ∀ A : Finset (Fin k × Fin q), #A ≤ #{e : Sym2 (Fin k) | ∃ p ∈ A, r p e} := by
    intro A
    let S : Finset (Fin k) := A.image Prod.fst
    let E_A : Finset (Sym2 (Fin k)) := univ.filter fun e ↦ ∃ p ∈ A, r p e
    have hA_le : (#A : ℝ) ≤ (q : ℝ) * (#S : ℝ) := by
      have hsub : A ⊆ S ×ˢ (univ : Finset (Fin q)) := fun p hp ↦
        mem_product.mpr ⟨mem_image_of_mem _ hp, mem_univ _⟩
      exact_mod_cast (card_le_card hsub).trans_eq
        (by rw [card_product, card_univ, Fintype.card_fin, mul_comm])
    have hqS : (q : ℝ) * (#S : ℝ) ≤ ∑ i ∈ S, ∑ j : Fin k, y i j :=
      (by rw [sum_const, nsmul_eq_mul, mul_comm] : (q : ℝ) * (#S : ℝ) = ∑ _i ∈ S, (q : ℝ)).trans_le
        (sum_le_sum fun i _ ↦ hy_row i)
    let pairFib : Sym2 (Fin k) → Finset (Fin k × Fin k) :=
      fun e ↦ (univ ×ˢ univ).filter fun p ↦ p.1 ≠ p.2 ∧ s(p.1, p.2) = e
    have hfib_sum : ∀ e : Sym2 (Fin k), ∑ p ∈ pairFib e, y p.1 p.2 ≤ 1 := fun e ↦ by
      induction e using Sym2.ind with | _ a b =>
      by_cases hab : a = b
      · subst hab
        have hemp : pairFib s(a, a) = ∅ := eq_empty_of_forall_notMem fun p hp ↦ by
          rcases p with ⟨u, v⟩; rcases (mem_filter.mp hp).2 with ⟨hne, heq⟩
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact hne (h1.trans h2.symm)
        rw [hemp, sum_empty]; norm_num
      · have heq : pairFib s(a, b) = {(a, b), (b, a)} := by
          ext ⟨u, v⟩; simp only [pairFib, mem_filter, mem_product, mem_univ, true_and,
            mem_insert, mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hab, Ne.symm hab]
        rw [heq, sum_pair (fun h ↦ hab (congrArg Prod.fst h))]; exact hy_symm a b
    have hdisj_fib : Set.PairwiseDisjoint (E_A : Set (Sym2 (Fin k))) pairFib :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ hp₁ hp₂ ↦
        hne ((mem_filter.mp hp₁).2.2.symm.trans (mem_filter.mp hp₂).2.2)
    have hS_le_fib : ∑ i ∈ S, ∑ j : Fin k, y i j ≤ ∑ e ∈ E_A, ∑ p ∈ pairFib e, y p.1 p.2 := by
      rw [← sum_biUnion hdisj_fib, ← sum_product' S univ y]
      have hmask : ∑ p ∈ S ×ˢ univ, y p.1 p.2 =
          ∑ p ∈ S ×ˢ univ, if p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_A then y p.1 p.2 else 0 := by
        refine sum_congr rfl fun p hp ↦ ?_
        by_cases hcond : p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_A
        · simp [hcond]
        · rw [show (if p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ E_A then y p.1 p.2 else 0) = 0 by simp [hcond]]
          apply le_antisymm _ (hy0 p.1 p.2)
          by_contra hpos; push Not at hpos
          obtain ⟨a, haA, ha1⟩ := mem_image.mp (mem_product.mp hp).1
          have hne : p.1 ≠ p.2 := fun h ↦ by rw [h, hy_diag] at hpos; exact lt_irrefl _ hpos
          exact hcond ⟨hne, mem_filter.mpr ⟨mem_univ _, a, haA, p.2, by rw [ha1], by rwa [ha1]⟩⟩
      rw [hmask, ← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦ hy0 p.1 p.2)
      rcases mem_filter.mp hp with ⟨_, hne, heE⟩
      exact mem_biUnion.mpr ⟨s(p.1, p.2), heE,
        mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, hne, rfl⟩⟩
    have hreal : (#A : ℝ) ≤ (#E_A : ℝ) :=
      (hA_le.trans hqS).trans (hS_le_fib.trans ((sum_le_sum fun e _ ↦ hfib_sum e).trans (by simp)))
    exact_mod_cast hreal
  obtain ⟨f, hf_inj, hf_rel⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp hhall
  let R : Digraph (Fin k) := ⟨fun i j ↦ ∃ a : Fin q, f (i, a) = s(i, j)⟩
  have hR_pos : ∀ i j : Fin k, R.Adj i j → 0 < y i j := by
    rintro i j ⟨a, ha⟩; obtain ⟨j', heq, hpos⟩ := hf_rel (i, a)
    have hij' : i ≠ j' := fun h ↦ by rw [← h, hy_diag] at hpos; exact lt_irrefl _ hpos
    rcases Sym2.eq_iff.mp (ha.symm.trans heq) with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact hpos
    · exact (hij' h1).elim
  refine ⟨R, ?_, fun i ↦ ?_, hR_pos⟩
  · rintro i j ⟨a, ha⟩ ⟨b, hb⟩
    have hij : i = j := congrArg Prod.fst (hf_inj (ha.trans (Sym2.eq_swap.trans hb.symm)))
    have hpos := hR_pos i j ⟨a, ha⟩; rw [hij, hy_diag] at hpos; exact lt_irrefl _ hpos
  · rw [R.outDegree_eq_card_filter]
    choose g hg_eq _ using fun a : Fin q ↦ hf_rel (i, a)
    have hginj : Injective g := fun a₁ a₂ ha ↦ congrArg Prod.snd
      (hf_inj ((hg_eq a₁).trans ((congrArg (fun j ↦ s(i, j)) ha).trans (hg_eq a₂).symm)))
    calc q = #(univ : Finset (Fin q)) := (card_fin q).symm
      _ ≤ #(univ.filter (R.Adj i)) := card_le_card_of_injOn g
          (fun a _ ↦ mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, a, hg_eq a⟩))
          (fun _ _ _ _ h ↦ hginj h)

private lemma regular_reduced_row_sum_ge {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (P : Finpartition (univ : Finset V))
    (B_bad P_good : Finset (Finset V)) (v_out : Finset V → Finset (Finset V))
    (k m : ℕ) (e : Fin k ≃ P_good) (U : Fin k → Finset V) (y : Fin k → Fin k → ℝ)
    {ε₀ d α ε : ℝ} (hd : 0 < d) (hα : 0 < α) (hε : 0 < ε) (hα1 : α ≤ 1)
    (hm1 : 1 ≤ m) (hPgood_sub : P_good ⊆ P.parts)
    (hPgood_mem : ∀ B ∈ P.parts, B ∉ B_bad → B ∈ P_good) (hBsub : B_bad ⊆ P.parts)
    (hvsub : ∀ A, v_out A ⊆ P.parts)
    (hvspec : ∀ A B, B ∈ v_out A ↔ B ∈ P.parts ∧ (A = B ∨ ¬ D.IsDirUniform ε₀ A B))
    (hUdef : ∀ i, U i = (e i).val) (hy0 : ∀ a b, 0 ≤ y a b)
    (hy_eq : ∀ i j, i ≠ j → D.IsDirUniform ε₀ (U i) (U j) → d ≤ D.dirPairDensity (U i) (U j) →
      y i j = D.dirPairDensity (U i) (U j))
    (hPcard : ∀ W ∈ P.parts, m ≤ #W ∧ #W ≤ m + 1)
    (htm : (#P.parts : ℝ) * (m : ℝ) ≤ (Fintype.card V : ℝ))
    (hdeg : α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (hB_bad_ub : (#B_bad : ℝ) + Real.sqrt ε₀ * (#P.parts : ℝ) + d * (k : ℝ) ≤ (ε / 3) * (k : ℝ))
    (hnot_bad : ∀ i, (#(v_out (U i)) : ℝ) ≤ Real.sqrt ε₀ * (#P.parts : ℝ))
    (hkt : (k : ℝ) ≤ (#P.parts : ℝ)) (hm8 : 8 / ε ≤ (m : ℝ))
    (hepsk : (1 : ℝ) ≤ (ε / 6) * (k : ℝ)) (i : Fin k) :
    (α - ε) * (k : ℝ) + 1 ≤ ∑ j : Fin k, y i j := by
  set n := Fintype.card V; set t := #P.parts
  have hUcard : ∀ j, m ≤ #(U j) := fun j ↦ (hPcard (U j) (hUdef j ▸ hPgood_sub (e j).property)).1
  have hUi_pos : (0 : ℝ) < (#(U i) : ℝ) := by exact_mod_cast lt_of_lt_of_le hm1 (hUcard i)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hB_pt : ∀ B ∈ P.parts, (D.arcCountBetween (U i) B : ℝ) ≤
      (#(U i) : ℝ) * ((m : ℝ) + 1) *
        ((if B ∈ B_bad then (1 : ℝ) else 0) + (if B ∈ v_out (U i) then 1 else 0) +
          (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0)) := fun B hBp ↦ by
    have hB_ub : (#B : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (hPcard B hBp).2
    have hsub_ub : (D.arcCountBetween (U i) B : ℝ) ≤ (#(U i) : ℝ) * ((m : ℝ) + 1) :=
      (arcCountBetween_le_mul_local D (U i) B).trans
        (mul_le_mul_of_nonneg_left hB_ub (Nat.cast_nonneg _))
    by_cases hBb : B ∈ B_bad
    · have h12 : 0 ≤ (if B ∈ v_out (U i) then (1 : ℝ) else 0) +
          (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0) := by
        refine add_nonneg (by split_ifs <;> norm_num) ?_
        split_ifs
        · exact add_nonneg (hy0 _ _) hd.le
        · exact le_rfl
      simp only [hBb, ↓reduceIte]; exact hsub_ub.trans (le_mul_of_one_le_right (by positivity)
        (by linarith))
    · have hBg : B ∈ P_good := hPgood_mem B hBp hBb
      by_cases hBv : B ∈ v_out (U i)
      · simp only [hBb, hBv, hBg, ↓reduceIte, ↓reduceDIte]
        have := hy0 i (e.symm ⟨B, hBg⟩)
        exact hsub_ub.trans (le_mul_of_one_le_right (by positivity) (by linarith))
      · simp only [hBb, hBv, hBg, ↓reduceIte, ↓reduceDIte]
        set j := e.symm ⟨B, hBg⟩
        have hUj_eq : U j = B :=
          (hUdef j).trans (congrArg Subtype.val (e.apply_symm_apply ⟨B, hBg⟩))
        have hnotv : i ≠ j ∧ D.IsDirUniform ε₀ (U i) (U j) := by
          have h1 : ¬ (U i = U j ∨ ¬ D.IsDirUniform ε₀ (U i) (U j)) := fun h ↦
            hBv (hUj_eq ▸ (hvspec (U i) (U j)).mpr ⟨hUj_eq ▸ hBp, h⟩)
          exact ⟨fun hij ↦ h1 (.inl (congrArg U hij)), not_not.mp (not_or.mp h1).2⟩
        by_cases hd_ge : d ≤ D.dirPairDensity (U i) (U j)
        · have hUj_pos : (0 : ℝ) < (#(U j) : ℝ) := by exact_mod_cast lt_of_lt_of_le hm1 (hUcard j)
          have harc_eq : (D.arcCountBetween (U i) B : ℝ) =
              y i j * (#(U i) : ℝ) * (#(U j) : ℝ) := by
            rw [← hUj_eq, hy_eq i j hnotv.1 hnotv.2 hd_ge, dirPairDensity_def, mul_assoc,
              div_mul_cancel₀ _ (mul_pos hUi_pos hUj_pos).ne']
          have := mul_le_mul_of_nonneg_left (hUj_eq ▸ hB_ub)
            (mul_nonneg (hy0 i j) (Nat.cast_nonneg #(U i)))
          have : 0 ≤ (#(U i) : ℝ) * ((m : ℝ) + 1) * d := by positivity
          linarith
        · have harc := arcCountBetween_le_of_dirPairDensity_lt D (U i) (U j) (not_le.mp hd_ge)
          rw [hUj_eq] at harc
          have := mul_le_mul_of_nonneg_left hB_ub (mul_nonneg hd.le (Nat.cast_nonneg #(U i)))
          have : 0 ≤ (#(U i) : ℝ) * ((m : ℝ) + 1) * y i j :=
            mul_nonneg (by positivity) (hy0 i j)
          linarith
  have hsum_P : ∑ B ∈ P.parts, (D.arcCountBetween (U i) B : ℝ) ≤ (#(U i) : ℝ) * ((m : ℝ) + 1) *
      ((#B_bad : ℝ) + (#(v_out (U i)) : ℝ) + ∑ j : Fin k, y i j + d * (k : ℝ)) := by
    have hs1 : ∑ B ∈ P.parts, (if B ∈ B_bad then (1 : ℝ) else 0) = (#B_bad : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
        inter_eq_right.mpr hBsub]
    have hs2 : ∑ B ∈ P.parts, (if B ∈ v_out (U i) then (1 : ℝ) else 0) =
        (#(v_out (U i)) : ℝ) := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_mem_eq_inter,
        inter_eq_right.mpr (hvsub _)]
    have hs3 : ∑ B ∈ P.parts, (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0) =
        ∑ j : Fin k, y i j + d * (k : ℝ) := by
      rw [← Finset.sum_sdiff hPgood_sub]
      have hzero : ∑ B ∈ P.parts \ P_good,
          (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0) = 0 :=
        Finset.sum_eq_zero fun B hB ↦ by simp [(Finset.mem_sdiff.mp hB).2]
      have hbij : ∑ B ∈ P_good, (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0) =
          ∑ j : Fin k, (y i j + d) :=
        Finset.sum_bij (fun B hB ↦ e.symm ⟨B, hB⟩) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val (e.symm.injective h))
          (fun j _ ↦ ⟨(e j).val, (e j).property, by simp⟩)
          (fun _ hB ↦ by simp [hB])
      rw [hzero, zero_add, hbij, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_comm (k : ℝ) d]
    calc ∑ B ∈ P.parts, (D.arcCountBetween (U i) B : ℝ)
        ≤ ∑ B ∈ P.parts, (#(U i) : ℝ) * ((m : ℝ) + 1) *
            ((if B ∈ B_bad then (1 : ℝ) else 0) + (if B ∈ v_out (U i) then 1 else 0) +
              (if hBg : B ∈ P_good then y i (e.symm ⟨B, hBg⟩) + d else 0)) := sum_le_sum hB_pt
      _ = (#(U i) : ℝ) * ((m : ℝ) + 1) * _ := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, hs1, hs2, hs3]; ring
  have hlow : (#(U i) : ℝ) * (α * (n : ℝ)) ≤ ∑ B ∈ P.parts, (D.arcCountBetween (U i) B : ℝ) := by
    have h1 : (#(U i) : ℝ) * (α * (n : ℝ)) ≤ ∑ u ∈ U i, (D.outDegree u : ℝ) :=
      (by rw [sum_const, nsmul_eq_mul] :
        (#(U i) : ℝ) * (α * (n : ℝ)) = ∑ _u ∈ U i, (α * (n : ℝ))).trans_le
        (sum_le_sum fun u _ ↦ hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le u)))
    have h2 : ∑ B ∈ P.parts, (D.arcCountBetween (U i) B : ℝ) = ∑ u ∈ U i, (D.outDegree u : ℝ) := by
      exact_mod_cast sum_parts_arcCountBetween_local D P (U i)
    linarith
  have hdiv_um : α * (n : ℝ) / ((m : ℝ) + 1) ≤
      (#B_bad : ℝ) + (#(v_out (U i)) : ℝ) + d * (k : ℝ) + ∑ j : Fin k, y i j := by
    have hmul : (#(U i) : ℝ) * (α * (n : ℝ)) ≤ (#(U i) : ℝ) * (((m : ℝ) + 1) *
        ((#B_bad : ℝ) + (#(v_out (U i)) : ℝ) + d * (k : ℝ) + ∑ j : Fin k, y i j)) := by
      calc (#(U i) : ℝ) * (α * (n : ℝ)) ≤ _ := hlow.trans hsum_P
        _ = _ := by ring
    rw [div_le_iff₀ hm1_pos]; linarith [le_of_mul_le_mul_left hmul hUi_pos]
  have hkm_le_n : (k : ℝ) * (m : ℝ) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg _)).trans htm
  have hm_ratio : (1 - ε / 8) * (k : ℝ) ≤ (k : ℝ) * (m : ℝ) / ((m : ℝ) + 1) := by
    have h2 : (1 - ε / 8) * ((m : ℝ) + 1) ≤ (m : ℝ) := by
      have := (div_le_iff₀ hε).mp hm8; linarith
    rw [le_div_iff₀ hm1_pos]
    calc (1 - ε / 8) * (k : ℝ) * ((m : ℝ) + 1) = (k : ℝ) * ((1 - ε / 8) * ((m : ℝ) + 1)) := by ring
      _ ≤ (k : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hα_km : α * ((1 - ε / 8) * (k : ℝ)) ≤ α * (n : ℝ) / ((m : ℝ) + 1) :=
    (mul_le_mul_of_nonneg_left hm_ratio hα.le).trans
      (by rw [show α * ((k : ℝ) * (m : ℝ) / ((m : ℝ) + 1)) =
            α * ((k : ℝ) * (m : ℝ)) / ((m : ℝ) + 1) by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hkm_le_n hα.le) hm1_pos.le)
  have herr_bd : (#B_bad : ℝ) + (#(v_out (U i)) : ℝ) + d * (k : ℝ) ≤ (ε / 3) * (k : ℝ) := by
    linarith [hnot_bad i, hB_bad_ub]
  have h1 : α * (ε / 8) * (k : ℝ) ≤ 1 * (ε / 8) * (k : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hα1 (by positivity)) (Nat.cast_nonneg _)
  have h2 : (1 : ℝ) ≤ (13 / 24 : ℝ) * (ε * (k : ℝ)) := by linarith
  have h_alg : α * ((1 - ε / 8) * (k : ℝ)) = α * (k : ℝ) - α * (ε / 8) * (k : ℝ) := by ring
  have h_alg2 : (13 / 24 : ℝ) * (ε * (k : ℝ)) =
      ε * (k : ℝ) - 1 * (ε / 8) * (k : ℝ) - (ε / 3) * (k : ℝ) := by ring
  linarith

/-- **Oriented regular reduced digraph via Hall's Marriage Theorem**: given parameters
`ε₀, d, α, ε > 0` satisfying `ε < α`, `2 * √ε₀ + d ≤ ε / 4`, and `ε₀ ≤ 1 / 16`, there exist
`T_max ≥ 1` and `N₀ ≥ 1` such that every finite oriented digraph `D` on at least `N₀` vertices
with `D.minOutDegree ≥ α * |V|` admits `k` (`1 ≤ k ≤ T_max`), `m ≥ 1`, pairwise-disjoint clusters
`U : Fin k → Finset V` of size `≥ m` with `|V| ≤ 2 * T_max * m`, and an oriented reduced
digraph `R : Digraph (Fin k)` with `R.minOutDegree ≥ (α - ε) * k` whose arcs `(i, j)` correspond
to directed `ε₀`-regular pairs `(U i, U j)` of density at least `d`. -/
theorem exists_oriented_regular_reduced_of_minOutDegree.{u}
    {ε₀ d α ε : ℝ} (hε₀ : 0 < ε₀) (hd : 0 < d) (hα : 0 < α) (hε : 0 < ε)
    (hεα : ε < α) (hsum : 2 * Real.sqrt ε₀ + d ≤ ε / 4) (hε₀_le : ε₀ ≤ 1 / 16) :
    ∃ (T_max N₀ : ℕ), 0 < T_max ∧ 1 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsOriented → N₀ ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ (k m : ℕ) (U : Fin k → Finset V) (R : Digraph (Fin k)),
          1 ≤ k ∧ k ≤ T_max ∧ 1 ≤ m ∧
          (∀ i j : Fin k, i ≠ j → Disjoint (U i) (U j)) ∧ (∀ i : Fin k, m ≤ #(U i)) ∧
          ((Fintype.card V : ℝ) ≤ 2 * (T_max : ℝ) * (m : ℝ)) ∧ R.IsOriented ∧
          (α - ε) * (k : ℝ) ≤ (R.minOutDegree : ℝ) ∧
          ∀ i j : Fin k, R.Adj i j →
            D.IsDirUniform ε₀ (U i) (U j) ∧ d ≤ D.dirPairDensity (U i) (U j) := by
  let t₀ : ℕ := max 7 (max ⌈4 / (ε₀ / 4)⌉₊ (max ⌈200 / (ε₀ / 4) ^ 5⌉₊ ⌈8 / ε⌉₊))
  let T_max : ℕ := stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊ + 1] t₀; let m_min : ℕ := ⌈8 / ε⌉₊
  let N₀ : ℕ := max (stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊] t₀ *
    16 ^ stepBound^[⌊12 / (ε₀ / 4) ^ 5⌋₊] t₀) (T_max * m_min)
  have ht7 : 7 ≤ t₀ := le_max_left _ _
  have hT_pos : 0 < T_max :=
    lt_of_lt_of_le (by omega) (ht7.trans (stepBound_iterate_mono_local (Nat.zero_le _) _))
  have hm_min_pos : 1 ≤ m_min := Nat.ceil_pos.mpr (by positivity)
  have hN₀_pos : 1 ≤ N₀ := le_trans (Nat.mul_pos hT_pos hm_min_pos) (le_max_right _ _)
  refine ⟨T_max, N₀, hT_pos, hN₀_pos, fun {V} _ D hD hV hdeg ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : 0 < n := lt_of_lt_of_le hN₀_pos hV
  have hn_ne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
  have ht_eps : 4 / (ε₀ / 4) ≤ (t₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) (le_max_right _ _)))
  have ht200 : 200 / (ε₀ / 4) ^ 5 ≤ (t₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have ht8 : 8 / ε ≤ (t₀ : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨P, hPeq, ht₀_le, ht_ub, bad, _, hbad_mem, hbad_card⟩ :=
    directed_szemeredi_regularity_uniform D hε₀ (by linarith) ht7 ht_eps ht200
      ((le_max_left _ _).trans hV)
  set t : ℕ := #P.parts; set m : ℕ := n / t
  have ht_pos_n : 0 < t := lt_of_lt_of_le (by omega) ht₀_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht_pos_n
  have hm_min_le : m_min ≤ m := (Nat.le_div_iff_mul_le ht_pos_n).mpr
    (by rw [mul_comm]; exact (Nat.mul_le_mul_right m_min ht_ub).trans ((le_max_right _ _).trans hV))
  have hm1 : 1 ≤ m := hm_min_pos.trans hm_min_le
  have hPcard : ∀ W ∈ P.parts, m ≤ #W ∧ #W ≤ m + 1 := fun W hW ↦
    ⟨by simpa [card_univ] using hPeq.average_le_card_part hW,
     by simpa [card_univ] using hPeq.card_part_le_average_add_one hW⟩
  have hn_le_2Tm : (n : ℝ) ≤ 2 * (T_max : ℝ) * (m : ℝ) := by
    have h1 : n < t * m + t := by
      have := Nat.div_add_mod n t; have := Nat.mod_lt n ht_pos_n
      change t * m + n % t = n at *; omega
    have h2 : t * m + t ≤ 2 * T_max * m :=
      calc t * m + t ≤ t * m + t * m := Nat.add_le_add_left (Nat.le_mul_of_pos_right t hm1) _
        _ = 2 * t * m := by ring
        _ ≤ 2 * T_max * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left 2 ht_ub)
    exact_mod_cast (le_of_lt h1).trans h2
  let v_out : Finset V → Finset (Finset V) := fun A ↦
    P.parts.filter fun B ↦ A = B ∨ ¬ D.IsDirUniform ε₀ A B
  let B_bad : Finset (Finset V) :=
    P.parts.filter fun A ↦ Real.sqrt ε₀ * (t : ℝ) < (#(v_out A) : ℝ)
  have hB_bad_le : (#B_bad : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := by
    set BP := (P.parts ×ˢ P.parts).filter fun p ↦ p.1 = p.2 ∨ ¬ D.IsDirUniform ε₀ p.1 p.2
    have hsum_bad : ∑ A ∈ P.parts, (#(v_out A) : ℝ) ≤ ε₀ * (t : ℝ) ^ 2 := by
      have h1 : ∑ A ∈ P.parts, #(v_out A) = #BP := by
        simp only [v_out, BP, card_filter, sum_product]
      rw [← Nat.cast_sum, h1]
      exact (Nat.cast_le.mpr (card_le_card fun p hp ↦
        let ⟨hpP, hc⟩ := mem_filter.mp hp; let ⟨h1, h2⟩ := mem_product.mp hpP
        hbad_mem _ h1 _ h2 hc)).trans hbad_card
    have hmul : (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ)) ≤ ε₀ * (t : ℝ) ^ 2 :=
      calc (#B_bad : ℝ) * (Real.sqrt ε₀ * (t : ℝ))
          = ∑ _A ∈ B_bad, (Real.sqrt ε₀ * (t : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ A ∈ B_bad, (#(v_out A) : ℝ) := sum_le_sum fun A hA ↦ (mem_filter.mp hA).2.le
        _ ≤ ∑ A ∈ P.parts, (#(v_out A) : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by positivity)
        _ ≤ ε₀ * (t : ℝ) ^ 2 := hsum_bad
    have hrhs : ε₀ * (t : ℝ) ^ 2 = (Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := by
      have hsq := Real.mul_self_sqrt hε₀.le
      calc ε₀ * (t : ℝ) ^ 2 = (Real.sqrt ε₀ * Real.sqrt ε₀) * (t : ℝ) ^ 2 := by rw [hsq]
        _ = (Real.sqrt ε₀ * (t : ℝ)) * (Real.sqrt ε₀ * (t : ℝ)) := by ring
    exact le_of_mul_le_mul_right (hrhs ▸ hmul) (mul_pos (Real.sqrt_pos.mpr hε₀) ht_pos)
  let P_good : Finset (Finset V) := P.parts \ B_bad
  have hPgood_card : #P_good + #B_bad = t := by
    have hsd := card_sdiff_add_card_inter P.parts B_bad
    rwa [inter_eq_right.mpr (filter_subset _ _)] at hsd
  set k : ℕ := #P_good
  have hsqrt_quarter : Real.sqrt ε₀ ≤ 1 / 4 := by
    have h1 := Real.sqrt_le_sqrt hε₀_le
    rwa [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h1
  have hk_ge_34 : (3 / 4 : ℝ) * (t : ℝ) ≤ (k : ℝ) := by
    have hcast : (k : ℝ) + (#B_bad : ℝ) = (t : ℝ) := by exact_mod_cast hPgood_card
    have hbt : (#B_bad : ℝ) ≤ (1 / 4 : ℝ) * (t : ℝ) :=
      hB_bad_le.trans (mul_le_mul_of_nonneg_right hsqrt_quarter ht_pos.le)
    linarith
  have hk1 : 1 ≤ k := by
    have : (7 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht7.trans ht₀_le
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have hkt_le : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
  let e : Fin k ≃ P_good :=
    (finCongr (Fintype.card_coe P_good).symm).trans (Fintype.equivFin P_good).symm
  let U : Fin k → Finset V := fun i ↦ (e i).val
  let y : Fin k → Fin k → ℝ := fun i j ↦
    if i ≠ j ∧ D.IsDirUniform ε₀ (U i) (U j) ∧ d ≤ D.dirPairDensity (U i) (U j)
    then D.dirPairDensity (U i) (U j) else 0
  have hy0 : ∀ i j, 0 ≤ y i j := fun i j ↦ by
    dsimp only [y]; split_ifs with h; exacts [hd.le.trans h.2.2, le_rfl]
  have hy_diag : ∀ i, y i i = 0 := fun i ↦ by dsimp only [y]; simp
  have hy_symm : ∀ i j, y i j + y j i ≤ 1 := fun i j ↦ by
    have hle : ∀ a b, y a b ≤ D.dirPairDensity (U a) (U b) := fun a b ↦ by
      dsimp only [y]; split_ifs; exacts [le_rfl, by rw [dirPairDensity_def]; positivity]
    exact (add_le_add (hle i j) (hle j i)).trans (dirPairDensity_add_symm_le_one hD (U i) (U j))
  have hα_le_1 : α ≤ 1 := by
    obtain ⟨v₀⟩ := hn_ne
    have hmin_le : (D.minOutDegree : ℝ) ≤ (n : ℝ) := by
      have : D.outDegree v₀ ≤ n := by
        rw [D.outDegree_eq_card_filter]; exact (card_filter_le _ _).trans_eq (card_univ.trans rfl)
      exact_mod_cast (D.minOutDegree_le v₀).trans this
    exact le_of_mul_le_mul_right (by linarith : α * (n : ℝ) ≤ 1 * (n : ℝ)) (Nat.cast_pos.mpr hn_pos)
  let q : ℕ := ⌈(α - ε) * (k : ℝ)⌉₊
  have hB_bad_ub : (#B_bad : ℝ) + Real.sqrt ε₀ * (t : ℝ) + d * (k : ℝ) ≤ (ε / 3) * (k : ℝ) := by
    have h1 : (#B_bad : ℝ) + Real.sqrt ε₀ * (t : ℝ) + d * (k : ℝ) ≤
        (2 * Real.sqrt ε₀ + d) * (t : ℝ) := by
      have := mul_le_mul_of_nonneg_left hkt_le hd.le; linarith
    have h2 : (2 * Real.sqrt ε₀ + d) * (t : ℝ) ≤ (ε / 4) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hsum ht_pos.le
    have htk : (t : ℝ) ≤ (4 / 3 : ℝ) * (k : ℝ) := by linarith
    exact h1.trans (h2.trans ((mul_le_mul_of_nonneg_left htk (by positivity)).trans_eq (by ring)))
  have h_eps_k : (1 : ℝ) ≤ (ε / 6) * (k : ℝ) := by
    have htk_ge : (3 / 4 : ℝ) * (8 / ε) ≤ (k : ℝ) :=
      (mul_le_mul_of_nonneg_left (ht8.trans (Nat.cast_le.mpr ht₀_le)) (by norm_num)).trans hk_ge_34
    rw [show (3 / 4 : ℝ) * (8 / ε) = 6 / ε by ring] at htk_ge
    have := (div_le_iff₀ hε).mp htk_ge; linarith
  have hy_row : ∀ i : Fin k, (q : ℝ) ≤ ∑ j : Fin k, y i j := fun i ↦ by
    have hq_lt : (q : ℝ) < (α - ε) * (k : ℝ) + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg (sub_nonneg.mpr hεα.le) (Nat.cast_nonneg _))
    have hnot_bad : ∀ j, (#(v_out (U j)) : ℝ) ≤ Real.sqrt ε₀ * (t : ℝ) := fun j ↦
      not_lt.mp fun h ↦ (mem_sdiff.mp (e j).property).2 (mem_filter.mpr ⟨sdiff_subset
          (e j).property, h⟩)
    exact hq_lt.le.trans (regular_reduced_row_sum_ge D P B_bad P_good v_out k m e U y hd hα hε
      hα_le_1 hm1 sdiff_subset (fun B hBp hBb ↦ mem_sdiff.mpr ⟨hBp, hBb⟩) (filter_subset _ _)
      (fun _ ↦ filter_subset _ _) (fun _ _ ↦ mem_filter) (fun _ ↦ rfl) hy0
      (fun i j hne hu hd' ↦ by
        dsimp only [y]; split_ifs with hc <;> [rfl; exact absurd ⟨hne, hu, hd'⟩ hc])
      hPcard (by exact_mod_cast Nat.mul_div_le n t) hdeg hB_bad_ub hnot_bad hkt_le
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm_min_le)) h_eps_k i)
  obtain ⟨R, hR_or, hR_deg, hR_pos⟩ := hall_orient_reduced_digraph y hy0 hy_diag hy_symm hy_row
  have hfin_ne : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  refine ⟨k, m, U, R, hk1, (card_le_card sdiff_subset).trans ht_ub, hm1,
    fun i j hij ↦ P.disjoint (sdiff_subset (e i).property) (sdiff_subset (e j).property)
      (Subtype.coe_ne_coe.mpr (e.injective.ne hij)),
    fun i ↦ (hPcard (U i) (sdiff_subset (e i).property)).1, hn_le_2Tm, hR_or,
    R.real_le_minOutDegree_iff.mpr fun i ↦ (Nat.le_ceil _).trans (Nat.cast_le.mpr (hR_deg i)),
    fun i j hij ↦ by
      have hpos := hR_pos i j hij; dsimp only [y] at hpos; split_ifs at hpos with h
      exacts [h.2, (lt_irrefl _ hpos).elim]⟩

end OrientedReduced

/-! ### Section 2: Directed `ℓ`-Cycle Counting along Regular Blowup Chains -/

section CycleCounting

private lemma fin_one_val_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) [NeZero ℓ] : (1 : Fin ℓ).val = 1 := by
  change 1 % ℓ = 1; exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_eq_mk {ℓ : ℕ} (hℓ : 2 ≤ ℓ) [NeZero ℓ] (i : Fin ℓ) :
    i + 1 = ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (by omega)⟩ := by
  ext; change (i.val + (1 : Fin ℓ).val) % ℓ = (i.val + 1) % ℓ
  rw [fin_one_val_of_two_le hℓ]

private lemma fin_add_one_ne_self {ℓ : ℕ} (hℓ : 2 ≤ ℓ) [NeZero ℓ] (i : Fin ℓ) : i + 1 ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [fin_add_one_eq_mk hℓ] at hv
  change (i.val + 1) % ℓ = i.val at hv; have hi := i.isLt
  by_cases hwrap : i.val + 1 = ℓ
  · rw [hwrap, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma fin_add_two_ne_self {ℓ : ℕ} (hℓ : 3 ≤ ℓ) [NeZero ℓ] (i : Fin ℓ) :
    i + 1 + 1 ≠ i := by
  intro h; have hv := congrArg Fin.val h
  rw [fin_add_one_eq_mk (by omega), fin_add_one_eq_mk (by omega)] at hv
  change ((i.val + 1) % ℓ + 1) % ℓ = i.val at hv; rw [Nat.mod_add_mod] at hv; have hi := i.isLt
  by_cases hwrap : i.val + 1 + 1 < ℓ
  · rw [Nat.mod_eq_of_lt hwrap] at hv; omega
  · have hle : ℓ ≤ i.val + 1 + 1 := by omega
    have hlt : i.val + 1 + 1 - ℓ < ℓ := by omega
    rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hlt] at hv; omega

private lemma cycleGraph_adj_iff_of_three_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) [NeZero ℓ] (i j : Fin ℓ) :
    (SimpleGraph.cycleGraph ℓ).Adj i j ↔ j = i + 1 ∨ i = j + 1 := by
  rw [SimpleGraph.cycleGraph_adj']
  have h1 : ∀ a b : Fin ℓ, (b - a).val = 1 ↔ b = a + 1 := fun a b ↦ by
    rw [← fin_one_val_of_two_le (ℓ := ℓ) (by omega), ← Fin.ext_iff, sub_eq_iff_eq_add]
    exact ⟨fun h ↦ h.trans (add_comm 1 a), fun h ↦ h.trans (add_comm a 1)⟩
  rw [h1 i j, h1 j i, or_comm]

private lemma card_edgeFinset_cycleGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    #(SimpleGraph.cycleGraph ℓ).edgeFinset = ℓ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  have hsum := (SimpleGraph.cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (m + 3), (SimpleGraph.cycleGraph (m + 3)).degree v = (m + 3) * 2 := by
    rw [Finset.sum_congr rfl fun v _ ↦ SimpleGraph.cycleGraph_degree_three_le,
      Finset.sum_const, Finset.card_fin, smul_eq_mul]
  omega

private lemma density_eq_of_adj_iff {V : Type*} (D : Digraph V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B A' B' : Finset V} (h1 : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v ↔ D.Adj u v)
    (hA' : A' ⊆ A) (hB' : B' ⊆ B) : (G.edgeDensity A' B' : ℝ) = D.dirPairDensity A' B' := by
  classical
  have hc : D.arcCountBetween A' B' = #(G.interedges A' B') := by
    rw [arcCountBetween_eq_card_filter]; congr 1; ext ⟨u, v⟩
    simp only [mem_filter, mem_product, SimpleGraph.mem_interedges_iff]
    exact ⟨fun ⟨⟨hu, hv⟩, hadj⟩ ↦ ⟨hu, hv, (h1 u (hA' hu) v (hB' hv)).mpr hadj⟩,
      fun ⟨hu, hv, hadj⟩ ↦ ⟨⟨hu, hv⟩, (h1 u (hA' hu) v (hB' hv)).mp hadj⟩⟩
  rw [dirPairDensity_def, hc]; simp only [SimpleGraph.edgeDensity, Rel.edgeDensity]; push_cast; rfl

private lemma isUniform_of_isDirUniform_adj_iff {V : Type*} (D : Digraph V) (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} {A B : Finset V}
    (h1 : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v ↔ D.Adj u v) (hD : D.IsDirUniform ε A B) :
    G.IsUniform ε A B := fun A' hA' B' hB' ha hb ↦ by
  rw [density_eq_of_adj_iff D G h1 hA' hB', density_eq_of_adj_iff D G h1 Subset.rfl Subset.rfl]
  exact hD hA' hB' ha hb

/-- **Directed `ℓ`-cycle counting along regular blowup chains**: given `ℓ ≥ 3`, `d > 0`, and
pairwise-disjoint vertex clusters `W : Fin ℓ → Finset V` such that each `(W i, W ((i + 1) % ℓ))`
is directed `ε₀`-regular of density at least `d` in `D`, the finset `S` of tuples in `∏ i, W i`
forming a directed `ℓ`-cycle has cardinality at least `(d ^ ℓ - ℓ * ε₀) * ∏ i, |W i|`. -/
theorem card_directedCycleTuples_of_isDirUniform {V : Type*} (D : Digraph V) [DecidableRel D.Adj]
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε₀ d : ℝ} (hd : 0 < d) (W : Fin ℓ → Finset V)
    (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hW_reg : ∀ i : Fin ℓ,
      D.IsDirUniform ε₀ (W i) (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
      d ≤ D.dirPairDensity (W i)
        (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    (d ^ ℓ - (ℓ : ℝ) * ε₀) * ∏ i : Fin ℓ, (#(W i) : ℝ) ≤
      (#((Fintype.piFinset W).filter fun x ↦ ∀ i : Fin ℓ,
        D.Adj (x i) (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) : ℝ) := by
  classical
  let _ : NeZero ℓ := ⟨by omega⟩
  have hW_reg' : ∀ i : Fin ℓ,
      D.IsDirUniform ε₀ (W i) (W (i + 1)) ∧ d ≤ D.dirPairDensity (W i) (W (i + 1)) := fun i ↦ by
    rw [fin_add_one_eq_mk (by omega)]; exact hW_reg i
  let G_undir : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ i : Fin ℓ,
        (u ∈ W i ∧ v ∈ W (i + 1) ∧ D.Adj u v) ∨ (v ∈ W i ∧ u ∈ W (i + 1) ∧ D.Adj v u)
      symm := ⟨fun _ _ ⟨i, h⟩ ↦ ⟨i, h.symm⟩⟩
      loopless := ⟨fun u ⟨i, h⟩ ↦ by
        have hdisj := hW_disj (fin_add_one_ne_self (by omega) i).symm
        rcases h with ⟨hu₁, hu₂, -⟩ | ⟨hu₁, hu₂, -⟩ <;> exact disjoint_left.mp hdisj hu₁ hu₂⟩ }
  have hbridge : ∀ i : Fin ℓ, ∀ u ∈ W i, ∀ v ∈ W (i + 1), G_undir.Adj u v ↔ D.Adj u v := by
    intro i u hu v hv; refine ⟨?_, fun hadj ↦ ⟨i, .inl ⟨hu, hv, hadj⟩⟩⟩
    rintro ⟨j, ⟨_, _, hadj⟩ | ⟨hvj, huj, _⟩⟩
    · exact hadj
    · have hij : j + 1 = i := by_contra fun hne ↦ disjoint_left.mp (hW_disj hne) huj hu
      have hji : i + 1 = j := by_contra fun hne ↦ disjoint_left.mp (hW_disj hne) hv hvj
      exact (fin_add_two_ne_self hℓ j (by rw [hij, hji])).elim
  have hG_reg : ∀ i j : Fin ℓ, (SimpleGraph.cycleGraph ℓ).Adj i j →
      G_undir.IsUniform ε₀ (W i) (W j) := fun i j hadj ↦ by
    rcases (cycleGraph_adj_iff_of_three_le hℓ i j).mp hadj with rfl | rfl
    · exact isUniform_of_isDirUniform_adj_iff D G_undir (hbridge i) (hW_reg' i).1
    · exact (isUniform_of_isDirUniform_adj_iff D G_undir (hbridge j) (hW_reg' j).1).symm
  have hG_dens : ∀ e ∈ (SimpleGraph.cycleGraph ℓ).edgeFinset, d ≤ G_undir.pairEdgeDensity W e := by
    intro e he; induction e using Sym2.ind with | _ i j =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    rcases (cycleGraph_adj_iff_of_three_le hℓ i j).mp he with rfl | rfl
    · rw [SimpleGraph.pairEdgeDensity_mk,
        density_eq_of_adj_iff D G_undir (hbridge i) Subset.rfl Subset.rfl]
      exact (hW_reg' i).2
    · rw [Sym2.eq_swap, SimpleGraph.pairEdgeDensity_mk,
        density_eq_of_adj_iff D G_undir (hbridge j) Subset.rfl Subset.rfl]
      exact (hW_reg' j).2
  have hcount_eq : (SimpleGraph.cycleGraph ℓ).partiteCopyCount G_undir W =
      #((Fintype.piFinset W).filter fun x ↦ ∀ i : Fin ℓ,
        D.Adj (x i) (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
    rw [SimpleGraph.partiteCopyCount_def]; congr 1; ext x
    rw [SimpleGraph.mem_partiteCopies, mem_filter, Fintype.mem_piFinset]
    refine and_congr_right fun hx ↦ ⟨fun hG i ↦ ?_, fun hD i j hadj ↦ ?_⟩
    · rw [← fin_add_one_eq_mk (by omega)]
      exact (hbridge i (x i) (hx i) (x (i + 1)) (hx (i + 1))).mp
        (hG i (i + 1) ((cycleGraph_adj_iff_of_three_le hℓ i (i + 1)).mpr (.inl rfl)))
    · rcases (cycleGraph_adj_iff_of_three_le hℓ i j).mp hadj with rfl | rfl
      · exact (hbridge i (x i) (hx i) (x (i + 1)) (hx (i + 1))).mpr
          (by rw [fin_add_one_eq_mk (by omega)]; exact hD i)
      · exact G_undir.adj_symm ((hbridge j (x j) (hx j) (x (j + 1)) (hx (j + 1))).mpr
          (by rw [fin_add_one_eq_mk (by omega)]; exact hD j))
  have hbd := (SimpleGraph.cycleGraph ℓ).abs_partiteCopyCount_sub_le_of_isUniform G_undir W hG_reg
  have hcard_e : #(SimpleGraph.cycleGraph ℓ).edgeFinset = ℓ := card_edgeFinset_cycleGraph hℓ
  have hprod_d : d ^ ℓ ≤ ∏ e ∈ (SimpleGraph.cycleGraph ℓ).edgeFinset, G_undir.pairEdgeDensity W e :=
    (by rw [prod_const, hcard_e] :
      d ^ ℓ = ∏ _e ∈ (SimpleGraph.cycleGraph ℓ).edgeFinset, d).trans_le
      (prod_le_prod₀ (fun _ _ ↦ hd.le) hG_dens)
  have h1 := (abs_le.mp hbd).1; rw [hcount_eq, hcard_e] at h1
  have h2 := mul_le_mul_of_nonneg_left hprod_d
    (prod_nonneg fun _ _ ↦ Nat.cast_nonneg _ : 0 ≤ ∏ i : Fin ℓ, (#(W i) : ℝ))
  linarith

/-- Mapping directed cycle tuples in `∏ i, W i` injectively into `D.IndexedCycle ℓ` yields a
finset of indexed directed `ℓ`-cycles of cardinality at least `(d ^ ℓ - ℓ * ε₀) * ∏ i, |W i|`. -/
theorem exists_finset_indexedCycle_ge_of_isDirUniform {V : Type*} (D : Digraph V)
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {ε₀ d : ℝ} (hd : 0 < d) (W : Fin ℓ → Finset V)
    (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (hW_reg : ∀ i : Fin ℓ,
      D.IsDirUniform ε₀ (W i) (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
      d ≤ D.dirPairDensity (W i)
        (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :
    ∃ S : Finset (D.IndexedCycle ℓ),
      (d ^ ℓ - (ℓ : ℝ) * ε₀) * ∏ i : Fin ℓ, (#(W i) : ℝ) ≤ (#S : ℝ) := by
  classical
  let T := (Fintype.piFinset W).filter fun x ↦ ∀ i : Fin ℓ,
    D.Adj (x i) (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
  have hT := card_directedCycleTuples_of_isDirUniform D hℓ hd W hW_disj hW_reg
  let toCyc : {x : Fin ℓ → V // x ∈ T} → D.IndexedCycle ℓ := fun ⟨x, hx⟩ ↦
    { vertex := x
      injective := fun i j hij ↦ by_contra fun hne ↦
        have hpi := Fintype.mem_piFinset.mp (mem_filter.mp hx).1
        disjoint_left.mp (hW_disj hne) (hpi i) (hij ▸ hpi j)
      adj_step := fun i ↦ (mem_filter.mp hx).2 i }
  refine ⟨T.attach.map ⟨toCyc, fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (congrArg IndexedCycle.vertex h)⟩, ?_⟩
  rw [card_map, card_attach]; exact hT

end CycleCounting

/-! ### Section 3: Aligning Complete Multipartite Hypergraphs to Directed Cycle Blowups -/

section BlowupAlignment

/-- **Aligning `K^{(ℓ)}_{b,…,b}` in a cluster-cycle hypergraph to `directedCycleBlowup ℓ b`**:
if `ℓ ≥ 3`, `1 ≤ b`, `W : Fin ℓ → Finset V` are pairwise disjoint, every edge of an
`ℓ`-uniform hypergraph `H` on `V` is the image of a directed `ℓ`-cycle tuple in `∏ i, W i`, and
`K^{(ℓ)}_{b,…,b}` embeds into `H`, then `D` contains a copy of `directedCycleBlowup ℓ b`. -/
theorem exists_copy_directedCycleBlowup_of_completeMultipartite_embeds
    {V : Type*} [DecidableEq V] (D : Digraph V) {ℓ b : ℕ} (hℓ : 3 ≤ ℓ) (hb : 1 ≤ b)
    (W : Fin ℓ → Finset V) (hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j))
    (H : TauCeti.UniformHypergraph ℓ V)
    (hH : ∀ e ∈ H.edges, ∃ x ∈ Fintype.piFinset W,
      (∀ i : Fin ℓ, D.Adj (x i)
        (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      Finset.univ.image x = e)
    (hemb : (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin ℓ ↦ b)).Embeds H) :
    (directedCycleBlowup ℓ b).ContainsCopy D := by
  let _ : NeZero ℓ := ⟨by omega⟩
  rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff] at hemb
  obtain ⟨f, hf_inj, hf_edges⟩ := hemb
  have hmem_ex : ∀ g : Fin ℓ → Fin b, ∃ x : Fin ℓ → V, (∀ i, x i ∈ W i) ∧
      (∀ i, D.Adj (x i) (x (i + 1))) ∧
      Finset.univ.image x = Finset.univ.image (fun a : Fin ℓ ↦ f ⟨a, g a⟩) := fun g ↦ by
    obtain ⟨x, hx_pi, hx_adj, hx_eq⟩ := hH _ (hf_edges g)
    refine ⟨x, Fintype.mem_piFinset.mp hx_pi, fun i ↦ ?_, hx_eq⟩
    rw [fin_add_one_eq_mk (by omega)]; exact hx_adj i
  have hclus_ex : ∀ (a : Fin ℓ) (y : Fin b), ∃ i : Fin ℓ, f ⟨a, y⟩ ∈ W i := fun a y ↦ by
    obtain ⟨x, hxW, -, hxim⟩ := hmem_ex (fun _ ↦ y)
    have hmem : f ⟨a, y⟩ ∈ Finset.univ.image x := by
      rw [hxim]; exact mem_image_of_mem _ (mem_univ a)
    obtain ⟨i, -, hi⟩ := mem_image.mp hmem; exact ⟨i, hi ▸ hxW i⟩
  choose c hc_mem using hclus_ex
  have hc_inj : ∀ g : Fin ℓ → Fin b, Injective (fun a : Fin ℓ ↦ c a (g a)) := fun g a₁ a₂ heq ↦ by
    obtain ⟨x, hxW, -, hxim⟩ := hmem_ex g
    have hget : ∀ a : Fin ℓ, f ⟨a, g a⟩ = x (c a (g a)) := fun a ↦ by
      have hmem : f ⟨a, g a⟩ ∈ Finset.univ.image x := by
        rw [hxim]; exact mem_image_of_mem _ (mem_univ a)
      obtain ⟨i, -, hi⟩ := mem_image.mp hmem
      have hic : i = c a (g a) := by_contra fun hne ↦
        disjoint_left.mp (hW_disj hne) (hi ▸ hxW i) (hc_mem a (g a))
      rw [← hic, hi]
    exact congrArg Sigma.fst (hf_inj ((hget a₁).trans ((congrArg x heq).trans (hget a₂).symm)))
  let y₀ : Fin b := ⟨0, hb⟩
  have hc_const : ∀ (a : Fin ℓ) (y : Fin b), c a y = c a y₀ := fun a y ↦ by
    let g₁ : Fin ℓ → Fin b := fun a' ↦ if a' = a then y else y₀
    obtain ⟨a', ha'⟩ := Finite.injective_iff_surjective.mp (hc_inj fun _ ↦ y₀) (c a y)
    by_cases haa' : a' = a
    · exact ha'.symm.trans (by rw [haa'])
    · have h1 : c a' (g₁ a') = c a (g₁ a) := by
        change c a' (if a' = a then y else y₀) = c a (if a = a then y else y₀)
        simp only [haa', ↓reduceIte]; exact ha'
      exact (haa' (hc_inj g₁ h1)).elim
  let σ : Fin ℓ ≃ Fin ℓ := Equiv.ofBijective (fun a ↦ c a y₀)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hc_inj (fun _ ↦ y₀), rfl⟩)
  have hf_W : ∀ (a : Fin ℓ) (y : Fin b), f ⟨a, y⟩ ∈ W (σ a) := fun a y ↦ by
    change f ⟨a, y⟩ ∈ W (c a y₀); rw [← hc_const a y]; exact hc_mem a y
  have hadj_step : ∀ (i : Fin ℓ) (y₁ y₂ : Fin b),
      D.Adj (f ⟨σ.symm i, y₁⟩) (f ⟨σ.symm (i + 1), y₂⟩) := fun i y₁ y₂ ↦ by
    have hne : σ.symm i ≠ σ.symm (i + 1) :=
      σ.symm.injective.ne (fin_add_one_ne_self (by omega) i).symm
    let g : Fin ℓ → Fin b := fun a ↦ if a = σ.symm i then y₁ else y₂
    obtain ⟨x, hxW, hx_adj, hxim⟩ := hmem_ex g
    have hxk : ∀ k : Fin ℓ, x k = f ⟨σ.symm k, g (σ.symm k)⟩ := fun k ↦ by
      have hmem : f ⟨σ.symm k, g (σ.symm k)⟩ ∈ Finset.univ.image x := by
        rw [hxim]; exact mem_image_of_mem _ (mem_univ (σ.symm k))
      obtain ⟨j, -, hj⟩ := mem_image.mp hmem
      have hjk : j = k := by_contra fun hne_jk ↦ by
        have hfmem := hf_W (σ.symm k) (g (σ.symm k))
        rw [Equiv.apply_symm_apply] at hfmem
        exact disjoint_left.mp (hW_disj hne_jk) (hxW j) (hj ▸ hfmem)
      subst hjk; exact hj
    have hxi : x i = f ⟨σ.symm i, y₁⟩ := by have h := hxk i; dsimp only [g] at h; simpa using h
    have hxs : x (i + 1) = f ⟨σ.symm (i + 1), y₂⟩ := by
      have h := hxk (i + 1); dsimp only [g] at h; simpa [hne.symm] using h
    rw [← hxi, ← hxs]; exact hx_adj i
  let ψ : Fin ℓ × Fin b → V := fun p ↦ f ⟨σ.symm p.1, p.2⟩
  refine containsCopy_iff.mpr ⟨⟨⟨ψ, fun {p q} hpq ↦ ?_⟩, ?_⟩⟩
  · rw [directedCycleBlowup_adj] at hpq
    have hq1 : q.1 = p.1 + 1 := by rw [fin_add_one_eq_mk (by omega)]; exact Fin.ext hpq.symm
    change D.Adj (f ⟨σ.symm p.1, p.2⟩) (f ⟨σ.symm q.1, q.2⟩); rw [hq1]; exact hadj_step p.1 p.2 q.2
  · rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h
    have hsig := hf_inj h
    have hi : i₁ = i₂ := σ.symm.injective (congrArg Sigma.fst hsig); subst hi
    have hy : y₁ = y₂ := eq_of_heq (Sigma.mk.inj_iff.mp hsig).2; subst hy; rfl

end BlowupAlignment

/-! ### Section 4: Cycle Supersaturation and Polylogarithmic Blowups in Arbitrary Digraphs -/

section MainTheorems

private def biGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ D.Adj u v ∧ D.Adj v u
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma biGraph_adj {V : Type*} (D : Digraph V) (u v : V) :
    (biGraph D).Adj u v ↔ u ≠ v ∧ D.Adj u v ∧ D.Adj v u := .rfl

private lemma bidirectional_or_oriented_core.{u} {V : Type u} [Fintype V]
    (D : Digraph V) (hD : D.IsLoopless) {α ε : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hεα : ε < α) (hn1 : 1 ≤ Fintype.card V)
    (hdeg : α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) :
    (∀ [DecidableRel (biGraph D).Adj],
      (α * ε ^ 2 / 32) * (Fintype.card V : ℝ) ^ 2 ≤ (#(biGraph D).edgeFinset : ℝ)) ∨
    ∃ (V' : Type u) (_ : Fintype V') (D' : Digraph V') (_ : D'.Copy D),
      D'.IsOriented ∧ (3 / 4 : ℝ) * (Fintype.card V : ℝ) ≤ (Fintype.card V' : ℝ) ∧
      (Fintype.card V' : ℝ) ≤ (Fintype.card V : ℝ) ∧
      (α - ε / 2) * (Fintype.card V' : ℝ) ≤ (D'.minOutDegree : ℝ) := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  by_cases hdense : (α * ε ^ 2 / 32) * (n : ℝ) ^ 2 ≤ (#(biGraph D).edgeFinset : ℝ)
  · left; intro inst
    have hinst : inst = Classical.decRel (biGraph D).Adj := Subsingleton.elim _ _
    subst hinst; exact hdense
  · right; push Not at hdense
    let B_hi : Finset V :=
      univ.filter fun v : V ↦ (ε / 4) * (n : ℝ) ≤ ((biGraph D).degree v : ℝ)
    have hB_hi_lt : (#B_hi : ℝ) < (ε / 4) * (n : ℝ) := by
      have hsum_deg : ∑ v : V, ((biGraph D).degree v : ℝ) = 2 * (#(biGraph D).edgeFinset : ℝ) := by
        exact_mod_cast (biGraph D).sum_degrees_eq_twice_card_edges
      have hmul : (#B_hi : ℝ) * ((ε / 4) * (n : ℝ)) <
          ((α * ε / 4) * (n : ℝ)) * ((ε / 4) * (n : ℝ)) :=
        calc (#B_hi : ℝ) * ((ε / 4) * (n : ℝ))
            = ∑ _v ∈ B_hi, ((ε / 4) * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ B_hi, ((biGraph D).degree v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
          _ ≤ ∑ v : V, ((biGraph D).degree v : ℝ) :=
              sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
          _ = 2 * (#(biGraph D).edgeFinset : ℝ) := hsum_deg
          _ < 2 * ((α * ε ^ 2 / 32) * (n : ℝ) ^ 2) := by linarith
          _ = ((α * ε / 4) * (n : ℝ)) * ((ε / 4) * (n : ℝ)) := by ring
      have h1 := lt_of_mul_lt_mul_right hmul (by positivity : (0 : ℝ) ≤ (ε / 4) * (n : ℝ))
      nlinarith [hα0]
    let D_core : D.Subgraph :=
      { verts := {v : V | v ∉ B_hi}
        arcs := {p | p.1 ∉ B_hi ∧ p.2 ∉ B_hi ∧ D.Adj p.1 p.2 ∧ ¬ D.Adj p.2 p.1}
        adj_sub := fun h ↦ h.2.2.1
        head_vert := fun h ↦ h.1
        tail_vert := fun h ↦ h.2.1 }
    let V' := D_core.verts
    have hV'_card_eq : Fintype.card V' = n - #B_hi := by
      change Fintype.card {v : V // v ∉ B_hi} = n - #B_hi
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    have hB_le_n : #B_hi ≤ n := (card_le_univ B_hi).trans_eq card_univ
    have hV'_lb : (3 / 4 : ℝ) * (n : ℝ) ≤ (Fintype.card V' : ℝ) := by
      rw [hV'_card_eq, Nat.cast_sub hB_le_n]; have : ε ≤ 1 := (hεα.trans hα1).le; nlinarith
    have hV'_ub : (Fintype.card V' : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hV'_card_eq ▸ Nat.sub_le n #B_hi
    have hV'_ne : Nonempty V' := Fintype.card_pos_iff.mp (by
      exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (3 / 4 : ℝ) * (n : ℝ)) hV'_lb)
    let D' : Digraph V' := D_core.coe
    have hD'_or : D'.IsOriented := fun _ _ huv hvu ↦ by
      rw [Subgraph.coe_adj] at huv hvu; exact hvu.2.2.2 huv.2.2.1
    have hD'_deg : (α - ε / 2) * (Fintype.card V' : ℝ) ≤ (D'.minOutDegree : ℝ) := by
      rw [D'.real_le_minOutDegree_iff]; intro u
      have hu_out : Finset.univ.filter (D.Adj u.val) ⊆
          B_hi ∪ (biGraph D).neighborFinset u.val ∪
            ((Finset.univ.filter (D'.Adj u)).map ⟨Subtype.val, Subtype.val_injective⟩) := by
        intro w hw; have hadj : D.Adj u.val w := (mem_filter.mp hw).2
        by_cases hwB : w ∈ B_hi
        · exact mem_union_left _ (mem_union_left _ hwB)
        · by_cases hrev : D.Adj w u.val
          · exact mem_union_left _ (mem_union_right _
              (((biGraph D).mem_neighborFinset u.val w).mpr ⟨hD.ne_of_adj hadj, hadj, hrev⟩))
          · refine mem_union_right _ (mem_map.mpr ⟨⟨w, hwB⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩)
            rw [Subgraph.coe_adj]; exact ⟨u.property, hwB, hadj, hrev⟩
      have hcard_le : D.outDegree u.val ≤ #B_hi + (biGraph D).degree u.val + D'.outDegree u := by
        rw [D.outDegree_eq_card_filter, D'.outDegree_eq_card_filter,
          ← (biGraph D).card_neighborFinset_eq_degree]
        calc #(Finset.univ.filter (D.Adj u.val))
            ≤ #(B_hi ∪ (biGraph D).neighborFinset u.val ∪
                ((Finset.univ.filter (D'.Adj u)).map ⟨Subtype.val, Subtype.val_injective⟩)) :=
              card_le_card hu_out
          _ ≤ #B_hi + #((biGraph D).neighborFinset u.val) +
                #((Finset.univ.filter (D'.Adj u)).map ⟨Subtype.val, Subtype.val_injective⟩) :=
              (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
          _ = #B_hi + #((biGraph D).neighborFinset u.val) + #(Finset.univ.filter (D'.Adj u)) := by
              rw [card_map]
      have hcard_real : (D.outDegree u.val : ℝ) ≤
          (#B_hi : ℝ) + ((biGraph D).degree u.val : ℝ) + (D'.outDegree u : ℝ) := by
        exact_mod_cast hcard_le
      have hu_lo : ((biGraph D).degree u.val : ℝ) < (ε / 4) * (n : ℝ) :=
        not_le.mp fun h ↦ u.property (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hD_u : α * (n : ℝ) ≤ (D.outDegree u.val : ℝ) :=
        hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le u.val))
      calc (α - ε / 2) * (Fintype.card V' : ℝ)
          ≤ (α - ε / 2) * (n : ℝ) := mul_le_mul_of_nonneg_left hV'_ub (by linarith)
        _ ≤ (D'.outDegree u : ℝ) := by linarith
    exact ⟨V', inferInstance, D', D_core.toCopy, hD'_or, hV'_lb, hV'_ub, hD'_deg⟩

private lemma oriented_core_cycle_chain.{u} {α ε : ℝ} (hα1 : α < 1) (hε0 : 0 < ε) (hεα : ε < α) :
    ∃ (L T_max N₁ : ℕ) (d ε₀ : ℝ), 3 ≤ L ∧ 0 < T_max ∧ 1 ≤ N₁ ∧ 0 < d ∧
      ∀ {V' : Type u} [Fintype V'] (D' : Digraph V'),
        D'.IsOriented → N₁ ≤ Fintype.card V' →
        (α - ε / 2) * (Fintype.card V' : ℝ) ≤ (D'.minOutDegree : ℝ) →
        ∃ (ℓ : ℕ) (W : Fin ℓ → Finset V'),
          3 ≤ ℓ ∧ ℓ ≤ L ∧ (ℓ : ℝ) < 2 / (α - ε) ∧
          (Pairwise fun i j ↦ Disjoint (W i) (W j)) ∧
          (∀ i : Fin ℓ, D'.IsDirUniform ε₀ (W i)
              (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
            d ≤ D'.dirPairDensity (W i)
              (W ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
          ∀ {c_sz X : ℝ}, 0 ≤ c_sz → c_sz ≤ 1 → 0 ≤ X → c_sz * X ≤ (Fintype.card V' : ℝ) →
            (d ^ L / 2) * (c_sz / (2 * (T_max : ℝ))) ^ L * X ^ ℓ ≤
              (d ^ ℓ - (ℓ : ℝ) * ε₀) * ∏ i : Fin ℓ, (#(W i) : ℝ) := by
  let α' : ℝ := α - ε / 2; let ε' : ℝ := ε / 2; let L : ℕ := ⌈2 / (α - ε)⌉₊
  have hL3 : 3 ≤ L := by
    have h2 : (2 : ℝ) < 2 / (α - ε) := by rw [lt_div_iff₀ (sub_pos.mpr hεα)]; nlinarith
    exact_mod_cast h2.trans_le (Nat.le_ceil _)
  let d : ℝ := min (ε' / 8) (1 / 2)
  have hd0 : 0 < d := lt_min (by positivity) (by norm_num)
  have hd_half : d ≤ 1 / 2 := min_le_right _ _
  let ε₀ : ℝ := min (1 / 16) (min ((ε' / 16) ^ 2) (d ^ L / (2 * (L : ℝ))))
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hε₀0 : 0 < ε₀ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hsum : 2 * Real.sqrt ε₀ + d ≤ ε' / 4 := by
    have hsq1 : ε₀ ≤ (ε' / 16) ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hsq2 : Real.sqrt ε₀ ≤ ε' / 16 :=
      (Real.sqrt_le_sqrt hsq1).trans_eq (Real.sqrt_sq (by positivity))
    have hd_e : d ≤ ε' / 8 := min_le_left _ _
    linarith
  obtain ⟨T_max, N₁, hT_pos, hN₁_pos, hred⟩ :=
    exists_oriented_regular_reduced_of_minOutDegree.{u} (α := α') (ε := ε')
      hε₀0 hd0 (by dsimp [α']; linarith) (by dsimp [ε']; linarith) (by dsimp [α', ε']; linarith)
      hsum (min_le_left _ _)
  refine ⟨L, T_max, N₁, d, ε₀, hL3, hT_pos, hN₁_pos, hd0, fun {V'} _ D' hD'_or hV' hdeg' ↦ ?_⟩
  obtain ⟨k, m, U, R, hk1, _, _, hUdisj, hUcard, hV'_le, hR_or, hR_min, hR_pairs⟩ :=
    hred D' hD'_or hV' hdeg'
  have hk_ne : Nonempty (Fin k) := ⟨⟨0, hk1⟩⟩
  have hR_min' : (α - ε) * (Fintype.card (Fin k) : ℝ) ≤ (R.minOutDegree : ℝ) := by
    simpa [α', ε', show α' - ε' = α - ε by dsimp [α', ε']; ring, Fintype.card_fin] using hR_min
  obtain ⟨ℓ, _, hℓ_lt, ⟨C⟩⟩ :=
    R.exists_indexedCycle_lt_two_div_of_real_le_minOutDegree hR_or.isLoopless (by linarith) hR_min'
  have hℓ3 : 3 ≤ ℓ := by
    by_contra hlt; have h2 : ℓ = 2 := by omega
    subst h2; exact hR_or (C.adj_step 0) (C.adj_step 1)
  have hℓ_le_L : ℓ ≤ L := by exact_mod_cast (hℓ_lt.trans_le (Nat.le_ceil _)).le
  refine ⟨ℓ, fun i ↦ U (C.vertex i), hℓ3, hℓ_le_L, hℓ_lt,
    fun i j hij ↦ hUdisj _ _ (C.injective.ne hij), fun i ↦ hR_pairs _ _ (C.adj_step i), ?_⟩
  intro c_sz X hc0 hc1 hX hscale
  have hd_pow_lb : d ^ L / 2 ≤ d ^ ℓ - (ℓ : ℝ) * ε₀ := by
    have hε₀_bd : ε₀ ≤ d ^ L / (2 * (L : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
    have h1 : (ℓ : ℝ) * ε₀ ≤ (L : ℝ) * (d ^ L / (2 * (L : ℝ))) :=
      mul_le_mul (Nat.cast_le.mpr hℓ_le_L) hε₀_bd hε₀0.le hL_pos.le
    have h2 : (L : ℝ) * (d ^ L / (2 * (L : ℝ))) = d ^ L / 2 := by field_simp [hL_pos.ne']
    have hd_pow : d ^ L ≤ d ^ ℓ := pow_le_pow_of_le_one hd0.le (hd_half.trans (by norm_num)) hℓ_le_L
    linarith
  have hT_r : (0 : ℝ) < (T_max : ℝ) := Nat.cast_pos.mpr hT_pos
  have hc_div_le1 : c_sz / (2 * (T_max : ℝ)) ≤ 1 := by
    have : (1 : ℝ) ≤ (T_max : ℝ) := Nat.one_le_cast.mpr hT_pos
    rw [div_le_one (by positivity)]; linarith
  have hm_lb : (c_sz / (2 * (T_max : ℝ))) * X ≤ (m : ℝ) := by
    rw [show (c_sz / (2 * (T_max : ℝ))) * X = (c_sz * X) / (2 * (T_max : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    linarith
  have hprod_W : (c_sz / (2 * (T_max : ℝ))) ^ L * X ^ ℓ ≤ ∏ i : Fin ℓ, (#(U (C.vertex i)) : ℝ) :=
    calc (c_sz / (2 * (T_max : ℝ))) ^ L * X ^ ℓ
        ≤ (c_sz / (2 * (T_max : ℝ))) ^ ℓ * X ^ ℓ := mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by positivity) hc_div_le1 hℓ_le_L) (pow_nonneg hX ℓ)
      _ = ((c_sz / (2 * (T_max : ℝ))) * X) ^ ℓ := (mul_pow _ _ _).symm
      _ ≤ (m : ℝ) ^ ℓ := pow_le_pow_left₀ (by positivity) hm_lb ℓ
      _ = ∏ _i : Fin ℓ, (m : ℝ) := by simp
      _ ≤ ∏ i : Fin ℓ, (#(U (C.vertex i)) : ℝ) := prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
          fun i _ ↦ Nat.cast_le.mpr (hUcard (C.vertex i))
  calc (d ^ L / 2) * (c_sz / (2 * (T_max : ℝ))) ^ L * X ^ ℓ
      = (d ^ L / 2) * ((c_sz / (2 * (T_max : ℝ))) ^ L * X ^ ℓ) := by ring
    _ ≤ (d ^ ℓ - (ℓ : ℝ) * ε₀) * ∏ i : Fin ℓ, (#(U (C.vertex i)) : ℝ) :=
        mul_le_mul hd_pow_lb hprod_W (by positivity) (by linarith [pow_pos hd0 L])

private lemma exists_polylog_turan_uniform.{u} (L : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ r ∈ Finset.Icc 3 L, ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (H : TauCeti.UniformHypergraph r V),
        N₀ ≤ Fintype.card V → c * (Fintype.card V : ℝ) ^ r ≤ (#H.edges : ℝ) →
        ∃ b : ℕ, 1 ≤ b ∧
          δ * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (b : ℝ) ∧
          (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ b)).Embeds H := by
  have hgen : ∀ I : Finset ℕ, (∀ r ∈ I, 3 ≤ r) →
      ∃ δ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ r ∈ I, ∀ {V : Type u} [Fintype V] [DecidableEq V] (H : TauCeti.UniformHypergraph r V),
          N₀ ≤ Fintype.card V → c * (Fintype.card V : ℝ) ^ r ≤ (#H.edges : ℝ) →
          ∃ b : ℕ, 1 ≤ b ∧
            δ * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((r : ℝ) - 1)) ≤ (b : ℝ) ∧
            (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin r ↦ b)).Embeds H := by
    intro I; induction I using Finset.induction_on with
    | empty => intro _; exact ⟨1, one_pos, 2, le_rfl, fun r hr ↦ absurd hr (notMem_empty r)⟩
    | @insert r I hrI ih =>
      intro h3
      obtain ⟨δ₁, hδ₁, N₁, hN₁, hI⟩ := ih fun s hs ↦ h3 s (mem_insert_of_mem hs)
      obtain ⟨δ₂, hδ₂, N₂, hN₂, hr_thm⟩ :=
        TauCeti.UniformHypergraph.exists_embeds_completeMultipartite_polylog_of_card_edges_ge.{u}
          r (by have := h3 r (mem_insert_self r I); omega) hc
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max N₁ N₂, le_trans hN₁ (le_max_left _ _), ?_⟩
      intro s hs V _ _ H hV hedges
      have hrpow_nn : ∀ {N : ℕ}, 2 ≤ N → N ≤ Fintype.card V →
          0 ≤ (Real.log (Fintype.card V : ℝ)) ^ (1 / ((s : ℝ) - 1)) := fun hN hNV ↦
        Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))) _
      rcases mem_insert.mp hs with rfl | hsI
      · obtain ⟨b, hb1, hblog, hemb⟩ := hr_thm H ((le_max_right _ _).trans hV) hedges
        exact ⟨b, hb1, (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (hrpow_nn hN₂ ((le_max_right _ _).trans hV))).trans hblog, hemb⟩
      · obtain ⟨b, hb1, hblog, hemb⟩ := hI s hsI H ((le_max_left _ _).trans hV) hedges
        exact ⟨b, hb1, (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (hrpow_nn hN₁ ((le_max_left _ _).trans hV))).trans hblog, hemb⟩
  exact hgen (Finset.Icc 3 L) fun r hr ↦ (Finset.mem_Icc.mp hr).1

private lemma biGraph_indexedCycle_two {V : Type*} [Fintype V] (D : Digraph V) {δ_bi : ℝ}
    (hG_edges : ∀ [DecidableRel (biGraph D).Adj],
      δ_bi * (Fintype.card V : ℝ) ^ 2 ≤ (#(biGraph D).edgeFinset : ℝ)) :
    ∃ S : Finset (D.IndexedCycle 2), δ_bi * (Fintype.card V : ℝ) ^ 2 ≤ (#S : ℝ) := by
  classical
  let P_bi := (univ : Finset (V × V)).filter fun p ↦ (biGraph D).Adj p.1 p.2
  have hP_card : 2 * #(biGraph D).edgeFinset = #P_bi := by
    rw [← (biGraph D).sum_degrees_eq_twice_card_edges]
    have hP_sum : #P_bi = ∑ v : V, #((biGraph D).neighborFinset v) := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩)
        (fun p hp ↦ mem_sigma.mpr ⟨mem_univ _,
          ((biGraph D).mem_neighborFinset p.1 p.2).mpr (mem_filter.mp hp).2⟩)
        (fun _ _ _ _ h ↦ Prod.ext (congrArg Sigma.fst h) (eq_of_heq (Sigma.mk.inj_iff.mp h).2))
        (fun q hq ↦ by rcases q with ⟨u, v⟩; exact ⟨(u, v), mem_filter.mpr ⟨mem_univ _,
          ((biGraph D).mem_neighborFinset u v).mp (mem_sigma.mp hq).2⟩, rfl⟩)
    rw [hP_sum]; exact sum_congr rfl fun v _ ↦ (biGraph D).card_neighborFinset_eq_degree v
  let toCyc2 : {p : V × V // p ∈ P_bi} → D.IndexedCycle 2 := fun ⟨p, hp⟩ ↦
    { vertex := fun i ↦ if i.val = 0 then p.1 else p.2
      injective := fun i j hij ↦ by
        have hne := ((biGraph_adj D p.1 p.2).mp (mem_filter.mp hp).2).1
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hne
        · exact absurd hij.symm hne
        · rfl
      adj_step := fun i ↦ by
        have hadj := ((biGraph_adj D p.1 p.2).mp (mem_filter.mp hp).2).2
        fin_cases i; exacts [hadj.1, hadj.2] }
  have htoCyc2_inj : Injective toCyc2 := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Subtype.ext (Prod.ext (congrArg (fun C ↦ C.vertex 0) h) (congrArg (fun C ↦ C.vertex 1) h))
  refine ⟨P_bi.attach.map ⟨toCyc2, htoCyc2_inj⟩, ?_⟩
  rw [card_map, card_attach, ← hP_card, Nat.cast_mul, Nat.cast_ofNat]
  have hG := @hG_edges (Classical.decRel (biGraph D).Adj); linarith

private lemma rpow_log_polylog_lower {n n' ℓ : ℕ} {δ_tur c b_r : ℝ} (hn2 : 2 ≤ n) (hℓ3 : 3 ≤ ℓ)
    (hδ : 0 < δ_tur) (hc : c ≤ δ_tur / 2) (h34 : (3 / 4 : ℝ) * (n : ℝ) ≤ (n' : ℝ))
    (hblog : δ_tur * (Real.log (n' : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) ≤ b_r) :
    c * (Real.log (n : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) ≤ b_r := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogV'_lb : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log (n' : ℝ) := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hsqrt_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity)
        (by nlinarith : (n : ℝ) ≤ ((3 / 4 : ℝ) * (n : ℝ)) ^ 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast ((3 / 4 : ℝ) * (n : ℝ)) 2, ← Real.rpow_mul (by positivity)] at h2
      norm_num at h2; exact h2
    have hlog_le := Real.log_le_log (Real.rpow_pos_of_pos hn_pos _) (hsqrt_le.trans h34)
    rwa [Real.log_rpow hn_pos] at hlog_le
  have hℓ_r3 : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ3
  have hℓ_sub : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hexp_pos : 0 < (1 : ℝ) / ((ℓ : ℝ) - 1) := div_pos one_pos hℓ_sub
  have hexp_le1 : (1 : ℝ) / ((ℓ : ℝ) - 1) ≤ 1 := by rw [div_le_one hℓ_sub]; linarith
  have hhalf_rpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 / ((ℓ : ℝ) - 1)) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hexp_le1
  have hrpow_log := Real.rpow_le_rpow (by positivity) hlogV'_lb hexp_pos.le
  rw [Real.mul_rpow (by norm_num) hlogn_pos.le] at hrpow_log
  calc c * (Real.log (n : ℝ)) ^ (1 / ((ℓ : ℝ) - 1))
      ≤ (δ_tur / 2) * (Real.log (n : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hlogn_pos.le _)
    _ = δ_tur * ((1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ (1 / ((ℓ : ℝ) - 1))) := by ring
    _ ≤ δ_tur * ((1 / 2 : ℝ) ^ (1 / ((ℓ : ℝ) - 1)) * (Real.log (n : ℝ)) ^ (1 / ((ℓ : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hhalf_rpow (Real.rpow_nonneg hlogn_pos.le _)) hδ.le
    _ ≤ δ_tur * (Real.log (n' : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left hrpow_log hδ.le
    _ ≤ b_r := hblog

/-- **Directed cycle supersaturation under linear minimum outdegree**: for `0 < α < 1` and
`0 < ε < α`, there exist `c > 0` and `N₀ ≥ 2` such that every finite loopless digraph `D` on
`n ≥ N₀` vertices with `δ^+(D) ≥ α n` contains at least `c n^ℓ` indexed directed `ℓ`-cycles for
some `ℓ` with `2 ≤ ℓ < 2 / (α - ε)`. -/
theorem exists_card_indexedCycle_ge_mul_pow_of_minOutDegree.{u}
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hεα : ε < α) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → N₀ ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ (ℓ : ℕ) (S : Finset (D.IndexedCycle ℓ)),
          2 ≤ ℓ ∧ (ℓ : ℝ) < 2 / (α - ε) ∧ c * (Fintype.card V : ℝ) ^ ℓ ≤ (#S : ℝ) := by
  obtain ⟨L, T_max, N₁, d, ε₀, hL3, hT_pos, _, hd0, hchain⟩ :=
    oriented_core_cycle_chain.{u} hα1 hε0 hεα
  let c_or : ℝ := (d ^ L / 2) * ((3 / 4 : ℝ) / (2 * (T_max : ℝ))) ^ L
  let δ_bi : ℝ := α * ε ^ 2 / 32
  refine ⟨min δ_bi c_or, lt_min (by positivity) (by positivity), max 2 (2 * N₁), le_max_left _ _,
    fun {V} _ D hD hV hdeg ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V; have hn2 : 2 ≤ n := (le_max_left 2 _).trans hV
  rcases bidirectional_or_oriented_core D hD hα0 hα1 hε0 hεα (by omega) hdeg with
    hG_edges | ⟨V', _, D', φ_copy, hD'_or, hV'_lb, -, hD'_deg⟩
  · have h2_lt : (2 : ℝ) < 2 / (α - ε) := by rw [lt_div_iff₀ (sub_pos.mpr hεα)]; nlinarith
    obtain ⟨S, hS_ge⟩ := biGraph_indexedCycle_two D hG_edges
    exact ⟨2, S, le_rfl, h2_lt,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans hS_ge⟩
  · have hV'_ge_N1 : N₁ ≤ Fintype.card V' := by
      have h2r : (2 : ℝ) * (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right 2 _).trans hV
      exact_mod_cast (by linarith : (N₁ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)).trans hV'_lb
    obtain ⟨ℓ, W, hℓ3, _, hℓ_lt, hW_disj, hW_reg, hscale⟩ :=
      hchain D' hD'_or hV'_ge_N1 hD'_deg
    obtain ⟨S', hS'⟩ := exists_finset_indexedCycle_ge_of_isDirUniform D' hℓ3 hd0 W hW_disj hW_reg
    let liftCyc : D'.IndexedCycle ℓ → D.IndexedCycle ℓ := fun cyc ↦
      ⟨φ_copy ∘ cyc.vertex, φ_copy.injective.comp cyc.injective,
        fun i ↦ φ_copy.map_adj (cyc.adj_step i)⟩
    let S := S'.map ⟨liftCyc, fun _ _ h ↦ by
      ext i; exact φ_copy.injective (congrArg (fun c ↦ c.vertex i) h)⟩
    have hc_le : c_or * (n : ℝ) ^ ℓ ≤ (#S : ℝ) := by
      rw [card_map]
      exact (hscale (by norm_num) (by norm_num) (Nat.cast_nonneg _) hV'_lb).trans hS'
    exact ⟨ℓ, S, by omega, hℓ_lt,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans hc_le⟩

/-- **Polylogarithmic directed cycle blowups under linear minimum outdegree**: for `0 < α < 1`
and `0 < ε < α`, there exist `c > 0` and `N₀ ≥ 2` such that every finite loopless digraph `D` on
`n ≥ N₀` vertices with `δ^+(D) ≥ α n` contains a copy of the directed cycle blowup
`directedCycleBlowup ℓ b` for some `2 ≤ ℓ < 2 / (α - ε)` and
`b ≥ max 1 (c * (log n) ^ (1 / (ℓ - 1)))`. -/
theorem exists_copy_directedCycleBlowup_polylog_of_minOutDegree.{u}
    {α ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hε0 : 0 < ε) (hεα : ε < α) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {V : Type u} [Fintype V] (D : Digraph V),
        D.IsLoopless → N₀ ≤ Fintype.card V → α * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
        ∃ ℓ b : ℕ, 2 ≤ ℓ ∧ (ℓ : ℝ) < 2 / (α - ε) ∧ 1 ≤ b ∧
          c * (Real.log (Fintype.card V : ℝ)) ^ (1 / ((ℓ : ℝ) - 1)) ≤ (b : ℝ) ∧
          (directedCycleBlowup ℓ b).ContainsCopy D := by
  let δ_bi : ℝ := α * ε ^ 2 / 32
  obtain ⟨δ_kst, hδ_kst_pos, N_kst, hkst⟩ :=
    SimpleGraph.exists_large_complete_bipartite_of_dense δ_bi (by positivity)
  obtain ⟨L, T_max, N₁, d, ε₀, hL3, hT_pos, _, hd0, hchain⟩ :=
    oriented_core_cycle_chain.{u} hα1 hε0 hεα
  let c_hyp : ℝ := (d ^ L / 2) * ((1 : ℝ) / (2 * (T_max : ℝ))) ^ L
  obtain ⟨δ_tur, hδ_tur_pos, N₂, _, hturan⟩ :=
    exists_polylog_turan_uniform.{u} L (by positivity : 0 < c_hyp)
  let N_log : ℕ := ⌈max (Real.exp (2 / δ_kst)) ((max 1 (δ_kst / (49 / 100))) ^ 2)⌉₊
  let N₀ : ℕ := max 2 (max N_kst (max N_log (2 * max N₁ N₂)))
  let c : ℝ := min (δ_kst / 2) (δ_tur / 2)
  refine ⟨c, lt_min (by positivity) (by positivity), N₀, le_max_left _ _,
    fun {V} _ D hD hV hdeg ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V; have hn2 : 2 ≤ n := (le_max_left 2 _).trans hV
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rcases bidirectional_or_oriented_core D hD hα0 hα1 hε0 hεα (by omega) hdeg with
    hG_edges | ⟨V', _, D', φ_copy, hD'_or, hV'_lb, _, hD'_deg⟩
  · have h2_lt : (2 : ℝ) < 2 / (α - ε) := by rw [lt_div_iff₀ (sub_pos.mpr hεα)]; nlinarith
    obtain ⟨S, T, hdisj_ST, hS_card, hT_card, hST_adj⟩ := hkst (biGraph D)
      ((le_max_left _ _).trans ((le_max_right 2 _).trans hV)) (@hG_edges (Classical.decRel _))
    have hNlog_cast : max (Real.exp (2 / δ_kst)) ((max 1 (δ_kst / (49 / 100))) ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr
        ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right 2 _).trans hV))))
    have hlog_ge : 2 / δ_kst ≤ Real.log (n : ℝ) := by
      simpa using Real.log_le_log (Real.exp_pos _) ((le_max_left _ _).trans hNlog_cast)
    have hδlog_ge2 : 2 ≤ δ_kst * Real.log (n : ℝ) := by
      have := (div_le_iff₀ hδ_kst_pos).mp hlog_ge; linarith
    have hδlog_le_rpow : δ_kst * Real.log (n : ℝ) ≤ (n : ℝ) ^ (0.99 : ℝ) := by
      have hlog_rpow : (49 / 100 : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (49 / 100 : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (49 / 100 : ℝ))
        rw [Real.log_rpow hn_pos] at h1; linarith
      have hconst_le : δ_kst / (49 / 100) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
        have h1 : (δ_kst / (49 / 100)) ^ 2 ≤ (n : ℝ) :=
          (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2).trans
            ((le_max_right _ _).trans hNlog_cast)
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
      calc δ_kst * Real.log (n : ℝ)
          = (δ_kst / (49 / 100)) * ((49 / 100 : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (49 / 100 : ℝ) :=
            mul_le_mul hconst_le hlog_rpow (by positivity) (by positivity)
        _ = (n : ℝ) ^ (0.99 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    let b : ℕ := Nat.floor (δ_kst * Real.log (n : ℝ))
    have hb1 : 1 ≤ b := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ _))
    have hb_S : b ≤ #S := by exact_mod_cast (Nat.floor_le (by positivity)).trans hS_card
    have hb_T : b ≤ #T := by
      exact_mod_cast (Nat.floor_le (by positivity)).trans (hδlog_le_rpow.trans hT_card)
    obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := exists_subset_card_eq hb_S
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := exists_subset_card_eq hb_T
    let e₀ : Fin b ≃ S₀ := (S₀.equivFinOfCardEq hS₀_card).symm
    let e₁ : Fin b ≃ T₀ := (T₀.equivFinOfCardEq hT₀_card).symm
    let ψ : Fin 2 × Fin b → V := fun p ↦ match p.1 with
      | ⟨0, _⟩ => (e₀ p.2).val
      | ⟨1, _⟩ => (e₁ p.2).val
    have hψ_inj : Injective ψ := fun ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ h ↦ by
      fin_cases i₁ <;> fin_cases i₂ <;> dsimp only [ψ] at h
      · exact Prod.ext rfl (e₀.injective (Subtype.ext h))
      · exact False.elim (disjoint_left.mp hdisj_ST (hS₀_sub (e₀ y₁).property) (h ▸ hT₀_sub
          (e₁ y₂).property))
      · exact False.elim
          (disjoint_left.mp hdisj_ST (hS₀_sub (e₀ y₂).property) (h.symm ▸ hT₀_sub (e₁ y₁).property))
      · exact Prod.ext rfl (e₁.injective (Subtype.ext h))
    have hψ_adj : ∀ {p q : Fin 2 × Fin b},
        (directedCycleBlowup 2 b).Adj p q → D.Adj (ψ p) (ψ q) := by
      rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩ hpq; rw [directedCycleBlowup_adj] at hpq
      fin_cases i₁ <;> fin_cases i₂ <;> simp at hpq
      · exact ((biGraph_adj D _ _).mp (hST_adj _ (hS₀_sub (e₀ y₁).property) _ (hT₀_sub
          (e₁ y₂).property))).2.1
      · exact ((biGraph_adj D _ _).mp (hST_adj _ (hS₀_sub (e₀ y₂).property) _ (hT₀_sub
          (e₁ y₁).property))).2.2
    have hlog_b : c * (Real.log (n : ℝ)) ^ (1 / ((2 : ℝ) - 1)) ≤ (b : ℝ) := by
      rw [show (1 : ℝ) / ((2 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]
      have hfloor_gt : δ_kst * Real.log (n : ℝ) - 1 < (b : ℝ) := Nat.sub_one_lt_floor _
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hlogn_pos.le).trans (by linarith)
    exact ⟨2, b, le_rfl, h2_lt, hb1, hlog_b, containsCopy_iff.mpr ⟨⟨⟨ψ, hψ_adj⟩, hψ_inj⟩⟩⟩
  · have hV'_ge_max : max N₁ N₂ ≤ Fintype.card V' := by
      have h2r : (2 : ℝ) * (max N₁ N₂ : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right 2 _).trans hV))
      exact_mod_cast (by linarith : (max N₁ N₂ : ℝ) ≤ (3 / 4 : ℝ) * (n : ℝ)).trans hV'_lb
    obtain ⟨ℓ, W, hℓ3, hℓ_le_L, hℓ_lt, hW_disj, hW_reg, hscale⟩ :=
      hchain D' hD'_or ((le_max_left _ _).trans hV'_ge_max) hD'_deg
    let T := (Fintype.piFinset W).filter fun x ↦ ∀ i : Fin ℓ,
      D'.Adj (x i) (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let H : TauCeti.UniformHypergraph ℓ V' :=
      { edges := T.image fun x ↦ Finset.univ.image x
        edge_card := fun e he ↦ by
          rcases mem_image.mp he with ⟨x, hx, rfl⟩
          have hpi := Fintype.mem_piFinset.mp (mem_filter.mp hx).1
          rw [card_image_of_injective _ (fun i j hij ↦ by_contra fun hne ↦
            disjoint_left.mp (hW_disj hne) (hpi i) (by rw [hij]; exact hpi j)), card_fin] }
    have hH_card : #H.edges = #T := card_image_of_injOn fun x hx y hy hxy ↦ by
      have hxpi := Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp hx)).1
      have hypi := Fintype.mem_piFinset.mp (mem_filter.mp (mem_coe.mp hy)).1
      funext i
      have hmem : x i ∈ Finset.univ.image y := by rw [← hxy]; exact mem_image_of_mem _ (mem_univ i)
      obtain ⟨j, -, hj⟩ := mem_image.mp hmem
      have hij : i = j := by_contra fun hne ↦
        disjoint_left.mp (hW_disj hne) (hxpi i) (by rw [← hj]; exact hypi j)
      subst hij; exact hj.symm
    have hH_edges_lb : c_hyp * (Fintype.card V' : ℝ) ^ ℓ ≤ (#H.edges : ℝ) := by
      rw [hH_card]
      have hs := hscale zero_le_one le_rfl (Nat.cast_nonneg _) (by rw [one_mul])
      exact hs.trans (card_directedCycleTuples_of_isDirUniform D' hℓ3 hd0 W hW_disj hW_reg)
    obtain ⟨b, hb1, hblog, hemb⟩ :=
      hturan ℓ (Finset.mem_Icc.mpr ⟨hℓ3, hℓ_le_L⟩) H ((le_max_right _ _).trans hV'_ge_max)
        hH_edges_lb
    have hH_spec : ∀ e ∈ H.edges, ∃ x ∈ Fintype.piFinset W,
        (∀ i : Fin ℓ, D'.Adj (x i)
          (x ⟨(i.val + 1) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
        Finset.univ.image x = e := fun e he ↦ by
      rcases mem_image.mp he with ⟨x, hx, rfl⟩
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, rfl⟩
    have hcopy : (directedCycleBlowup ℓ b).ContainsCopy D :=
      (exists_copy_directedCycleBlowup_of_completeMultipartite_embeds D' hℓ3 hb1 W hW_disj H
        hH_spec hemb).trans ⟨φ_copy⟩
    exact ⟨ℓ, b, by omega, hℓ_lt, hb1,
      rpow_log_polylog_lower hn2 hℓ3 hδ_tur_pos (min_le_right _ _) hV'_lb hblog, hcopy⟩

end MainTheorems

/-! ### Section 5: Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive witness on `directedCycleBlowup 3 2` (`6` vertices): its three canonical
blowup parts `W_0, W_1, W_2` of size `2` are pairwise disjoint, directed `(1 / 4)`-regular of
density `1`, satisfy the lower bound `2 ≤ 8` of `card_directedCycleTuples_of_isDirUniform`, and
support the canonical `K^{(3)}_{2,2,2}` hypergraph aligning via
`exists_copy_directedCycleBlowup_of_completeMultipartite_embeds` to a self-copy of
`directedCycleBlowup 3 2`. -/
theorem directedCycleBlowup_three_two_regular_cycle_witness :
    (directedCycleBlowup 3 2).IsLoopless ∧ (directedCycleBlowup 3 2).IsOriented ∧
    (directedCycleBlowup 3 2).minOutDegree = 2 ∧
    ∃ W : Fin 3 → Finset (Fin 3 × Fin 2),
      (Pairwise fun i j ↦ Disjoint (W i) (W j)) ∧ (∀ i : Fin 3, #(W i) = 2) ∧
      (∀ i : Fin 3,
        (directedCycleBlowup 3 2).IsDirUniform (1 / 4) (W i) (W (i + 1)) ∧
        1 ≤ (directedCycleBlowup 3 2).dirPairDensity (W i) (W (i + 1))) ∧
      (2 : ℝ) ≤ (#((Fintype.piFinset W).filter fun x ↦
        ∀ i : Fin 3, (directedCycleBlowup 3 2).Adj (x i) (x (i + 1))) : ℝ) ∧
      ∃ H : TauCeti.UniformHypergraph 3 (Fin 3 × Fin 2),
        (∀ e ∈ H.edges, ∃ x ∈ Fintype.piFinset W,
          (∀ i : Fin 3, (directedCycleBlowup 3 2).Adj (x i) (x (i + 1))) ∧
            Finset.univ.image x = e) ∧
        (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin 3 ↦ 2)).Embeds H ∧
        (directedCycleBlowup 3 2).ContainsCopy (directedCycleBlowup 3 2) := by
  let D := directedCycleBlowup 3 2
  let W : Fin 3 → Finset (Fin 3 × Fin 2) := fun i ↦ Finset.univ.filter fun p ↦ p.1 = i
  have hW_disj : Pairwise fun i j ↦ Disjoint (W i) (W j) := fun _ _ hij ↦
    Finset.disjoint_left.mpr fun _ hpi hpj ↦
      hij ((mem_filter.mp hpi).2.symm.trans (mem_filter.mp hpj).2)
  have hW_card : ∀ i : Fin 3, #(W i) = 2 := by decide
  have hW_adj : ∀ (i : Fin 3) {u v : Fin 3 × Fin 2}, u ∈ W i → v ∈ W (i + 1) → D.Adj u v := by
    intro i u v hu hv; rw [directedCycleBlowup_adj]
    rw [(mem_filter.mp hu).2, (mem_filter.mp hv).2, fin_add_one_eq_mk (by decide : 2 ≤ 3)]
  have hdens_one : ∀ (i : Fin 3) (A' B' : Finset (Fin 3 × Fin 2)),
      A' ⊆ W i → B' ⊆ W (i + 1) → A'.Nonempty → B'.Nonempty → D.dirPairDensity A' B' = 1 := by
    intro i A' B' hA' hB' hAne hBne
    have hf : (A' ×ˢ B').filter (fun p ↦ D.Adj p.1 p.2) = A' ×ˢ B' := by
      ext ⟨u, v⟩; simp only [mem_filter, mem_product, and_iff_left_iff_imp]
      exact fun ⟨hu, hv⟩ ↦ hW_adj i (hA' hu) (hB' hv)
    rw [dirPairDensity_def, arcCountBetween_eq_card_filter, hf, card_product, Nat.cast_mul,
      div_self (mul_pos (Nat.cast_pos.mpr hAne.card_pos) (Nat.cast_pos.mpr hBne.card_pos)).ne']
  have hW_reg : ∀ i : Fin 3, D.IsDirUniform (1 / 4) (W i) (W (i + 1)) ∧
      1 ≤ D.dirPairDensity (W i) (W (i + 1)) := fun i ↦ by
    have h1 := hdens_one i (W i) (W (i + 1)) Subset.rfl Subset.rfl
      (Finset.card_pos.mp (by rw [hW_card i]; decide))
      (Finset.card_pos.mp (by rw [hW_card (i + 1)]; decide))
    refine ⟨fun A' hA' B' hB' ha hb ↦ ?_, h1.ge⟩
    have hA'pos : 0 < #A' := by
      exact_mod_cast lt_of_lt_of_le (by rw [hW_card i]; norm_num : (0 : ℝ) < _) ha
    have hB'pos : 0 < #B' := by
      exact_mod_cast lt_of_lt_of_le (by rw [hW_card (i + 1)]; norm_num : (0 : ℝ) < _) hb
    rw [hdens_one i A' B' hA' hB' (card_pos.mp hA'pos) (card_pos.mp hB'pos), h1, sub_self, abs_zero]
    norm_num
  have hW_reg_mk : ∀ i : Fin 3,
      D.IsDirUniform (1 / 4) (W i) (W ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) ∧
      1 ≤ D.dirPairDensity (W i)
        (W ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := fun i ↦ by
    rw [← fin_add_one_eq_mk (by decide : 2 ≤ 3)]; exact hW_reg i
  have hS := card_directedCycleTuples_of_isDirUniform D le_rfl one_pos W hW_disj hW_reg_mk
  have hS' : (2 : ℝ) ≤ (#((Fintype.piFinset W).filter fun x ↦
      ∀ i : Fin 3, D.Adj (x i) (x (i + 1))) : ℝ) := by
    have hpw : ∏ i : Fin 3, (#(W i) : ℝ) = 8 := by
      rw [Fin.prod_univ_three, hW_card 0, hW_card 1, hW_card 2]; norm_num
    rw [hpw] at hS
    have hS2 : (2 : ℝ) ≤ (#((Fintype.piFinset W).filter fun x ↦ ∀ i : Fin 3,
        D.Adj (x i) (x ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) : ℝ) := by
      linarith
    simpa only [← fin_add_one_eq_mk (by decide : 2 ≤ 3)] using hS2
  let T := (Fintype.piFinset W).filter fun x ↦ ∀ i : Fin 3, D.Adj (x i) (x (i + 1))
  let H : TauCeti.UniformHypergraph 3 (Fin 3 × Fin 2) :=
    { edges := T.image fun x ↦ Finset.univ.image x
      edge_card := fun e he ↦ by
        rcases mem_image.mp he with ⟨x, hx, rfl⟩
        have hpi := Fintype.mem_piFinset.mp (mem_filter.mp hx).1
        rw [card_image_of_injective _ (fun i j hij ↦ by_contra fun hne ↦
          disjoint_left.mp (hW_disj hne) (hpi i) (by rw [hij]; exact hpi j)), card_fin] }
  have hH_spec : ∀ e ∈ H.edges, ∃ x ∈ Fintype.piFinset W,
      (∀ i : Fin 3, D.Adj (x i) (x (i + 1))) ∧ Finset.univ.image x = e := fun e he ↦
    let ⟨x, hx, heq⟩ := mem_image.mp he; ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2, heq⟩
  have hH_spec_mk : ∀ e ∈ H.edges, ∃ x ∈ Fintype.piFinset W,
      (∀ i : Fin 3, D.Adj (x i)
        (x ⟨(i.val + 1) % 3, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) ∧
      Finset.univ.image x = e := fun e he ↦ by
    obtain ⟨x, hx, hadj, rfl⟩ := hH_spec e he
    exact ⟨x, hx, fun i ↦ by rw [← fin_add_one_eq_mk (by decide : 2 ≤ 3)]; exact hadj i, rfl⟩
  have hemb : (TauCeti.UniformHypergraph.completeMultipartite (fun _ : Fin 3 ↦ 2)).Embeds H := by
    rw [TauCeti.UniformHypergraph.embeds_completeMultipartite_iff]
    refine ⟨fun p ↦ (p.1, p.2), fun _ _ h ↦ by
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h; exact Sigma.ext h1 (heq_of_eq h2), fun g ↦ ?_⟩
    exact mem_image_of_mem _ (mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun _ ↦
      mem_filter.mpr ⟨mem_univ _, rfl⟩, fun i ↦ hW_adj i (mem_filter.mpr ⟨mem_univ _, rfl⟩)
        (mem_filter.mpr ⟨mem_univ _, rfl⟩)⟩)
  exact ⟨isLoopless_directedCycleBlowup (by decide), isOriented_directedCycleBlowup (by decide),
    minOutDegree_directedCycleBlowup (by decide), W, hW_disj, hW_card, hW_reg, hS', H, hH_spec,
    hemb, exists_copy_directedCycleBlowup_of_completeMultipartite_embeds D le_rfl (by decide) W
      hW_disj H hH_spec_mk hemb⟩

/-- Intended-domain joint satisfiability witness: for every size threshold `N₀ ≥ 1`, the blowup
`directedCycleBlowup 3 (max 1 N₀)` is a finite loopless oriented digraph on at least `N₀`
vertices satisfying `(1 / 3) * |V| ≤ minOutDegree`. -/
theorem exists_oriented_minOutDegree_one_third_witness (N₀ : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (D : Digraph V),
      N₀ ≤ Fintype.card V ∧ D.IsLoopless ∧ D.IsOriented ∧
      (1 / 3 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) := by
  let m : ℕ := max 1 N₀
  refine ⟨Fin 3 × Fin m, inferInstance, directedCycleBlowup 3 m, ?_,
    isLoopless_directedCycleBlowup (by decide), isOriented_directedCycleBlowup (by decide), ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    have : N₀ ≤ m := le_max_right _ _; omega
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      minOutDegree_directedCycleBlowup (by decide)]
    push_cast; linarith

/-- Negative sharpness witness on `(⊥ : Digraph (Fin 3))`: the empty digraph on `3` vertices is
loopless with `minOutDegree = 0` (violating `α * |V| ≤ minOutDegree`), has no indexed directed
`ℓ`-cycles for any `ℓ ≥ 1`, and contains no copy of `directedCycleBlowup ℓ 1`. -/
theorem bot_fin3_no_directedCycle_witness :
    (⊥ : Digraph (Fin 3)).IsLoopless ∧ (⊥ : Digraph (Fin 3)).minOutDegree = 0 ∧
    ¬ ((1 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) ≤ ((⊥ : Digraph (Fin 3)).minOutDegree : ℝ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → IsEmpty ((⊥ : Digraph (Fin 3)).IndexedCycle ℓ)) ∧
    (∀ ℓ : ℕ, 1 ≤ ℓ → ¬ (directedCycleBlowup ℓ 1).ContainsCopy (⊥ : Digraph (Fin 3))) := by
  refine ⟨isLoopless_bot, minOutDegree_bot, ?_, fun ℓ hℓ ↦ ⟨fun C ↦ ?_⟩, fun ℓ hℓ ⟨f⟩ ↦ ?_⟩
  · rw [minOutDegree_bot, Fintype.card_fin]; norm_num
  · exact C.adj_step ⟨0, hℓ⟩
  · exact f.map_adj ((directedCycleBlowup_adj ℓ 1 (⟨0, hℓ⟩, 0)
      (⟨(0 + 1) % ℓ, Nat.mod_lt _ hℓ⟩, 0)).mpr rfl)

end Witnesses

end Digraph
