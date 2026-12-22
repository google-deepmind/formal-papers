module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast

/-!
# Bernoulli Subset Weights, Edge-Sampled Graphs, and Quantitative Short-Cycle Alteration

This module develops independent Bernoulli subset weights on finite sets, edge-sampled simple
graphs, exact expectations and first-moment bounds for short-cycle embeddings and fixed-size
independent sets in Erdős–Rényi edge-sampled graphs, and Erdős's quantitative probabilistic
alteration witness producing finite graphs with bounded independence number whose short cycles
admit a small vertex transversal:

1. **Bernoulli subset weights (`Finset.bernoulliWeight`)**: normalization on `F.powerset`,
   inclusion and disjointness marginal sums `p ^ #B` and `(1 - p) ^ #B` for `B ⊆ F`, discrete
   first-moment strict realization, and nontrivial separation witnesses on `Fin 2`.
2. **Edge-sampled simple graphs (`SimpleGraph.edgeSampleGraph`)**: exact expectation identities and
   upper bounds for short-cycle copies (`SimpleGraph.sum_bernoulliWeight_shortCycleCopies_eq`,
   `SimpleGraph.sum_bernoulliWeight_shortCycleCopies_le`) and `a`-independent sets
   (`SimpleGraph.sum_bernoulliWeight_indepSets_eq`,
   `SimpleGraph.sum_bernoulliWeight_indepSets_le`) on `(⊤ : SimpleGraph (Fin n)).edgeFinset`.
3. **Quantitative short-cycle alteration**:
   `SimpleGraph.sum_bernoulliWeight_quantitative_alteration_lt_one` establishes the combined
   first-moment bound `< 1` at Erdős's explicit parameters, and
   `SimpleGraph.exists_shortCycle_transversal_and_indepSetFree` deduces the existence of `1 ≤ n`,
   `2 ≤ a`, `G : SimpleGraph (Fin n)`, and a short-cycle vertex transversal `U : Finset (Fin n)`
   with `2 * #U < n`, `2 * k * (a - 1) ≤ n`, and `G.IndepSetFree a`.

## Main declarations

- `Finset.bernoulliWeight`, `Finset.bernoulliWeight_def`, `Finset.bernoulliWeight_empty_right`,
  `Finset.bernoulliWeight_self`, `Finset.bernoulliWeight_nonneg`,
  `Finset.sum_bernoulliWeight_powerset`, `Finset.sum_bernoulliWeight_filter_subset`,
  `Finset.sum_bernoulliWeight_filter_disjoint`,
  `Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt`,
  `Finset.exists_nontrivial_bernoulliWeight_pos_and_ne`,
  `Finset.exists_nontrivial_bernoulliWeight_eq_zero`: Bernoulli subset weights, marginals,
  first-moment realization, and nontrivial separation witnesses on `Fin 2`.
- `SimpleGraph.edgeSampleGraph`, `SimpleGraph.edgeSampleGraph_def`,
  `SimpleGraph.edgeSampleGraph_adj`, `SimpleGraph.instDecidableRelEdgeSampleGraphAdj`,
  `SimpleGraph.exists_nontrivial_edgeSampleGraph_adj_and_not_adj`,
  `SimpleGraph.card_image_map_edgeFinset_cycleGraph`,
  `SimpleGraph.sum_bernoulliWeight_shortCycleCopies_eq`,
  `SimpleGraph.sum_bernoulliWeight_shortCycleCopies_le`,
  `SimpleGraph.sum_bernoulliWeight_indepSets_eq`,
  `SimpleGraph.sum_bernoulliWeight_indepSets_le`: edge-sampled simple graphs, exact expectation
  identities, and expectation upper bounds.
- `SimpleGraph.sum_bernoulliWeight_quantitative_alteration_lt_one`,
  `SimpleGraph.exists_shortCycle_transversal_and_indepSetFree`: Erdős's quantitative combined
  first-moment bound and short-cycle transversal / independence-free graph witness.
-/

public section

namespace Finset

section BernoulliWeight

/-- The product Bernoulli weight `p ^ #A * (1 - p) ^ #(F \ A)` assigned to a finite set `A`
relative to an ambient finite ground set `F` with retention parameter `p : ℝ`. -/
def bernoulliWeight {α : Type*} [DecidableEq α] (p : ℝ) (F A : Finset α) : ℝ :=
  p ^ #A * (1 - p) ^ #(F \ A)

/-- Definitional expansion of `Finset.bernoulliWeight`. -/
lemma bernoulliWeight_def {α : Type*} [DecidableEq α] (p : ℝ) (F A : Finset α) :
    bernoulliWeight p F A = p ^ #A * (1 - p) ^ #(F \ A) := by
  rfl

/-- The Bernoulli subset weight of the empty subset `∅` relative to `F` is `(1 - p) ^ #F`. -/
@[simp, grind =]
lemma bernoulliWeight_empty_right {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    bernoulliWeight p F ∅ = (1 - p) ^ #F := by simp [bernoulliWeight]

/-- The Bernoulli subset weight of the full ground set `F` relative to `F` is `p ^ #F`. -/
@[simp, grind =]
lemma bernoulliWeight_self {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    bernoulliWeight p F F = p ^ #F := by simp [bernoulliWeight]

/-- For `0 ≤ p` and `p ≤ 1`, every Bernoulli subset weight `Finset.bernoulliWeight p F A` is
nonnegative. -/
lemma bernoulliWeight_nonneg {α : Type*} [DecidableEq α] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (F A : Finset α) : 0 ≤ bernoulliWeight p F A := by
  rw [bernoulliWeight_def]
  exact mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

private lemma bernoulliWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      bernoulliWeight p F₁ A₁ * bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := Disjoint.mono hA₁ hA₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) := fun ⟨hx₁, hx₂⟩ ↦ disjoint_left.mp hdF hx₁ hx₂
    grind
  have hdsdiff : Disjoint (F₁ \ A₁) (F₂ \ A₂) := Disjoint.mono sdiff_subset sdiff_subset hdF
  rw [bernoulliWeight_def, bernoulliWeight_def, bernoulliWeight_def,
    hsdiff, card_union_of_disjoint hdA, card_union_of_disjoint hdsdiff, pow_add, pow_add]
  ring

/-- **Normalization of Bernoulli subset weights**: for any `p : ℝ` and finite ground set
`F : Finset α`, the sum of `Finset.bernoulliWeight p F A` over `A ∈ F.powerset` equals `1`. -/
@[simp, grind =]
theorem sum_bernoulliWeight_powerset {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, bernoulliWeight p F A = 1 := by
  induction F using Finset.induction with
  | empty => simp [bernoulliWeight]
  | insert x s hxs ih =>
    have hdisj : Disjoint ({x} : Finset α) s := disjoint_singleton_left.mpr hxs
    have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [disjoint_left]
      intro A hA hA'
      rcases mem_image.mp hA' with ⟨C, _, rfl⟩
      exact hxs (mem_powerset.mp hA (mem_insert_self x C))
    rw [powerset_insert, sum_union hdisj_ps, sum_image]
    · have h1 : ∑ A ∈ s.powerset, bernoulliWeight p (insert x s) A =
          (1 - p) * ∑ A ∈ s.powerset, bernoulliWeight p s A := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA ↦ ?_
        simpa [bernoulliWeight_def] using
          bernoulliWeight_union_disjoint p hdisj (empty_subset _) (mem_powerset.mp hA)
      have h2 : ∑ A ∈ s.powerset, bernoulliWeight p (insert x s) (insert x A) =
          p * ∑ A ∈ s.powerset, bernoulliWeight p s A := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA ↦ ?_
        simpa [bernoulliWeight_def] using
          bernoulliWeight_union_disjoint p hdisj (Subset.refl {x}) (mem_powerset.mp hA)
      rw [h1, h2, ih]
      ring
    · intro C hC D hD hCD
      exact insert_erase_invOn.2.injOn
        (notMem_mono (mem_powerset.mp hC) hxs) (notMem_mono (mem_powerset.mp hD) hxs) hCD

/-- **Inclusion marginal for Bernoulli subset weights**: for any `p : ℝ` and subset `B ⊆ F`, the
total Bernoulli weight of all `A ∈ F.powerset` containing `B` equals `p ^ #B`. -/
theorem sum_bernoulliWeight_filter_subset {α : Type*} [DecidableEq α] (p : ℝ)
    {F B : Finset α} (hBF : B ⊆ F) :
    ∑ A ∈ F.powerset with B ⊆ A, bernoulliWeight p F A = p ^ #B := by
  have hd : Disjoint B (F \ B) := disjoint_sdiff_self_right
  have hunion : B ∪ (F \ B) = F := union_sdiff_of_subset hBF
  have hbij : ∑ A ∈ F.powerset with B ⊆ A, bernoulliWeight p F A =
      ∑ C ∈ (F \ B).powerset, bernoulliWeight p F (B ∪ C) := by
    refine sum_bij (fun A _ ↦ A \ B) ?_ ?_ ?_ ?_
    · intro A hA
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hA).1) Subset.rfl)
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hA₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hA₂).2, hEq]
    · intro C hC
      refine ⟨B ∪ C, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hBF ((mem_powerset.mp hC).trans sdiff_subset)), subset_union_left⟩,
        union_sdiff_cancel_left (Disjoint.mono_right (mem_powerset.mp hC) hd)⟩
    · intro A hA; rw [union_sdiff_of_subset (mem_filter.mp hA).2]
  have hterm : ∀ C ∈ (F \ B).powerset,
      bernoulliWeight p F (B ∪ C) = p ^ #B * bernoulliWeight p (F \ B) C := by
    intro C hC
    nth_rw 1 [← hunion]
    rw [bernoulliWeight_union_disjoint p hd Subset.rfl (mem_powerset.mp hC), bernoulliWeight_self]
  rw [hbij, sum_congr rfl hterm, ← mul_sum, sum_bernoulliWeight_powerset, mul_one]

/-- **Disjointness marginal for Bernoulli subset weights**: for any `p : ℝ` and subset `B ⊆ F`, the
total Bernoulli weight of all `A ∈ F.powerset` disjoint from `B` equals `(1 - p) ^ #B`. -/
theorem sum_bernoulliWeight_filter_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F B : Finset α} (hBF : B ⊆ F) :
    ∑ A ∈ F.powerset with Disjoint B A, bernoulliWeight p F A = (1 - p) ^ #B := by
  have hd : Disjoint B (F \ B) := disjoint_sdiff_self_right
  have hunion : B ∪ (F \ B) = F := union_sdiff_of_subset hBF
  have hbij : ∑ A ∈ F.powerset with Disjoint B A, bernoulliWeight p F A =
      ∑ C ∈ (F \ B).powerset, bernoulliWeight p F C := by
    refine sum_bij (fun A _ ↦ A) ?_ (fun _ _ _ _ h ↦ h) ?_ (fun _ _ ↦ rfl)
    · intro A hA
      exact mem_powerset.mpr (subset_sdiff.mpr
        ⟨mem_powerset.mp (mem_filter.mp hA).1, (mem_filter.mp hA).2.symm⟩)
    · intro C hC
      exact ⟨C, mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hC).trans sdiff_subset),
        Disjoint.mono_right (mem_powerset.mp hC) hd⟩, rfl⟩
  have hterm : ∀ C ∈ (F \ B).powerset,
      bernoulliWeight p F C = (1 - p) ^ #B * bernoulliWeight p (F \ B) C := by
    intro C hC
    have h := bernoulliWeight_union_disjoint p hd (empty_subset B) (mem_powerset.mp hC)
    rwa [hunion, empty_union, bernoulliWeight_empty_right] at h
  rw [hbij, sum_congr rfl hterm, ← mul_sum, sum_bernoulliWeight_powerset, mul_one]

/-- **First-moment strict realization**: if `0 ≤ p ≤ 1` and the Bernoulli-weighted expectation of
`φ : Finset α → ℝ` over `F.powerset` is strictly less than `c`, then at least one subset
`A ∈ F.powerset` satisfies `φ A < c`. -/
theorem exists_mem_powerset_lt_of_sum_bernoulliWeight_lt {α : Type*} [DecidableEq α]
    {p c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (F : Finset α) {φ : Finset α → ℝ}
    (hlt : ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A < c) :
    ∃ A ∈ F.powerset, φ A < c := by
  by_contra! hge
  have hle : c ≤ ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A := calc
    c = ∑ A ∈ F.powerset, bernoulliWeight p F A * c := by
      rw [← sum_mul, sum_bernoulliWeight_powerset, one_mul]
    _ ≤ ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A :=
      sum_le_sum fun A hA ↦
        mul_le_mul_of_nonneg_left (hge A hA) (bernoulliWeight_nonneg hp₀ hp₁ F A)
  exact hlt.not_ge hle

/-- Nontrivial separation witness on `Fin 2`: at `p = 1 / 3` on `F = univ : Finset (Fin 2)`, the
subsets `∅` and `univ` both lie in `F.powerset` with strictly positive yet distinct Bernoulli
weights `4 / 9` and `1 / 9`. -/
theorem exists_nontrivial_bernoulliWeight_pos_and_ne :
    Nontrivial (Fin 2) ∧
      ∃ (p : ℝ) (F A₁ A₂ : Finset (Fin 2)),
        0 < p ∧ p < 1 ∧ A₁ ∈ F.powerset ∧ A₂ ∈ F.powerset ∧
        0 < bernoulliWeight p F A₁ ∧ 0 < bernoulliWeight p F A₂ ∧
        bernoulliWeight p F A₁ ≠ bernoulliWeight p F A₂ := by
  refine ⟨inferInstance, 1 / 3, univ, ∅, univ, by norm_num, by norm_num,
    empty_mem_powerset _, mem_powerset_self _, ?_, ?_, ?_⟩ <;>
  · simp only [bernoulliWeight_empty_right, bernoulliWeight_self, card_univ, Fintype.card_fin]
    norm_num

/-- Nontrivial boundary witness on `Fin 2`: at the endpoint `p = 1` on `F = univ : Finset (Fin 2)`,
`Finset.bernoulliWeight 1 F ∅ = 0` whereas `Finset.bernoulliWeight 1 F F = 1`. -/
theorem exists_nontrivial_bernoulliWeight_eq_zero :
    Nontrivial (Fin 2) ∧
      bernoulliWeight 1 (univ : Finset (Fin 2)) ∅ = 0 ∧
      bernoulliWeight 1 (univ : Finset (Fin 2)) univ = 1 := by
  refine ⟨inferInstance, ?_, ?_⟩ <;>
  · simp only [bernoulliWeight_empty_right, bernoulliWeight_self, card_univ, Fintype.card_fin]
    norm_num

end BernoulliWeight

end Finset

namespace SimpleGraph

open Finset

section EdgeSampleGraph

/-- The loop-free simple graph on vertex type `V` generated by a finite set of unordered vertex
pairs `A : Finset (Sym2 V)`. -/
def edgeSampleGraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Definitional expansion of `SimpleGraph.edgeSampleGraph` in terms of
`SimpleGraph.fromEdgeSet`. -/
lemma edgeSampleGraph_def {V : Type*} (A : Finset (Sym2 V)) :
    edgeSampleGraph A = SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) := by
  rfl

/-- Two vertices `u` and `v` are adjacent in `SimpleGraph.edgeSampleGraph A` if and only if
`s(u, v) ∈ A` and `u ≠ v`. -/
@[simp, grind =]
lemma edgeSampleGraph_adj {V : Type*} {A : Finset (Sym2 V)} {u v : V} :
    (edgeSampleGraph A).Adj u v ↔ s(u, v) ∈ A ∧ u ≠ v := by
  simp [edgeSampleGraph_def]

/-- Decidable adjacency on `SimpleGraph.edgeSampleGraph A` when equality on `V` is decidable. -/
instance instDecidableRelEdgeSampleGraphAdj {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) :
    DecidableRel (edgeSampleGraph A).Adj :=
  fun _ _ ↦ decidable_of_iff _ edgeSampleGraph_adj.symm

/-- Nontrivial positive and negative adjacency witness on `Fin 2`: sampling the single edge
`{s(0, 1)}` makes `0` and `1` adjacent, while sampling `∅` makes them nonadjacent. -/
theorem exists_nontrivial_edgeSampleGraph_adj_and_not_adj :
    Nontrivial (Fin 2) ∧
      (edgeSampleGraph ({s((0 : Fin 2), 1)} : Finset (Sym2 (Fin 2)))).Adj 0 1 ∧
      ¬ (edgeSampleGraph (∅ : Finset (Sym2 (Fin 2)))).Adj 0 1 :=
  ⟨inferInstance, edgeSampleGraph_adj.mpr ⟨mem_singleton_self _, by decide⟩, by simp⟩

end EdgeSampleGraph

section RandomGraphExpectations

/-- For `3 ≤ m` and any vertex embedding `f : Fin m ↪ Fin n`, mapping the edge finset of
`SimpleGraph.cycleGraph m` along `Sym2.map f` yields a finset of cardinality `m`. -/
theorem card_image_map_edgeFinset_cycleGraph {m n : ℕ} (hm : 3 ≤ m) (f : Fin m ↪ Fin n) :
    #((cycleGraph m).edgeFinset.image (Sym2.map f)) = m := by
  rw [card_image_of_injective _ (Sym2.map.injective f.injective), card_edgeFinset_cycleGraph hm]

private lemma image_map_edgeFinset_subset_top {m n : ℕ} (f : Fin m ↪ Fin n) :
    (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  intro e he
  rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
  rw [edgeFinset_top, Set.mem_toFinset, Set.mem_compl_iff, Sym2.mem_diagSet,
    Sym2.isDiag_map f.injective]
  exact (cycleGraph m).not_isDiag_of_mem_edgeFinset he₀

/-- **Exact expected short-cycle copy count in an edge-sampled random graph**: for any `n g : ℕ`
and `p : ℝ`, with `E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the
number of labelled cycle embeddings of lengths `3 ≤ m < g` into `A` equals
`∑ m ∈ Finset.Ico 3 g, (n.descFactorial m : ℝ) * p ^ m`. -/
theorem sum_bernoulliWeight_shortCycleCopies_eq (n g : ℕ) (p : ℝ) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        ((∑ m ∈ Finset.Ico 3 g,
          #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) =
    ∑ m ∈ Finset.Ico 3 g, (n.descFactorial m : ℝ) * p ^ m := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hcast : ∀ A : Finset (Sym2 (Fin n)),
      ((∑ m ∈ Finset.Ico 3 g,
        #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) =
      ∑ m ∈ Finset.Ico 3 g, ∑ f : Fin m ↪ Fin n,
        if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0 := by
    intro A
    refine sum_congr rfl fun m _ ↦ ?_
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_comm]
  have hm3 : 3 ≤ m := (mem_Ico.mp hm).1
  have hf_eq : ∀ f : Fin m ↪ Fin n,
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A *
        (if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) = p ^ m := by
    intro f
    have hterm : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A *
          (if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) =
        if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A
        then Finset.bernoulliWeight p E A else 0 :=
      fun _ _ ↦ by split_ifs <;> simp
    rw [sum_congr rfl hterm, ← sum_filter,
      Finset.sum_bernoulliWeight_filter_subset p (image_map_edgeFinset_subset_top f),
      card_image_map_edgeFinset_cycleGraph hm3 f]
  simp_rw [hf_eq, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]

/-- **Expected short-cycle copy bound in an edge-sampled random graph**: for `0 ≤ p` and
`E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the total number of
labelled cycle embeddings of lengths `3 ≤ m < g` into `A` is bounded above by
`∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m`. -/
theorem sum_bernoulliWeight_shortCycleCopies_le {n g : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        ((∑ m ∈ Finset.Ico 3 g,
          #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) ≤
    ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m := by
  rw [sum_bernoulliWeight_shortCycleCopies_eq]
  refine sum_le_sum fun m _ ↦ ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀ m)
  exact_mod_cast Nat.descFactorial_le_pow n m

private lemma isIndepSet_edgeSampleGraph_iff_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} {S : Finset V} :
    (edgeSampleGraph A).IsIndepSet (S : Set V) ↔
      Disjoint ((⊤ : SimpleGraph V).edgeFinset ∩ S.sym2) A := by
  rw [isIndepSet_iff, Finset.disjoint_left]
  refine ⟨fun hind e heBS heA ↦ ?_, fun hdisj u hu v hv huv hadj ↦ ?_⟩
  · rcases e with ⟨u, v⟩
    rw [mem_inter, mem_edgeFinset, edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet,
      Sym2.mk_isDiag_iff, mem_sym2_iff] at heBS
    exact hind (heBS.2 u (Sym2.mem_mk_left u v)) (heBS.2 v (Sym2.mem_mk_right u v))
      heBS.1 (edgeSampleGraph_adj.mpr ⟨heA, heBS.1⟩)
  · rw [edgeSampleGraph_adj] at hadj
    refine hdisj ?_ hadj.1
    rw [mem_inter, mem_edgeFinset, edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet,
      Sym2.mk_isDiag_iff, mem_sym2_iff]
    refine ⟨huv, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

private lemma card_top_edgeFinset_inter_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    #((⊤ : SimpleGraph V).edgeFinset ∩ S.sym2) = (#S).choose 2 := by
  have h := card_filter_edgeFinset_toFinset_subset (G := (⊤ : SimpleGraph V)) S
  rw [filter_edgeFinset_toFinset_subset] at h
  have hiso : ((⊤ : SimpleGraph V).induce (S : Set V)) ≃g (⊤ : SimpleGraph S) :=
    ⟨Equiv.refl S, by intro x y; simp⟩
  rw [h, Iso.card_edgeFinset_eq hiso, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

private lemma cast_choose_two_nat_sub (a : ℕ) :
    (a.choose 2 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2 := by
  rcases a with _ | b
  · simp
  · rw [Nat.cast_choose_two]
    simp

/-- **Exact expected independent-set count in an edge-sampled random graph**: for any `n a : ℕ`
and `p : ℝ`, with `E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the
number of `a`-element independent sets in `SimpleGraph.edgeSampleGraph A` equals
`(n.choose a : ℝ) * (1 - p) ^ (a.choose 2)`. -/
theorem sum_bernoulliWeight_indepSets_eq (n a : ℕ) (p : ℝ) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (#{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
          (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ) =
    (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  set P := (Finset.univ : Finset (Fin n)).powersetCard a
  have hcast : ∀ A : Finset (Sym2 (Fin n)),
      (#{S ∈ P | (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ) =
      ∑ S ∈ P,
        if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
        then (1 : ℝ) else 0 := by
    intro A
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
  simp_rw [hcast, mul_sum]
  rw [sum_comm]
  have hS_eq : ∀ S ∈ P,
      ∑ A ∈ E.powerset,
        Finset.bernoulliWeight p E A *
          (if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
           then (1 : ℝ) else 0) =
      (1 - p) ^ (a.choose 2) := by
    intro S hS
    have hsub : ∀ A ∈ E.powerset,
        Finset.bernoulliWeight p E A *
          (if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
           then (1 : ℝ) else 0) =
        if Disjoint (E ∩ S.sym2) A then Finset.bernoulliWeight p E A else 0 := by
      intro A _
      by_cases hI : (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
      · have hD : Disjoint (E ∩ S.sym2) A := isIndepSet_edgeSampleGraph_iff_disjoint.mp hI
        simp only [hI, hD, ↓reduceIte, mul_one]
      · have hD : ¬ Disjoint (E ∩ S.sym2) A :=
          fun hD ↦ hI (isIndepSet_edgeSampleGraph_iff_disjoint.mpr hD)
        simp only [hI, hD, ↓reduceIte, mul_zero]
    rw [sum_congr rfl hsub, ← sum_filter,
      Finset.sum_bernoulliWeight_filter_disjoint p inter_subset_left,
      card_top_edgeFinset_inter_sym2, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hS_eq, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- **Expected independent-set count bound in an edge-sampled random graph**: for `p ≤ 1` and
`E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the number of
`a`-element independent sets in `SimpleGraph.edgeSampleGraph A` is at most
`(n : ℝ) ^ a * Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2)`. -/
theorem sum_bernoulliWeight_indepSets_le {n a : ℕ} {p : ℝ} (hp₁ : p ≤ 1) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (#{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
          (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ) ≤
    (n : ℝ) ^ a * Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) := by
  rw [sum_bernoulliWeight_indepSets_eq]
  have hchoose_nat : n.choose a ≤ n ^ a := calc
    n.choose a ≤ a.factorial * n.choose a := Nat.le_mul_of_pos_left _ (Nat.factorial_pos a)
    _ = n.descFactorial a := (Nat.descFactorial_eq_factorial_mul_choose n a).symm
    _ ≤ n ^ a := Nat.descFactorial_le_pow n a
  have hchoose : (n.choose a : ℝ) ≤ (n : ℝ) ^ a := by exact_mod_cast hchoose_nat
  have hexp : (1 - p) ^ (a.choose 2) ≤
      Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) := calc
    (1 - p) ^ (a.choose 2) ≤ (Real.exp (-p)) ^ (a.choose 2) :=
      pow_le_pow_left₀ (sub_nonneg.mpr hp₁) (Real.one_sub_le_exp_neg p) _
    _ = Real.exp ((a.choose 2 : ℝ) * (-p)) := by rw [← Real.exp_natCast_mul]
    _ = Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) := by
      congr 1; rw [cast_choose_two_nat_sub]; ring
  exact mul_le_mul hchoose hexp (pow_nonneg (sub_nonneg.mpr hp₁) _) (by positivity)

end RandomGraphExpectations

section QuantitativeAlteration

private noncomputable def shortCycleCopyCount (n g : ℕ) (A : Finset (Sym2 (Fin n))) : ℕ :=
  ∑ m ∈ Finset.Ico 3 g, #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}

private def indepSetCount (n a : ℕ) (A : Finset (Sym2 (Fin n))) : ℕ :=
  #{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
    (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))}

private lemma copy_cycleGraph_mem_filter_edgeSampleGraph {m n : ℕ}
    {A : Finset (Sym2 (Fin n))} (f : Copy (cycleGraph m) (edgeSampleGraph A)) :
    f.toEmbedding ∈
      ({emb : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map emb) ⊆ A} :
        Finset (Fin m ↪ Fin n)) := by
  rw [mem_filter]
  refine ⟨mem_univ _, fun e he ↦ ?_⟩
  rcases mem_image.mp he with ⟨⟨u, v⟩, he₀, rfl⟩
  rw [mem_edgeFinset, mem_edgeSet] at he₀
  exact (edgeSampleGraph_adj.mp (f.toHom.map_adj he₀)).1

private lemma quantitative_param_props {g k t u M n a : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hu : u = 4 * k * t) (hM : M = t * u ^ (2 * g - 1))
    (hn : n = 4 * k * M) (ha : a = M + 1) (hp : p = (u : ℝ) / (n : ℝ)) :
    n = u ^ (2 * g) ∧ 1 ≤ n ∧ 2 ≤ a ∧ 0 ≤ p ∧ p ≤ 1 := by
  have hu_ge4 : 4 ≤ u := by nlinarith
  have hM_pos : 1 ≤ M := hM ▸ Nat.mul_pos ht (Nat.pow_pos (by omega))
  have hn_pow : n = u ^ (2 * g) := by
    have h2g : 2 * g - 1 + 1 = 2 * g := by omega
    calc
      n = 4 * k * (t * u ^ (2 * g - 1)) := by rw [hn, hM]
      _ = (4 * k * t) * u ^ (2 * g - 1) := by ring
      _ = u * u ^ (2 * g - 1) := by rw [← hu]
      _ = u ^ (2 * g - 1 + 1) := (pow_succ' u (2 * g - 1)).symm
      _ = u ^ (2 * g) := by rw [h2g]
  have hn_pos : 1 ≤ n := by nlinarith
  have hu_lt_n : u < n := calc
    u = u ^ 1 := (pow_one u).symm
    _ < u ^ (2 * g) := Nat.pow_lt_pow_right (by omega) (by omega)
    _ = n := hn_pow.symm
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  refine ⟨hn_pow, hn_pos, by omega, ?_, ?_⟩
  · rw [hp]; exact div_nonneg (Nat.cast_nonneg u) hn_cast_pos.le
  · rw [hp]; exact (div_le_one hn_cast_pos).mpr (by exact_mod_cast hu_lt_n.le)

private lemma quantitative_shortCycleCopies_lt_half {g k t u M n : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hk : 1 ≤ k) (ht : 4 * g + 1 ≤ t)
    (hu : u = 4 * k * t) (hM : M = t * u ^ (2 * g - 1))
    (hn : n = 4 * k * M) (hp : p = (u : ℝ) / (n : ℝ)) :
    (2 / (n : ℝ)) *
      (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
          (shortCycleCopyCount n g A : ℝ)) < 1 / 2 := by
  obtain ⟨hn_pow, hn_pos, -, hp₀, -⟩ :=
    quantitative_param_props hg hk (a := M + 1) (by omega) hu hM hn rfl hp
  have hu_pos : 1 ≤ u := by nlinarith
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hnp : (n : ℝ) * p = (u : ℝ) := by rw [hp]; exact mul_div_cancel₀ (u : ℝ) hn_cast_pos.ne'
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hstep1 :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopyCount n g A : ℝ) ≤
        ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m := by
    simpa only [shortCycleCopyCount, Nat.cast_sum] using
      sum_bernoulliWeight_shortCycleCopies_le (n := n) (g := g) hp₀
  have hstep2 : ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m ≤ (g : ℝ) * (u : ℝ) ^ g := by
    rw [hnp]
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    calc
      ∑ m ∈ Finset.Ico 3 g, (u : ℝ) ^ m ≤ ∑ _m ∈ Finset.Ico 3 g, (u : ℝ) ^ g :=
        sum_le_sum fun m hm ↦ pow_le_pow_right₀ hu1 (mem_Ico.mp hm).2.le
      _ = ((#(Finset.Ico 3 g) : ℕ) : ℝ) * (u : ℝ) ^ g := by simp
      _ ≤ (g : ℝ) * (u : ℝ) ^ g := by gcongr; rw [Nat.card_Ico]; omega
  have h4g_lt_u : 4 * (g : ℝ) < (u : ℝ) := by exact_mod_cast (show 4 * g < u by nlinarith)
  have hug_eq : (u : ℝ) ^ g * (u : ℝ) ^ g = (n : ℝ) := by
    rw [← pow_add, show g + g = 2 * g by omega, hn_pow]; norm_cast
  have hug_pos : (0 : ℝ) < (u : ℝ) ^ g := by positivity
  have hprod_lt : 2 * ((g : ℝ) * (u : ℝ) ^ g) < (n : ℝ) / 2 := by
    have h1 : 4 * (g : ℝ) * (u : ℝ) ^ g < (u : ℝ) * (u : ℝ) ^ g :=
      mul_lt_mul_of_pos_right h4g_lt_u hug_pos
    have h2 : (u : ℝ) * (u : ℝ) ^ g ≤ (u : ℝ) ^ g * (u : ℝ) ^ g := by
      refine mul_le_mul_of_nonneg_right ?_ hug_pos.le
      simpa using pow_le_pow_right₀ (by exact_mod_cast hu_pos : (1 : ℝ) ≤ u) (by omega : 1 ≤ g)
    linarith
  calc
    (2 / (n : ℝ)) *
        (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopyCount n g A : ℝ))
      ≤ (2 / (n : ℝ)) * ((g : ℝ) * (u : ℝ) ^ g) :=
        mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (div_pos zero_lt_two hn_cast_pos).le
    _ < 1 / 2 := by rw [div_mul_eq_mul_div, div_lt_iff₀ hn_cast_pos]; linarith

private lemma quantitative_indepSets_lt_half {g k t u M n a : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hk : 1 ≤ k) (ht1 : 1 ≤ t)
    (ht2 : 2 * (4 * k) ^ (2 * g) * 2 ^ (2 * g + 1) * (2 * g + 1).factorial ≤ t)
    (hu : u = 4 * k * t) (hM : M = t * u ^ (2 * g - 1))
    (hn : n = 4 * k * M) (ha : a = M + 1) (hp : p = (u : ℝ) / (n : ℝ)) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (indepSetCount n a A : ℝ) < 1 / 2 := by
  obtain ⟨hn_pow, hn_pos, ha_ge2, -, hp₁⟩ := quantitative_param_props hg hk ht1 hu hM hn ha hp
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hstep1 :
      ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (indepSetCount n a A : ℝ) ≤
        (n : ℝ) ^ a * Real.exp (- p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2) := by
    simpa only [indepSetCount] using sum_bernoulliWeight_indepSets_le (n := n) (a := a) hp₁
  have hexp_eq : - p * (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2 = - ((a : ℝ) * ((t : ℝ) / 2)) := by
    rw [show a - 1 = M by omega, hp]
    have h_uM : u * M = t * n := by rw [hu, hn]; ring
    have huM_cast : (u : ℝ) * (M : ℝ) = (t : ℝ) * (n : ℝ) := by exact_mod_cast h_uM
    field_simp [hn_cast_pos.ne']; linarith
  have h2n_le_exp : 2 * (n : ℝ) ≤ Real.exp ((t : ℝ) / 2) := by
    have hpow_exp := Real.pow_div_factorial_le_exp ((t : ℝ) / 2) (by positivity) (2 * g + 1)
    have hfac_pos : (0 : ℝ) < ((2 * g + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * g + 1) := by positivity
    have ht_cast : (2 : ℝ) * (4 * (k : ℝ)) ^ (2 * g) * (2 : ℝ) ^ (2 * g + 1) *
        ((2 * g + 1).factorial : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    have hn_cast_eq : (n : ℝ) = (4 * (k : ℝ)) ^ (2 * g) * (t : ℝ) ^ (2 * g) := by
      rw [hn_pow, hu]; push_cast; ring
    have hbound : 2 * (n : ℝ) ≤ ((t : ℝ) / 2) ^ (2 * g + 1) / ((2 * g + 1).factorial : ℝ) := by
      rw [div_pow, div_div, le_div_iff₀ (mul_pos h2pow_pos hfac_pos), hn_cast_eq]
      calc
        2 * ((4 * (k : ℝ)) ^ (2 * g) * (t : ℝ) ^ (2 * g)) *
            ((2 : ℝ) ^ (2 * g + 1) * ((2 * g + 1).factorial : ℝ))
          = (t : ℝ) ^ (2 * g) *
              ((2 : ℝ) * (4 * (k : ℝ)) ^ (2 * g) * (2 : ℝ) ^ (2 * g + 1) *
                ((2 * g + 1).factorial : ℝ)) := by ring
        _ ≤ (t : ℝ) ^ (2 * g) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_cast (by positivity)
        _ = (t : ℝ) ^ (2 * g + 1) := by rw [pow_succ]
    exact hbound.trans hpow_exp
  have h_na_exp : (n : ℝ) ^ a * Real.exp (- ((a : ℝ) * ((t : ℝ) / 2))) < 1 / 2 := by
    have hexp_pow : Real.exp (- ((a : ℝ) * ((t : ℝ) / 2))) =
        (Real.exp ((t : ℝ) / 2))⁻¹ ^ a := by
      rw [← Real.exp_neg, ← Real.exp_natCast_mul]; congr 1; ring
    rw [hexp_pow, ← mul_pow]
    have hbase_le : (n : ℝ) * (Real.exp ((t : ℝ) / 2))⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    calc
      ((n : ℝ) * (Real.exp ((t : ℝ) / 2))⁻¹) ^ a ≤ (1 / 2 : ℝ) ^ a :=
        pow_le_pow_left₀ (by positivity) hbase_le a
      _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) ha_ge2
      _ < 1 / 2 := by norm_num
  rw [hexp_eq] at hstep1
  exact hstep1.trans_lt h_na_exp

/-- **Erdős's quantitative short-cycle and independent-set first-moment bound**: for `3 ≤ g`
and `1 ≤ k`, at the explicit parameters
`t = max (4 * g + 1) (2 * (4 * k) ^ (2 * g) * 2 ^ (2 * g + 1) * (2 * g + 1).factorial)`,
`u = 4 * k * t`, `M = t * u ^ (2 * g - 1)`, `n = 4 * k * M`, `a = M + 1`, and
`p = (u : ℝ) / (n : ℝ)`, the combined Bernoulli-weighted expectation of `2 / n` times the
short-cycle embedding count plus the `a`-independent-set count on
`(⊤ : SimpleGraph (Fin n)).edgeFinset` is strictly less than `1`. -/
theorem sum_bernoulliWeight_quantitative_alteration_lt_one {g k t u M n a : ℕ} {p : ℝ}
    (hg : 3 ≤ g) (hk : 1 ≤ k)
    (ht : t = max (4 * g + 1)
      (2 * (4 * k) ^ (2 * g) * 2 ^ (2 * g + 1) * (2 * g + 1).factorial))
    (hu : u = 4 * k * t) (hM : M = t * u ^ (2 * g - 1))
    (hn : n = 4 * k * M) (ha : a = M + 1) (hp : p = (u : ℝ) / (n : ℝ)) :
    (2 / (n : ℝ)) *
        (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
          Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
            ((∑ m ∈ Finset.Ico 3 g,
              #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ)) +
      (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
          (#{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
            (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ)) < 1 := by
  have ht_ge1 : 4 * g + 1 ≤ t := ht ▸ le_max_left _ _
  have ht_ge2 : 2 * (4 * k) ^ (2 * g) * 2 ^ (2 * g + 1) * (2 * g + 1).factorial ≤ t :=
    ht ▸ le_max_right _ _
  have hcyc := quantitative_shortCycleCopies_lt_half hg hk ht_ge1 hu hM hn hp
  have hind := quantitative_indepSets_lt_half hg hk (by omega) ht_ge2 hu hM hn ha hp
  simp only [shortCycleCopyCount, indepSetCount, Nat.cast_sum] at hcyc hind
  linarith

private lemma exists_edgeSampleGraph_of_sum_lt_one {g n a : ℕ} {p : ℝ}
    (hn_pos : 1 ≤ n) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (hlt : (2 / (n : ℝ)) *
        (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
          Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
            (shortCycleCopyCount n g A : ℝ)) +
      (∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
        Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
          (indepSetCount n a A : ℝ)) < 1) :
    ∃ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      (∀ m (hm : 3 ≤ m), m < g → ∀ f : Copy (cycleGraph m) G, f ⟨0, by omega⟩ ∈ U) ∧
      2 * #U < n ∧
      G.IndepSetFree a := by
  have hn_cast_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  let φ : Finset (Sym2 (Fin n)) → ℝ := fun A ↦
    (2 / (n : ℝ)) * (shortCycleCopyCount n g A : ℝ) + (indepSetCount n a A : ℝ)
  have hsum_φ : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A < 1 := by
    have hsplit : ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * φ A =
        (2 / (n : ℝ)) *
          (∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (shortCycleCopyCount n g A : ℝ)) +
          ∑ A ∈ E.powerset, Finset.bernoulliWeight p E A * (indepSetCount n a A : ℝ) := by
      simp_rw [φ, mul_add, sum_add_distrib, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    exact hsplit.trans_lt hlt
  obtain ⟨A, _, hφA⟩ := Finset.exists_mem_powerset_lt_of_sum_bernoulliWeight_lt hp₀ hp₁ E hsum_φ
  have hcyc_nonneg : (0 : ℝ) ≤ (2 / (n : ℝ)) * (shortCycleCopyCount n g A : ℝ) := by positivity
  have hind_zero : indepSetCount n a A = 0 := by
    by_contra hne
    have h1_cast : (1 : ℝ) ≤ (indepSetCount n a A : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    dsimp only [φ] at hφA; linarith
  have h2cyc_lt_n : 2 * shortCycleCopyCount n g A < n := by
    have hind_cast : (indepSetCount n a A : ℝ) = 0 := by simp [hind_zero]
    dsimp only [φ] at hφA
    rw [hind_cast, add_zero, div_mul_eq_mul_div, div_lt_one hn_cast_pos] at hφA
    exact_mod_cast hφA
  let U : Finset (Fin n) :=
    (Finset.Ico 3 g).biUnion fun m ↦
      if hm : 3 ≤ m then
        ({emb : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map emb) ⊆ A} :
          Finset (Fin m ↪ Fin n)).image (fun emb ↦ emb ⟨0, by omega⟩)
      else ∅
  have hU_card : #U ≤ shortCycleCopyCount n g A := by
    rw [shortCycleCopyCount]
    refine card_biUnion_le.trans (sum_le_sum fun m hm ↦ ?_)
    have hm3 : 3 ≤ m := (mem_Ico.mp hm).1
    simp only [hm3, ↓reduceDIte]; exact card_image_le
  refine ⟨edgeSampleGraph A, U, ?_, by omega, ?_⟩
  · intro m hm3 hmg f
    rw [mem_biUnion]
    refine ⟨m, mem_Ico.mpr ⟨hm3, hmg⟩, ?_⟩
    simp only [hm3, ↓reduceDIte]
    exact mem_image.mpr ⟨f.toEmbedding, copy_cycleGraph_mem_filter_edgeSampleGraph f, rfl⟩
  · intro S hS
    rw [isNIndepSet_iff] at hS
    have hpos : 0 < indepSetCount n a A := card_pos.mpr
      ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ S, hS.2⟩, hS.1⟩⟩
    omega

/-- **Erdős's quantitative short-cycle and independence alteration witness**: for any target girth
`3 ≤ g` and multiplicity factor `1 ≤ k`, there exist dimensions `1 ≤ n` and `2 ≤ a`, a simple graph
`G : SimpleGraph (Fin n)`, and a vertex subset `U : Finset (Fin n)` meeting the `0`-th vertex of
every copy of `SimpleGraph.cycleGraph m` (`3 ≤ m < g`) in `G`, satisfying `2 * #U < n`,
`2 * k * (a - 1) ≤ n`, and `G.IndepSetFree a`. -/
theorem exists_shortCycle_transversal_and_indepSetFree {g k : ℕ} (hg : 3 ≤ g) (hk : 1 ≤ k) :
    ∃ (n a : ℕ) (G : SimpleGraph (Fin n)) (U : Finset (Fin n)),
      1 ≤ n ∧ 2 ≤ a ∧
      (∀ m (hm : 3 ≤ m), m < g → ∀ f : Copy (cycleGraph m) G, f ⟨0, by omega⟩ ∈ U) ∧
      2 * #U < n ∧
      2 * k * (a - 1) ≤ n ∧
      G.IndepSetFree a := by
  obtain ⟨t, ht⟩ : ∃ t, t = max (4 * g + 1)
    (2 * (4 * k) ^ (2 * g) * 2 ^ (2 * g + 1) * (2 * g + 1).factorial) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 4 * k * t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = t * u ^ (2 * g - 1) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = 4 * k * M := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = M + 1 := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (u : ℝ) / (n : ℝ) := ⟨_, rfl⟩
  have ht_pos : 1 ≤ t := ht ▸ (by omega : 1 ≤ 4 * g + 1).trans (le_max_left _ _)
  obtain ⟨-, hn_pos, ha_ge2, hp₀, hp₁⟩ := quantitative_param_props hg hk ht_pos hu hM hn ha hp
  have hlt := sum_bernoulliWeight_quantitative_alteration_lt_one hg hk ht hu hM hn ha hp
  obtain ⟨G, U, hU, h2U, hind⟩ := exists_edgeSampleGraph_of_sum_lt_one hn_pos hp₀ hp₁
    (by simpa only [shortCycleCopyCount, indepSetCount, Nat.cast_sum] using hlt)
  refine ⟨n, a, G, U, hn_pos, ha_ge2, hU, h2U, ?_, hind⟩
  rw [show a - 1 = M by omega, hn]; nlinarith

end QuantitativeAlteration

end SimpleGraph

end
