module

public import PaperLib.Combinatorics.OrderedGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Regularity.Graph.SeededRegularity
import TauCeti.Combinatorics.Regularity.Partition.Equitabilise
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Order.Partition.Finpartition

/-!
# Slicing Lemma, Multipartite Degree-Form Regularity, Reduced Graphs, and the Key Lemma

Four core tools of the dense graph regularity method on canonical `Mathlib`/`TauCeti`/`PaperLib`
simple-graph carriers:
1. **Slicing Lemma & degree-exception bounds**: subsets `A' ⊆ A`, `B' ⊆ B` of relative size
   `≥ α ≥ ε` in an `ε`-uniform pair preserve density up to `< ε` and are `max (ε / α) (2 * ε)`-
   uniform; fewer than `ε * |A|` vertices of `A` deviate below `(d - ε)|B|` or above `(d + ε)|B|`.
2. **Multipartite degree-form regularity lemma**: every sufficiently large nearly balanced
   `t`-partite graph (`t ≥ 2`) admits `G' ≤ G` and partitions of each `W_i` into `W0_i`
   (`|W0_i| ≤ ε n / t`) and `ℓ ∈ [ℓ₀, L₀]` equal-size clusters `C_{i, j}` (`m > 0`), losing
   `≤ (d + ε) n` degree per vertex with every cluster pair `(ε, d)`-regular or edgeless.
3. **Multipartite reduced graph & minimum-degree inheritance**: `multipartiteReducedGraph` on
   `Fin t × Fin ℓ` is `t`-partite when `d > 0` and inherits `minDegree ≥ (k - 2 ε - d) (t * ℓ)`.
4. **Komlós–Simonovits Key Lemma & ordered-graph corollaries**: lower bounds `(ε₀ * q) ^ h` on
   injective partite embeddings, `(ε₀ * q) ^ h / h!` on vertex-image sets, and `(ε₀ * q) ^ h / h!`
   on `h`-element vertex sets spanning `SimpleGraph.OrderedCopy`s across strictly ordered blocks.

## Main declarations

* `SimpleGraph.abs_edgeDensity_sub_lt_of_isUniform`,
  `SimpleGraph.IsUniform.slicing`, `SimpleGraph.card_filter_card_filter_adj_le_lt_of_isUniform`,
  `SimpleGraph.card_filter_card_filter_adj_lt_lt_of_isUniform`,
  `SimpleGraph.card_filter_card_filter_adj_ge_lt_of_isUniform`,
  `SimpleGraph.card_filter_degree_le_lt_of_isUniform`,
  `SimpleGraph.card_filter_degree_lt_lt_of_isUniform`,
  `SimpleGraph.card_filter_degree_ge_lt_of_isUniform`,
  `SimpleGraph.card_filter_degree_gt_lt_of_isUniform`.
* `SimpleGraph.multipartite_regularity_degree_form`, `SimpleGraph.multipartiteReducedGraph`,
  `SimpleGraph.multipartiteReducedGraph_adj_iff`,
  `SimpleGraph.multipartiteReducedGraph_ne_fst_of_adj`,
  `SimpleGraph.degree_multipartiteReducedGraph_ge`,
  `SimpleGraph.minDegree_multipartiteReducedGraph_ge`.
* `SimpleGraph.partiteEmbeddings`, `SimpleGraph.partiteEmbeddings_def`,
  `SimpleGraph.mem_partiteEmbeddings`, `SimpleGraph.card_partiteEmbeddings_ge_of_isUniform`,
  `SimpleGraph.card_image_sets_ge_of_key_lemma`,
  `SimpleGraph.card_orderedCopy_sets_ge_of_key_lemma`,
  `SimpleGraph.card_completePartite_orderedSets_ge_of_isUniform`.
* `SimpleGraph.slicing_completeBipartite_two_two_witness`, `SimpleGraph.key_lemma_k4_edge_witness`,
  `SimpleGraph.multipartiteReducedGraph_completeBipartite_two_two_witness`.

## References

* Andrea Freschi, Andrew Treglown, *Dirac-type results for tilings and coverings in ordered
  graphs*, arXiv:2112.02909 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Finset Finpartition Function
namespace SimpleGraph

/-! ### Section 1: Slicing Lemma and Degree Exception Bounds in Regular Pairs -/
section SlicingAndDegreeBounds
variable {α 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  {G : SimpleGraph α} [DecidableRel G.Adj]

/-- **Density stability under slicing.** In an `ε`-uniform pair `(A, B)`, subsets `A' ⊆ A`,
`B' ⊆ B` of relative size `≥ α_s ≥ ε` have edge density strictly within `ε` of `G.edgeDensity A B`.
-/
theorem abs_edgeDensity_sub_lt_of_isUniform {A B A' B' : Finset α} {ε α_s : 𝕜}
    (hG : G.IsUniform ε A B) (hα : ε ≤ α_s) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hcA : α_s * (#A : 𝕜) ≤ #A') (hcB : α_s * (#B : 𝕜) ≤ #B') :
    |(G.edgeDensity A' B' : 𝕜) - (G.edgeDensity A B : 𝕜)| < ε :=
  hG hA' hB'
    ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans hcA))
    ((mul_comm _ _).le.trans ((mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)).trans hcB))

/-- **Slicing Lemma.** If `(A, B)` is `ε`-uniform in `G`, `ε ≤ α_s`, and `A' ⊆ A`, `B' ⊆ B` satisfy
`|A'| ≥ α_s * |A|` and `|B'| ≥ α_s * |B|`, then `(A', B')` is `max (ε / α_s) (2 * ε)`-uniform. -/
theorem IsUniform.slicing {A B A' B' : Finset α} {ε α_s : 𝕜}
    (hG : G.IsUniform ε A B) (hα : ε ≤ α_s) (hA' : A' ⊆ A) (hB' : B' ⊆ B)
    (hcA : α_s * (#A : 𝕜) ≤ #A') (hcB : α_s * (#B : 𝕜) ≤ #B') :
    G.IsUniform (max (ε / α_s) (2 * ε)) A' B' := by
  have hε := hG.pos; have hα_pos := hε.trans_le hα
  intro X hX Y hY hcX hcY
  have hbig : ∀ {S S' T : Finset α}, α_s * (#S : 𝕜) ≤ #S' →
      (#S' : 𝕜) * max (ε / α_s) (2 * ε) ≤ #T → (#S : 𝕜) * ε ≤ #T := fun h1 h2 ↦
    ((by field_simp : (#_ : 𝕜) * ε = (α_s * #_) * (ε / α_s)).le.trans <|
      (mul_le_mul_of_nonneg_right h1 (by positivity)).trans <|
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)).trans h2)
  have hXY := hG (hX.trans hA') (hY.trans hB') (hbig hcA hcX) (hbig hcB hcY)
  have hA'B' := abs_edgeDensity_sub_lt_of_isUniform hG hα hA' hB' hcA hcB
  have htri := abs_sub_le (G.edgeDensity X Y : 𝕜) (G.edgeDensity A B : 𝕜) (G.edgeDensity A' B' : 𝕜)
  rw [abs_sub_comm (G.edgeDensity A B : 𝕜)] at htri
  exact (htri.trans_lt (add_lt_add hXY hA'B')).trans_le
    ((two_mul ε).symm.le.trans (le_max_right _ _))

private lemma card_interedges_eq_sum_card_filter (A B : Finset α) :
    #(G.interedges A B) = ∑ v ∈ A, #(B.filter (G.Adj v)) := by
  rw [interedges, Rel.interedges, card_filter, sum_product]
  exact sum_congr rfl fun v _ ↦ (card_filter _ _).symm

private lemma card_mul_card_mul_edgeDensity_field (A B : Finset α) :
    (#A : 𝕜) * (#B : 𝕜) * (G.edgeDensity A B : 𝕜) = #(G.interedges A B) := by
  simpa only [Rat.cast_mul, Rat.cast_natCast] using
    congrArg (Rat.cast : ℚ → 𝕜) (G.card_mul_card_mul_edgeDensity A B)

private lemma card_filter_adj_le_subset_lt_of_isUniform {A B B' : Finset α} {ε d : 𝕜}
    (hG : G.IsUniform ε A B) (hd : d ≤ (G.edgeDensity A B : 𝕜)) (hA : A.Nonempty)
    (hB'ne : B'.Nonempty) (hB'sub : B' ⊆ B) (hB'card : (#B : 𝕜) * ε ≤ (#B' : 𝕜)) :
    (#(A.filter fun v ↦ (#(B'.filter (G.Adj v)) : 𝕜) ≤ (d - ε) * (#B' : 𝕜)) : 𝕜) <
      ε * (#A : 𝕜) := by
  set L := A.filter fun v ↦ (#(B'.filter (G.Adj v)) : 𝕜) ≤ (d - ε) * (#B' : 𝕜)
  by_contra hge; push Not at hge
  have hLpos : (0 : 𝕜) < #L := lt_of_lt_of_le (mul_pos hG.pos (Nat.cast_pos.2 hA.card_pos)) hge
  have hunif := hG (filter_subset _ A) hB'sub (by linarith) hB'card
  have hsum : (#L : 𝕜) * (#B' : 𝕜) * (G.edgeDensity L B' : 𝕜) ≤
      (#L : 𝕜) * ((d - ε) * (#B' : 𝕜)) := by
    rw [card_mul_card_mul_edgeDensity_field, card_interedges_eq_sum_card_filter, Nat.cast_sum,
      ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun v hv ↦ (mem_filter.1 hv).2
  have hdens : (G.edgeDensity L B' : 𝕜) ≤ d - ε := le_of_mul_le_mul_left
    (by linarith : (#L : 𝕜) * (#B' : 𝕜) * (G.edgeDensity L B' : 𝕜) ≤ (#L : 𝕜) * (#B' : 𝕜) * (d - ε))
    (mul_pos hLpos (Nat.cast_pos.2 hB'ne.card_pos))
  linarith [(abs_lt.mp hunif).1]

/-- **Low-degree exception bound (`filter`, `≤`).** Fewer than `ε * |A|` vertices of `A` have at
most `(d - ε) * |B|` neighbors in `B` when `(A, B)` is `ε`-uniform and `d ≤ G.edgeDensity A B`. -/
theorem card_filter_card_filter_adj_le_lt_of_isUniform {A B : Finset α} {ε d : 𝕜}
    (hG : G.IsUniform ε A B) (hd : d ≤ (G.edgeDensity A B : 𝕜)) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (#(A.filter fun v ↦ (#(B.filter (G.Adj v)) : 𝕜) ≤ (d - ε) * (#B : 𝕜)) : 𝕜) < ε * (#A : 𝕜) := by
  by_cases hε1 : 1 < ε
  · exact (Nat.cast_le.2 (card_filter_le _ _)).trans_lt
      (by simpa [one_mul] using mul_lt_mul_of_pos_right hε1 (Nat.cast_pos.2 hA.card_pos))
  · push Not at hε1; exact card_filter_adj_le_subset_lt_of_isUniform hG hd hA hB Subset.rfl
      (by simpa [mul_one] using mul_le_mul_of_nonneg_left hε1 (Nat.cast_nonneg (α := 𝕜) #B))

/-- **Low-degree exception bound (`filter`, `<`).** -/
theorem card_filter_card_filter_adj_lt_lt_of_isUniform {A B : Finset α} {ε d : 𝕜}
    (hG : G.IsUniform ε A B) (hd : d ≤ (G.edgeDensity A B : 𝕜)) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (#(A.filter fun v ↦ (#(B.filter (G.Adj v)) : 𝕜) < (d - ε) * (#B : 𝕜)) : 𝕜) < ε * (#A : 𝕜) :=
  lt_of_le_of_lt (Nat.cast_le.2 (card_le_card (monotone_filter_right A fun _ _ h ↦ h.le)))
    (card_filter_card_filter_adj_le_lt_of_isUniform hG hd hA hB)

/-- **High-degree exception bound (`filter`, `≤`).** Fewer than `ε * |A|` vertices of `A` have at
least `(d + ε) * |B|` neighbors in `B` when `(A, B)` is `ε`-uniform and `G.edgeDensity A B ≤ d`. -/
theorem card_filter_card_filter_adj_ge_lt_of_isUniform {A B : Finset α} {ε d : 𝕜}
    (hG : G.IsUniform ε A B) (hd : (G.edgeDensity A B : 𝕜) ≤ d) (hA : A.Nonempty)
    (hB : B.Nonempty) :
    (#(A.filter fun v ↦ (d + ε) * (#B : 𝕜) ≤ (#(B.filter (G.Adj v)) : 𝕜)) : 𝕜) < ε * (#A : 𝕜) := by
  set U := A.filter fun v ↦ (d + ε) * (#B : 𝕜) ≤ (#(B.filter (G.Adj v)) : 𝕜)
  by_cases hε1 : 1 < ε
  · exact (Nat.cast_le.2 (card_filter_le _ _)).trans_lt
      (by simpa [one_mul] using mul_lt_mul_of_pos_right hε1 (Nat.cast_pos.2 hA.card_pos))
  · push Not at hε1; by_contra hge; push Not at hge
    have hUpos : (0 : 𝕜) < #U := lt_of_lt_of_le (mul_pos hG.pos (Nat.cast_pos.2 hA.card_pos)) hge
    have hBpos : (0 : 𝕜) < #B := Nat.cast_pos.2 hB.card_pos
    have hunif := hG (filter_subset _ A) Subset.rfl (by linarith)
      (by simpa [mul_one] using mul_le_mul_of_nonneg_left hε1 hBpos.le)
    have hsum : (#U : 𝕜) * ((d + ε) * (#B : 𝕜)) ≤
        (#U : 𝕜) * (#B : 𝕜) * (G.edgeDensity U B : 𝕜) := by
      rw [card_mul_card_mul_edgeDensity_field, card_interedges_eq_sum_card_filter, Nat.cast_sum,
        ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun v hv ↦ (mem_filter.1 hv).2
    have hdens : d + ε ≤ (G.edgeDensity U B : 𝕜) := le_of_mul_le_mul_left
      (by linarith : (#U : 𝕜) * (#B : 𝕜) * (d + ε) ≤ (#U : 𝕜) * (#B : 𝕜) * (G.edgeDensity U B : 𝕜))
      (mul_pos hUpos hBpos)
    linarith [(abs_lt.mp hunif).2]

section NeighborFinsetDegreeBounds
variable [Fintype α] [DecidableEq α] {A B : Finset α} {ε d : 𝕜}

private lemma neighborFinset_inter_eq_filter (v : α) (B : Finset α) :
    G.neighborFinset v ∩ B = B.filter (G.Adj v) := by ext y; simp [and_comm]

/-- **Low-degree exception bound (`neighborFinset`, `≤`).** -/
theorem card_filter_degree_le_lt_of_isUniform (hG : G.IsUniform ε A B)
    (hd : d ≤ (G.edgeDensity A B : 𝕜)) (hA : A.Nonempty) (hB : B.Nonempty) :
    (#(A.filter fun v ↦ ((G.neighborFinset v ∩ B).card : 𝕜) ≤ (d - ε) * (#B : 𝕜)) : 𝕜) <
      ε * (#A : 𝕜) := by
  simpa [neighborFinset_inter_eq_filter] using
    card_filter_card_filter_adj_le_lt_of_isUniform hG hd hA hB

/-- **Low-degree exception bound (`neighborFinset`, `<`).** -/
theorem card_filter_degree_lt_lt_of_isUniform (hG : G.IsUniform ε A B)
    (hd : d ≤ (G.edgeDensity A B : 𝕜)) (hA : A.Nonempty) (hB : B.Nonempty) :
    (#(A.filter fun v ↦ ((G.neighborFinset v ∩ B).card : 𝕜) < (d - ε) * (#B : 𝕜)) : 𝕜) <
      ε * (#A : 𝕜) := by
  simpa [neighborFinset_inter_eq_filter] using
    card_filter_card_filter_adj_lt_lt_of_isUniform hG hd hA hB

/-- **High-degree exception bound (`neighborFinset`, `≤`).** -/
theorem card_filter_degree_ge_lt_of_isUniform (hG : G.IsUniform ε A B)
    (hd : (G.edgeDensity A B : 𝕜) ≤ d) (hA : A.Nonempty) (hB : B.Nonempty) :
    (#(A.filter fun v ↦ (d + ε) * (#B : 𝕜) ≤ ((G.neighborFinset v ∩ B).card : 𝕜)) : 𝕜) <
      ε * (#A : 𝕜) := by
  simpa [neighborFinset_inter_eq_filter] using
    card_filter_card_filter_adj_ge_lt_of_isUniform hG hd hA hB

/-- **High-degree exception bound (`neighborFinset`, `<`).** -/
theorem card_filter_degree_gt_lt_of_isUniform (hG : G.IsUniform ε A B)
    (hd : (G.edgeDensity A B : 𝕜) ≤ d) (hA : A.Nonempty) (hB : B.Nonempty) :
    (#(A.filter fun v ↦ (d + ε) * (#B : 𝕜) < ((G.neighborFinset v ∩ B).card : 𝕜)) : 𝕜) <
      ε * (#A : 𝕜) :=
  lt_of_le_of_lt (Nat.cast_le.2 (card_le_card (monotone_filter_right A fun _ _ h ↦ h.le)))
    (card_filter_degree_ge_lt_of_isUniform hG hd hA hB)

end NeighborFinsetDegreeBounds
end SlicingAndDegreeBounds

/-! ### Section 2: Multipartite Degree-Form Regularity Lemma -/

section MultipartiteRegularity

private lemma card_bounds_of_nearly_balanced {V : Type*} [Fintype V] [DecidableEq V] {t : ℕ}
    {W : Fin t → Finset V} (hdisj : (Set.univ : Set (Fin t)).PairwiseDisjoint W)
    (hunion : Finset.univ.biUnion W = Finset.univ) (hbal : ∀ i j : Fin t, #(W i) ≤ #(W j) + 1)
    (i : Fin t) : Fintype.card V / t ≤ #(W i) := by
  have hsum : ∑ j : Fin t, #(W j) = Fintype.card V := by
    rw [← card_biUnion (fun a _ b _ hab ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hab),
      hunion, card_univ]
  by_contra hlt; push Not at hlt
  have h1 : ∑ j : Fin t, #(W j) < t * (Fintype.card V / t) := by
    simpa [sum_const, Fintype.card_fin] using
      sum_lt_sum (f := fun j ↦ #(W j)) (g := fun _ ↦ Fintype.card V / t)
        (fun j _ ↦ by have := hbal j i; omega) ⟨i, mem_univ i, hlt⟩
  have := Nat.mul_div_le (Fintype.card V) t; omega

private lemma card_bad_clusters_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finpartition (univ : Finset V))
    {δ : ℝ} (hδ : 0 < δ) (hQunif : Q.IsUniform G (δ ^ 2)) (hMpos : 0 < #Q.parts) :
    (#(Q.parts.filter fun A ↦ δ * (#Q.parts : ℝ) <
        (#(Q.parts.filter fun B ↦ B ≠ A ∧ ¬G.IsUniform (δ ^ 2) A B) : ℝ)) : ℝ) ≤
      δ * (#Q.parts : ℝ) := by
  set Bad := Q.parts.filter fun A ↦
    δ * (#Q.parts : ℝ) < (#(Q.parts.filter fun B ↦ B ≠ A ∧ ¬G.IsUniform (δ ^ 2) A B) : ℝ)
  set M := #Q.parts
  have hsum_nu : ∑ A ∈ Q.parts, #(Q.parts.filter fun B ↦ B ≠ A ∧ ¬G.IsUniform (δ ^ 2) A B) =
      #(Q.nonUniforms G (δ ^ 2)) := by
    have hnu : Q.nonUniforms G (δ ^ 2) =
        (Q.parts ×ˢ Q.parts).filter fun p ↦ p.2 ≠ p.1 ∧ ¬G.IsUniform (δ ^ 2) p.1 p.2 := by
      ext ⟨A, B⟩; simp [Finpartition.mk_mem_nonUniforms, ne_comm, and_assoc]
    rw [hnu, card_filter, sum_product]; exact sum_congr rfl fun A _ ↦ by rw [card_filter]
  have h1 : (#Bad : ℝ) * (δ * M) ≤ (#(Q.nonUniforms G (δ ^ 2)) : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact (sum_le_sum fun A hA ↦ (mem_filter.1 hA).2.le).trans
      ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq
        (by rw [← Nat.cast_sum, hsum_nu]))
  have h2 : (#(Q.nonUniforms G (δ ^ 2)) : ℝ) ≤ (δ * M) * (δ * M) := by
    have hM1 : ((M * (M - 1) : ℕ) : ℝ) ≤ (M : ℝ) * (M : ℝ) := by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (Nat.sub_le M 1)) (Nat.cast_nonneg _)
    exact hQunif.trans ((mul_le_mul_of_nonneg_right hM1 (sq_nonneg δ)).trans_eq (by ring))
  exact le_of_mul_le_mul_right (h1.trans h2) (mul_pos hδ (Nat.cast_pos.2 hMpos))

private lemma card_sparse_high_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : Finpartition (univ : Finset V))
    {ε₁ d : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1) (hd0 : 0 ≤ d) {A : Finset V} (hA : A ∈ Q.parts) :
    (#(A.filter fun x ↦ (d + 2 * ε₁) * (Fintype.card V : ℝ) <
        ∑ B ∈ Q.parts.filter (fun B ↦
          B ≠ A ∧ G.IsUniform ε₁ A B ∧ (G.edgeDensity A B : ℝ) < d + ε₁),
          ((G.neighborFinset x ∩ B).card : ℝ)) : ℝ) < ε₁ * (#A : ℝ) := by
  classical
  set F := Q.parts.filter fun B ↦
    B ≠ A ∧ G.IsUniform ε₁ A B ∧ (G.edgeDensity A B : ℝ) < d + ε₁
  set S := A.filter fun x ↦
    (d + 2 * ε₁) * (Fintype.card V : ℝ) < ∑ B ∈ F, ((G.neighborFinset x ∩ B).card : ℝ)
  by_contra hge; push Not at hge
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le
    (mul_pos hε₁ (Nat.cast_pos.2 (Q.nonempty_of_mem_parts hA).card_pos)) hge
  have hFsub : F ⊆ Q.parts := filter_subset _ Q.parts
  have hupper : ∑ x ∈ S, ∑ B ∈ F, ((G.neighborFinset x ∩ B).card : ℝ) ≤
      (#S : ℝ) * ((d + 2 * ε₁) * (Fintype.card V : ℝ)) := by
    rw [sum_comm]
    have hB_bound : ∀ B ∈ F, ∑ x ∈ S, ((G.neighborFinset x ∩ B).card : ℝ) ≤
        (#S : ℝ) * (#B : ℝ) * (d + 2 * ε₁) := fun B hB ↦ by
      have ⟨_, hunif, hdens⟩ := (mem_filter.1 hB).2
      have hSB := hunif (filter_subset _ A) Subset.rfl (by linarith)
        (by simpa [mul_one] using mul_le_mul_of_nonneg_left hε₁1 (Nat.cast_nonneg (α := ℝ) #B))
      simp_rw [neighborFinset_inter_eq_filter]
      rw [← Nat.cast_sum, ← card_interedges_eq_sum_card_filter,
        ← card_mul_card_mul_edgeDensity_field (𝕜 := ℝ) (G := G) S B]
      exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp hSB).2]) (by positivity)
    have hsumB : ∑ B ∈ F, (#B : ℝ) ≤ (Fintype.card V : ℝ) := by
      have hle := sum_le_sum_of_subset (f := Finset.card) hFsub
      rw [Q.sum_card_parts, card_univ] at hle; exact_mod_cast hle
    exact (sum_le_sum hB_bound).trans <|
      (by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring :
        ∑ B ∈ F, (#S : ℝ) * (#B : ℝ) * (d + 2 * ε₁) =
          (#S : ℝ) * (d + 2 * ε₁) * ∑ B ∈ F, (#B : ℝ)).le.trans <|
        (mul_le_mul_of_nonneg_left hsumB (by positivity)).trans_eq (by ring)
  have hlower : (#S : ℝ) * ((d + 2 * ε₁) * (Fintype.card V : ℝ)) <
      ∑ x ∈ S, ∑ B ∈ F, ((G.neighborFinset x ∩ B).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.1 (Nat.cast_pos.1 hSpos)) fun x hx ↦ (mem_filter.1 hx).2
  linarith

private lemma edgeDensity_congr_of_adj_iff {V : Type*} {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {A B : Finset V}
    (h : ∀ u ∈ A, ∀ v ∈ B, G'.Adj u v ↔ G.Adj u v) : G'.edgeDensity A B = G.edgeDensity A B := by
  have hinter : G'.interedges A B = G.interedges A B := by
    ext ⟨u, v⟩; simp only [mem_interedges_iff]
    exact and_congr_right fun hu ↦ and_congr_right fun hv ↦ h u hu v hv
  simp [edgeDensity_def, hinter]

private lemma isUniform_congr_of_adj_iff {V : Type*} {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {A B : Finset V} {ε : ℝ}
    (h : ∀ u ∈ A, ∀ v ∈ B, G'.Adj u v ↔ G.Adj u v) : G'.IsUniform ε A B ↔ G.IsUniform ε A B := by
  have hbase := edgeDensity_congr_of_adj_iff h
  refine ⟨fun hu s hs t ht hsc htc ↦ ?_, fun hu s hs t ht hsc htc ↦ ?_⟩ <;>
  · have hst := edgeDensity_congr_of_adj_iff fun u hu' v hv' ↦ h u (hs hu') v (ht hv')
    simpa [hst, hbase] using hu hs ht hsc htc

private lemma exists_balanced_regular_partition_refining {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t k₀ : ℕ} {ε₁ : ℝ} (ht_pos : 0 < t)
    (hk₀_pos : 0 < k₀) (hε₁_pos : 0 < ε₁) (W : Fin t → Finset V)
    (hW_disj : (Set.univ : Set (Fin t)).PairwiseDisjoint W)
    (hW_union : Finset.univ.biUnion W = Finset.univ)
    (hW_bal : ∀ i j : Fin t, #(W i) ≤ #(W j) + 1)
    (hn : TauCeti.nestedRefinementBound ε₁ (k₀ * t) *
      (TauCeti.nestedRefinementBound ε₁ (k₀ * t) + 2) ≤ Fintype.card V) :
    ∃ (Q : Finpartition (univ : Finset V)) (q : ℕ),
      Q.IsEquipartition ∧ Q.IsUniform G ε₁ ∧
      k₀ * t ≤ #Q.parts ∧ #Q.parts ≤ TauCeti.nestedRefinementBound ε₁ (k₀ * t) ∧
      #Q.parts + 2 ≤ Fintype.card V / #Q.parts ∧
      (∀ i : Fin t, #{A ∈ Q.parts | A ⊆ W i} = q) ∧ t * q = #Q.parts ∧
      (∀ i : Fin t, ∑ A ∈ Q.parts.filter (· ⊆ W i), #A = #(W i)) := by
  classical
  set M₀ := TauCeti.nestedRefinementBound ε₁ (k₀ * t)
  have hM₀_ge : k₀ * t ≤ M₀ := TauCeti.le_nestedRefinementBound ε₁ (k₀ * t)
  have hM₀_pos : 0 < M₀ := (Nat.mul_pos hk₀_pos ht_pos).trans_le hM₀_ge
  have hM₀_le_n : M₀ ≤ Fintype.card V := (Nat.le_mul_of_pos_right M₀ (by omega)).trans hn
  have hW_ne : ∀ i : Fin t, (W i).Nonempty := fun i ↦ card_pos.1 <| lt_of_lt_of_le
    (Nat.div_pos ((Nat.le_mul_of_pos_left t hk₀_pos).trans (hM₀_ge.trans hM₀_le_n)) ht_pos)
    (card_bounds_of_nearly_balanced hW_disj hW_union hW_bal i)
  have hW_inj : Function.Injective W := fun i j hij ↦ by
    by_contra hne; have hdj : Disjoint (W i) (W j) := hW_disj (Set.mem_univ i) (Set.mem_univ j) hne
    rw [hij, disjoint_self] at hdj; exact (hW_ne j).ne_empty hdj
  let P_W : Finpartition (univ : Finset V) :=
    { parts := Finset.univ.image W
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.2 fun A hA B hB hne ↦ by
        obtain ⟨i, -, rfl⟩ := mem_image.1 hA; obtain ⟨j, -, rfl⟩ := mem_image.1 hB
        exact hW_disj (Set.mem_univ i) (Set.mem_univ j) fun hij ↦ hne (congrArg W hij)
      sup_parts := by
        ext x; simp only [mem_sup, mem_image, mem_univ, true_and, id_eq, iff_true]
        obtain ⟨i, -, hxi⟩ := mem_biUnion.1 (hW_union.symm ▸ mem_univ x); exact ⟨W i, ⟨i, rfl⟩, hxi⟩
      bot_notMem := by rw [mem_image]; rintro ⟨i, -, hi⟩; exact (hW_ne i).ne_empty hi }
  have hPW_card : #P_W.parts = t := by
    change #(Finset.univ.image W) = t
    rw [card_image_of_injective _ hW_inj, card_univ, Fintype.card_fin]
  have hPW_eq : P_W.IsEquipartition := fun A B hA hB ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hA; obtain ⟨j, -, rfl⟩ := mem_image.1 hB; exact hW_bal i j
  obtain ⟨P_seed, hPseed_eq, hPseed_card, hPseed_le, -⟩ :=
    hPW_eq.exists_refining_equipartition_card_eq_mul P_W le_rfl hk₀_pos.ne'
      (by rw [hPW_card, card_univ]; exact hM₀_ge.trans hM₀_le_n)
  rw [hPW_card] at hPseed_card
  obtain ⟨Q, hQ_le_seed, hQ_eq, hQ_unif, hQ_card⟩ :=
    G.exists_regular_exact_refining_equipartition P_seed hPseed_eq hε₁_pos
  rw [hPseed_card] at hQ_card; have hQ_le_PW : Q ≤ P_W := hQ_le_seed.trans hPseed_le
  set M := #Q.parts; set m₀ := Fintype.card V / M
  have hM_ge : k₀ * t ≤ M := hPseed_card ▸ Finpartition.card_mono hQ_le_seed
  have hM_pos : 0 < M := (Nat.mul_pos hk₀_pos ht_pos).trans_le hM_ge
  have hm₀_ge : M + 2 ≤ m₀ := (Nat.add_le_add_right hQ_card 2).trans
    (((Nat.le_div_iff_mul_le hM₀_pos).2 (by linarith)).trans (Nat.div_le_div_left hQ_card hM_pos))
  have hsum_i : ∀ i : Fin t, ∑ A ∈ Q.parts.filter (· ⊆ W i), #A = #(W i) := fun i ↦ by
    have hbiU := Finpartition.biUnion_filter_subset_eq_of_le hQ_le_PW
      (mem_image_of_mem W (mem_univ i))
    have hdisj : ((Q.parts.filter (· ⊆ W i)) : Set (Finset V)).PairwiseDisjoint id :=
      fun A hA C hC hne ↦ Q.disjoint (mem_filter.1 hA).1 (mem_filter.1 hC).1 hne
    simpa only [id] using (card_biUnion (t := id) hdisj).symm.trans (congrArg card hbiU)
  have hbounds : ∀ i : Fin t,
      #{A ∈ Q.parts | A ⊆ W i} * m₀ ≤ #(W i) ∧ #(W i) ≤ #{A ∈ Q.parts | A ⊆ W i} * (m₀ + 1) := by
    intro i; rw [← hsum_i i]; refine ⟨?_, ?_⟩
    · rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun A hA ↦ by
        simpa [m₀, M, card_univ] using hQ_eq.average_le_card_part (mem_filter.1 hA).1
    · rw [← smul_eq_mul, ← sum_const]; exact sum_le_sum fun A hA ↦ by
        simpa [m₀, M, card_univ] using hQ_eq.card_part_le_average_add_one (mem_filter.1 hA).1
  have hle : ∀ i j : Fin t, #{A ∈ Q.parts | A ⊆ W i} ≤ #{A ∈ Q.parts | A ⊆ W j} := by
    intro i j; by_contra hgt; push Not at hgt
    have hqj_le : #{A ∈ Q.parts | A ⊆ W j} ≤ M := card_filter_le _ _
    have hstep := (Nat.mul_le_mul_right m₀ hgt).trans
      ((hbounds i).1.trans ((hW_bal i j).trans (Nat.add_le_add_right (hbounds j).2 1)))
    have : m₀ ≤ #{A ∈ Q.parts | A ⊆ W j} + 1 := by nlinarith
    omega
  set q := #{A ∈ Q.parts | A ⊆ W ⟨0, ht_pos⟩}
  have hqi_eq : ∀ i : Fin t, #{A ∈ Q.parts | A ⊆ W i} = q := fun i ↦
    le_antisymm (hle i ⟨0, ht_pos⟩) (hle ⟨0, ht_pos⟩ i)
  have htq_eq_M : t * q = M := by
    have hcard_sum : ∑ i : Fin t, #{A ∈ Q.parts | A ⊆ W i} = M := by
      rw [← card_biUnion]
      · congr 1; ext A; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        refine ⟨fun ⟨_, hA, _⟩ ↦ hA, fun hA ↦ ?_⟩
        obtain ⟨B, hB, hAB⟩ := hQ_le_PW hA; obtain ⟨i, -, rfl⟩ := mem_image.1 hB; exact ⟨i, hA, hAB⟩
      · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]; intro A hAi hAj
        obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts (mem_filter.1 hAi).1
        exact Finset.disjoint_left.1 (hW_disj (Set.mem_univ i) (Set.mem_univ j) hij)
          ((mem_filter.1 hAi).2 hx) ((mem_filter.1 hAj).2 hx)
    simpa [hqi_eq, sum_const, Fintype.card_fin] using hcard_sum
  exact ⟨Q, q, hQ_eq, hQ_unif, hM_ge, hQ_card, hm₀_ge, hqi_eq, htq_eq_M, hsum_i⟩

private lemma exists_fin_inj_into_finset {β : Type*} {s : Finset β} {ℓ : ℕ}
    (hℓ : ℓ ≤ #s) : ∃ f : Fin ℓ → β, Function.Injective f ∧ ∀ j : Fin ℓ, f j ∈ s := by
  classical
  obtain ⟨u, hus, huc⟩ := exists_subset_card_eq hℓ
  let e : Fin ℓ ≃ u := (Fintype.equivFinOfCardEq (by simp [huc])).symm
  exact ⟨fun j ↦ (e j).val, fun a b hab ↦ e.injective (Subtype.ext hab),
    fun j ↦ hus (e j).property⟩

private lemma multipartite_exceptional_bound {t q ℓ m m₀ n M₀ : ℕ} {ε ε_eff ε₁ : ℝ}
    (ht_pos : 0 < t) (hε_eff_pos : 0 < ε_eff) (hε_eff_le : ε_eff ≤ ε) (hε₁_pos : 0 < ε₁)
    (hε₁_le : ε₁ ≤ ε_eff / 8) (hε₁_q : ε₁ ≤ 1 / 4) (hm₀_ge10 : 10 ≤ m₀) (htqm₀ : t * q * m₀ ≤ n)
    (htq_le : t * q ≤ M₀) (hn_eps : 16 * M₀ * (⌈1 / ε_eff⌉₊ + 1) ≤ n)
    (hℓ_lb : (1 - ε_eff / 8) * (q : ℝ) ≤ (ℓ : ℝ))
    (hm_lb : (1 - ε₁) * (m₀ : ℝ) - 1 ≤ (m : ℝ)) {w : ℕ} (hw_ub : w ≤ q * (m₀ + 1)) :
    (w : ℝ) - (ℓ : ℝ) * (m : ℝ) ≤ ε * (n : ℝ) / (t : ℝ) := by
  have hqm₀_le : (q : ℝ) * (m₀ : ℝ) ≤ (n : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [(by exact_mod_cast htqm₀ : (t : ℝ) * (q : ℝ) * (m₀ : ℝ) ≤ (n : ℝ))]
  have h2q_le : 2 * (q : ℝ) ≤ (ε_eff / 8) * ((n : ℝ) / (t : ℝ)) := by
    have h1 : 16 * (M₀ : ℝ) * (1 / ε_eff) ≤ (n : ℝ) := by
      have hceil : (1 / ε_eff : ℝ) ≤ (⌈1 / ε_eff⌉₊ : ℝ) + 1 := (Nat.le_ceil _).trans (by linarith)
      have hcast : ((16 * M₀ * (⌈1 / ε_eff⌉₊ + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_eps
      exact (by gcongr : 16 * (M₀ : ℝ) * (1 / ε_eff) ≤
        16 * (M₀ : ℝ) * ((⌈1 / ε_eff⌉₊ : ℝ) + 1)).trans (by push_cast at hcast; linarith)
    have hM_le_r : (t : ℝ) * (q : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast htq_le
    have hcancel : ε_eff * (16 * (M₀ : ℝ) * (1 / ε_eff)) = 16 * (M₀ : ℝ) := by field_simp
    have h16 : 16 * (M₀ : ℝ) ≤ ε_eff * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left h1 hε_eff_pos.le; linarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]; nlinarith
  have hm₀_r : (10 : ℝ) ≤ m₀ := by exact_mod_cast hm₀_ge10
  have hprod_lb := mul_le_mul hℓ_lb hm_lb (by nlinarith) (Nat.cast_nonneg (α := ℝ) ℓ)
  have hw_r : (w : ℝ) ≤ (q : ℝ) * ((m₀ : ℝ) + 1) := by exact_mod_cast hw_ub
  have hcoeff : (q : ℝ) * (m₀ : ℝ) * (ε_eff / 8 + ε₁ - (ε_eff / 8) * ε₁) ≤
      (q : ℝ) * (m₀ : ℝ) * (ε_eff / 4) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hnt : 0 ≤ (n : ℝ) / (t : ℝ) := by positivity
  rw [mul_div_assoc]; nlinarith

private lemma multipartite_degree_loss_le {V : Type*} [Fintype V] [DecidableEq V] {t ℓ : ℕ}
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (Q : Finpartition (univ : Finset V)) (W : Fin t → Finset V) (P C : Fin t → Fin ℓ → Finset V)
    {ε ε_eff δ_bad ε₁ d : ℝ} (hd0 : 0 ≤ d) (hε_eff_le : ε_eff ≤ ε) (hδ_pos : 0 < δ_bad)
    (h2δ : 2 * δ_bad ≤ ε_eff / 8) (h2ε₁ : 2 * ε₁ ≤ ε_eff / 8) (hQ_eq : Q.IsEquipartition)
    (hM_le_n : #Q.parts ≤ Fintype.card V) (hW_indep : ∀ i : Fin t, G.IsIndepSet (W i : Set V))
    (hP_Q : ∀ i j, P i j ∈ Q.parts) (hP_W : ∀ i j, P i j ⊆ W i)
    (hP_good : ∀ i j, (#(Q.parts.filter fun B ↦ B ≠ P i j ∧ ¬G.IsUniform ε₁ (P i j) B) : ℝ) ≤
      δ_bad * (#Q.parts : ℝ)) (hC_sub_P : ∀ i j, C i j ⊆ P i j)
    (hC_notS : ∀ i j, ∀ x ∈ C i j, ∑ B ∈ Q.parts.filter (fun B ↦
      B ≠ P i j ∧ G.IsUniform ε₁ (P i j) B ∧ (G.edgeDensity (P i j) B : ℝ) < d + ε₁),
      ((G.neighborFinset x ∩ B).card : ℝ) ≤ (d + 2 * ε₁) * (Fintype.card V : ℝ))
    (hC_disj : ∀ {i i' : Fin t} {j j' : Fin ℓ}, (i, j) ≠ (i', j') → Disjoint (C i j) (C i' j'))
    (hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧
      ∀ (i i' : Fin t) (j j' : Fin ℓ), u ∈ C i j → v ∈ C i' j' →
        G.IsUniform ε₁ (P i j) (P i' j') ∧ d + ε₁ ≤ (G.edgeDensity (P i j) (P i' j') : ℝ))
    (x : V) : (G.degree x : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤ (G'.degree x : ℝ) := by
  classical
  set n := Fintype.card V; set M := #Q.parts; set m₀ := n / M
  have hsub_nbr : G'.neighborFinset x ⊆ G.neighborFinset x := fun y hy ↦
    (G.mem_neighborFinset x y).2 ((hG'_adj x y).1 ((G'.mem_neighborFinset x y).1 hy)).1
  have hdeg_diff : (G.degree x : ℝ) - (G'.degree x : ℝ) =
      (#(G.neighborFinset x \ G'.neighborFinset x) : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree x, ← G'.card_neighborFinset_eq_degree x,
      card_sdiff_of_subset hsub_nbr, Nat.cast_sub (card_le_card hsub_nbr)]
  suffices hloss : (#(G.neighborFinset x \ G'.neighborFinset x) : ℝ) ≤ (d + ε) * (n : ℝ) by linarith
  by_cases hxC : ∃ (i : Fin t) (j : Fin ℓ), x ∈ C i j
  · obtain ⟨i, j, hxij⟩ := hxC
    set F_irr := Q.parts.filter fun B ↦ B ≠ P i j ∧ ¬G.IsUniform ε₁ (P i j) B
    set F_sp := Q.parts.filter fun B ↦
      B ≠ P i j ∧ G.IsUniform ε₁ (P i j) B ∧ (G.edgeDensity (P i j) B : ℝ) < d + ε₁
    have hcov : G.neighborFinset x \ G'.neighborFinset x ⊆
        F_irr.biUnion id ∪ F_sp.biUnion (fun B ↦ G.neighborFinset x ∩ B) := by
      intro y hy; rw [mem_sdiff, G.mem_neighborFinset, G'.mem_neighborFinset, hG'_adj] at hy
      have hfail : ¬ ∀ (a a' : Fin t) (b b' : Fin ℓ), x ∈ C a b → y ∈ C a' b' →
          G.IsUniform ε₁ (P a b) (P a' b') ∧
            d + ε₁ ≤ (G.edgeDensity (P a b) (P a' b') : ℝ) := fun hc ↦ hy.2 ⟨hy.1, hc⟩
      push Not at hfail; obtain ⟨a, a', b, b', hxab, hya'b', hbad⟩ := hfail
      obtain ⟨ha, hb⟩ := Prod.mk.inj (by
        by_contra hne; exact Finset.disjoint_left.1 (hC_disj hne) hxab hxij : (a, b) = (i, j))
      subst ha; subst hb
      have hBA : P a' b' ≠ P a b := fun hEq ↦ hW_indep a (hP_W a b (hC_sub_P a b hxij))
        (hP_W a b (by rw [← hEq]; exact hC_sub_P a' b' hya'b')) (G.ne_of_adj hy.1) hy.1
      rw [mem_union]
      by_cases hunif : G.IsUniform ε₁ (P a b) (P a' b')
      · exact Or.inr (mem_biUnion.2 ⟨P a' b', mem_filter.2 ⟨hP_Q a' b', hBA, hunif, hbad hunif⟩,
          mem_inter.2 ⟨(G.mem_neighborFinset x y).2 hy.1, hC_sub_P a' b' hya'b'⟩⟩)
      · exact Or.inl (mem_biUnion.2 ⟨P a' b', mem_filter.2 ⟨hP_Q a' b', hBA, hunif⟩,
          hC_sub_P a' b' hya'b'⟩)
    have hcard_union : (#(G.neighborFinset x \ G'.neighborFinset x) : ℝ) ≤
        ∑ B ∈ F_irr, (#B : ℝ) + ∑ B ∈ F_sp, ((G.neighborFinset x ∩ B).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have hFir_sum : ∑ B ∈ F_irr, (#B : ℝ) ≤ (ε_eff / 8) * (n : ℝ) := by
      have h1 : ∑ B ∈ F_irr, (#B : ℝ) ≤ (#F_irr : ℝ) * ((m₀ : ℝ) + 1) := by
        rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun B hB ↦ by
          simpa [m₀, M, card_univ] using Nat.cast_le (α := ℝ).2
            (hQ_eq.card_part_le_average_add_one (mem_filter.1 hB).1)
      have hMm₀ : (M : ℝ) * (m₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n M
      have hM_r : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hM_le_n
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (hP_good i j) (by positivity))
      nlinarith
    have := hC_notS i j x hxij; nlinarith
  · have hempty : G.neighborFinset x \ G'.neighborFinset x = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro y hy
      rw [mem_sdiff, G.mem_neighborFinset, G'.mem_neighborFinset, hG'_adj] at hy
      exact hy.2 ⟨hy.1, fun i _ j _ hxi _ ↦ absurd ⟨i, j, hxi⟩ hxC⟩
    rw [hempty, card_empty, Nat.cast_zero]; exact mul_nonneg (by linarith) (Nat.cast_nonneg _)

private lemma multipartite_pair_regular_or_empty {V : Type*} {t ℓ : ℕ}
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (P C : Fin t → Fin ℓ → Finset V) {ε ε₁ d : ℝ}
    (hε₁_half : ε₁ ≤ 1 / 2) (h2ε₁ : 2 * ε₁ ≤ ε) (hC_sub_P : ∀ i j, C i j ⊆ P i j)
    (hC_half : ∀ i j, (1 / 2 : ℝ) * (#(P i j) : ℝ) ≤ #(C i j))
    (hC_disj : ∀ {i i' : Fin t} {j j' : Fin ℓ}, (i, j) ≠ (i', j') → Disjoint (C i j) (C i' j'))
    (hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧
      ∀ (i i' : Fin t) (j j' : Fin ℓ), u ∈ C i j → v ∈ C i' j' →
        G.IsUniform ε₁ (P i j) (P i' j') ∧ d + ε₁ ≤ (G.edgeDensity (P i j) (P i' j') : ℝ))
    (i i' : Fin t) (j j' : Fin ℓ) :
    (G'.IsUniform ε (C i j) (C i' j') ∧ d ≤ (G'.edgeDensity (C i j) (C i' j') : ℝ)) ∨
      (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G'.Adj u v) := by
  by_cases hgood : G.IsUniform ε₁ (P i j) (P i' j') ∧
      d + ε₁ ≤ (G.edgeDensity (P i j) (P i' j') : ℝ)
  · left
    have hadj_iff : ∀ u ∈ C i j, ∀ v ∈ C i' j', G'.Adj u v ↔ G.Adj u v := fun u hu v hv ↦
      ⟨fun h ↦ ((hG'_adj u v).1 h).1, fun huv ↦ (hG'_adj u v).2 ⟨huv, fun a a' b b' hua hva' ↦ by
        obtain ⟨ha, hb⟩ := Prod.mk.inj (by
          by_contra hne; exact Finset.disjoint_left.1 (hC_disj hne) hua hu : (a, b) = (i, j))
        obtain ⟨ha', hb'⟩ := Prod.mk.inj (by
          by_contra hne; exact Finset.disjoint_left.1 (hC_disj hne) hva' hv : (a', b') = (i', j'))
        subst ha; subst hb; subst ha'; subst hb'; exact hgood⟩⟩
    have hslice := hgood.1.slicing hε₁_half (hC_sub_P i j) (hC_sub_P i' j')
      (hC_half i j) (hC_half i' j')
    have hmax_le : max (ε₁ / (1 / 2 : ℝ)) (2 * ε₁) ≤ ε := by
      rw [(by ring : ε₁ / (1 / 2 : ℝ) = 2 * ε₁), max_self]; exact h2ε₁
    have hdens := (abs_lt.mp (abs_edgeDensity_sub_lt_of_isUniform hgood.1 hε₁_half
      (hC_sub_P i j) (hC_sub_P i' j') (hC_half i j) (hC_half i' j'))).1
    exact ⟨(isUniform_congr_of_adj_iff hadj_iff).2 (hslice.mono hmax_le),
      by rw [edgeDensity_congr_of_adj_iff hadj_iff]; linarith [hgood.2]⟩
  · exact Or.inr fun u hu v hv hadj ↦ hgood (((hG'_adj u v).1 hadj).2 i i' j j' hu hv)

/-- **Multipartite degree-form regularity lemma.** Given `t ≥ 2`, `ε > 0`, and `ℓ₀ : ℕ`, there
exists `L₀ : ℕ` such that for every `d ∈ (0, 1]` and every nearly balanced `t`-partite simple graph
`G` on `n ≥ L₀` vertices with independent vertex classes `W 0, …, W (t - 1)`, there exist
`ℓ ∈ [ℓ₀, L₀]`, `m > 0`, exceptional sets `W0 i ⊆ W i` (`|W0 i| ≤ ε * n / t`), equal-size clusters
`C i j ⊆ W i` of size `m` partitioning `W i \ W0 i`, and a spanning subgraph `G' ≤ G` losing at
most `(d + ε) * n` degree per vertex with every cluster pair `(ε, d)`-regular or edgeless. -/
theorem multipartite_regularity_degree_form (t : ℕ) (ht : 2 ≤ t) {ε : ℝ} (hε : 0 < ε) (ℓ₀ : ℕ) :
    ∃ L₀ : ℕ, ∀ {d : ℝ}, 0 < d → d ≤ 1 →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (W : Fin t → Finset V), L₀ ≤ Fintype.card V →
        (Set.univ : Set (Fin t)).PairwiseDisjoint W → Finset.univ.biUnion W = Finset.univ →
        (∀ i j : Fin t, #(W i) ≤ #(W j) + 1) → (∀ i : Fin t, G.IsIndepSet (W i : Set V)) →
        ∃ (ℓ m : ℕ) (W0 : Fin t → Finset V) (C : Fin t → Fin ℓ → Finset V)
          (G' : SimpleGraph V) (_ : DecidableRel G'.Adj),
          ℓ₀ ≤ ℓ ∧ ℓ ≤ L₀ ∧ 0 < m ∧ G' ≤ G ∧
          (∀ i : Fin t, Disjoint (W0 i) (Finset.univ.biUnion (C i))) ∧
          (∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i)) ∧
          (∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = W i) ∧
          (∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (Fintype.card V : ℝ) / (t : ℝ)) ∧
          (∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m) ∧
          (∀ x : V, (G.degree x : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤ (G'.degree x : ℝ)) ∧
          (∀ i i' : Fin t, ∀ j j' : Fin ℓ,
            (G'.IsUniform ε (C i j) (C i' j') ∧ d ≤ (G'.edgeDensity (C i j) (C i' j') : ℝ)) ∨
            (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G'.Adj u v)) := by
  set ε_eff : ℝ := min ε (1 / 2)
  have hε_eff_pos : 0 < ε_eff := lt_min hε (by norm_num)
  have hε_eff_le : ε_eff ≤ ε := min_le_left _ _
  have hε_eff_half : ε_eff ≤ 1 / 2 := min_le_right _ _
  have ht_pos : 0 < t := by omega
  have ht_real : (2 : ℝ) ≤ t := by exact_mod_cast ht
  set δ_bad : ℝ := ε_eff / (8 * (t : ℝ))
  have hδ_pos : 0 < δ_bad := div_pos hε_eff_pos (by positivity)
  have hδ_le_eff16 : δ_bad ≤ ε_eff / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hδ_le : δ_bad ≤ 1 / 32 := by linarith only [hδ_le_eff16, hε_eff_half]
  set ε₁ : ℝ := δ_bad ^ 2; have hε₁_pos : 0 < ε₁ := sq_pos_of_pos hδ_pos
  have hε₁_le_quarter : ε₁ ≤ 1 / 4 := by nlinarith only [hδ_pos, hδ_le]
  have h2ε₁_le_eff8 : 2 * ε₁ ≤ ε_eff / 8 := by nlinarith only [hδ_pos, hδ_le, hδ_le_eff16]
  set k₀ : ℕ := max (2 * ℓ₀) 4; have hk₀_pos : 0 < k₀ := by omega
  set M₀ : ℕ := TauCeti.nestedRefinementBound ε₁ (k₀ * t)
  have hM₀_ge : k₀ * t ≤ M₀ := TauCeti.le_nestedRefinementBound ε₁ (k₀ * t)
  set L₀ : ℕ := max (M₀ * (M₀ + 2)) (16 * M₀ * (⌈1 / ε_eff⌉₊ + 1))
  refine ⟨L₀, fun {d} hd0 _ {V} _ _ G _ W hn hW_disj hW_union hW_bal hW_indep ↦ ?_⟩
  classical
  set n := Fintype.card V
  have hM₀_ge8 : 8 ≤ M₀ := (Nat.mul_le_mul (le_max_right (2 * ℓ₀) 4) ht).trans hM₀_ge
  have hM₀_le_L₀ : M₀ ≤ L₀ := (Nat.le_mul_of_pos_right M₀ (by omega)).trans (le_max_left _ _)
  obtain ⟨Q, q, hQ_eq, hQ_unif, hM_ge, hQ_card, hm₀_ge, hqi_eq, htq_eq_M, hsum_Wi⟩ :=
    exists_balanced_regular_partition_refining G ht_pos hk₀_pos hε₁_pos W hW_disj hW_union hW_bal
      ((le_max_left _ _).trans hn)
  set M := #Q.parts; set m₀ := n / M
  have hM_pos : 0 < M := (Nat.mul_pos hk₀_pos ht_pos).trans_le hM_ge
  have hm₀_ge10 : 10 ≤ m₀ := by
    have : 8 ≤ M := (Nat.mul_le_mul (le_max_right (2 * ℓ₀) 4) ht).trans hM_ge; omega
  have hk₀_le_q : k₀ ≤ q := by nlinarith
  set Bad := Q.parts.filter fun A ↦
    δ_bad * (M : ℝ) < (#(Q.parts.filter fun B ↦ B ≠ A ∧ ¬G.IsUniform ε₁ A B) : ℝ)
  have hBad_q : (#Bad : ℝ) ≤ (ε_eff / 8) * (q : ℝ) := by
    have hM_cast : (M : ℝ) = (t : ℝ) * (q : ℝ) := by exact_mod_cast htq_eq_M.symm
    have hδM : δ_bad * (M : ℝ) = (ε_eff / 8) * (q : ℝ) := by
      rw [hM_cast]; dsimp only [δ_bad]; field_simp
    linarith [card_bad_clusters_le G Q hδ_pos hQ_unif hM_pos]
  let Good : Fin t → Finset (Finset V) := fun i ↦ (Q.parts.filter (· ⊆ W i)) \ Bad
  have hGood_lb : ∀ i : Fin t, (1 - ε_eff / 8) * (q : ℝ) ≤ (#(Good i) : ℝ) := fun i ↦ by
    have h1 := card_sdiff_add_card_inter (Q.parts.filter (· ⊆ W i)) Bad
    change #(Good i) + #((Q.parts.filter (· ⊆ W i)) ∩ Bad) = #{A ∈ Q.parts | A ⊆ W i} at h1
    rw [hqi_eq i] at h1
    have h2 : #((Q.parts.filter (· ⊆ W i)) ∩ Bad) ≤ #Bad := card_le_card inter_subset_right
    by_cases hle : #Bad ≤ q
    · have hsub : q - #Bad ≤ #(Good i) := by omega
      have hc : ((q - #Bad : ℕ) : ℝ) ≤ (#(Good i) : ℝ) := by exact_mod_cast hsub
      rw [Nat.cast_sub hle] at hc; linarith only [hc, hBad_q]
    · push Not at hle; have : (q : ℝ) < (#Bad : ℝ) := by exact_mod_cast hle
      linarith only [this, hBad_q, Nat.cast_nonneg (α := ℝ) #(Good i)]
  let i0 : Fin t := ⟨0, ht_pos⟩
  set ℓ : ℕ := Finset.univ.inf' ⟨i0, mem_univ i0⟩ (fun i : Fin t ↦ #(Good i))
  have hℓ_le_Good : ∀ i : Fin t, ℓ ≤ #(Good i) := fun i ↦ inf'_le _ (mem_univ i)
  obtain ⟨i_min, -, hℓ_eq_min⟩ := exists_mem_eq_inf' ⟨i0, mem_univ i0⟩ (fun i : Fin t ↦ #(Good i))
  have hℓ_lb_real : (1 - ε_eff / 8) * (q : ℝ) ≤ (ℓ : ℝ) := by
    have : ℓ = #(Good i_min) := hℓ_eq_min; rw [this]; exact hGood_lb i_min
  have hℓ₀_le_ℓ : ℓ₀ ≤ ℓ := by
    have h1 : (2 * ℓ₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast (le_max_left (2 * ℓ₀) 4).trans hk₀_le_q
    exact_mod_cast (by nlinarith only [h1, hℓ_lb_real, hε_eff_half] : (ℓ₀ : ℝ) ≤ (ℓ : ℝ))
  have hℓ_le_L₀ : ℓ ≤ L₀ :=
    ((hℓ_le_Good i0).trans ((card_le_card sdiff_subset).trans_eq (hqi_eq i0))).trans
      ((by nlinarith : q ≤ M).trans (hQ_card.trans hM₀_le_L₀))
  choose P hP_inj hP_mem using fun i : Fin t ↦ exists_fin_inj_into_finset (hℓ_le_Good i)
  let S : Finset V → Finset V := fun A ↦ A.filter fun x ↦ (d + 2 * ε₁) * (n : ℝ) <
    ∑ B ∈ Q.parts.filter (fun B ↦ B ≠ A ∧ G.IsUniform ε₁ A B ∧ (G.edgeDensity A B : ℝ) < d + ε₁),
      ((G.neighborFinset x ∩ B).card : ℝ)
  set m : ℕ := ⌊(1 - ε₁) * (m₀ : ℝ)⌋₊
  have hm₀_r : (10 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge10
  have hm_half : ∀ A ∈ Q.parts, (1 / 2 : ℝ) * (#A : ℝ) ≤ (m : ℝ) := fun A hA ↦ by
    have hA_le : (#A : ℝ) ≤ (m₀ : ℝ) + 1 := by
      simpa [m₀, M, card_univ] using Nat.cast_le (α := ℝ).2 (hQ_eq.card_part_le_average_add_one hA)
    nlinarith only [hA_le, Nat.lt_floor_add_one ((1 - ε₁) * (m₀ : ℝ)), hm₀_r, hε₁_le_quarter]
  have hm_le_trim : ∀ i : Fin t, ∀ j : Fin ℓ, m ≤ #(P i j \ S (P i j)) := fun i j ↦ by
    have hP_Q : P i j ∈ Q.parts := (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).1
    have hS_lt := card_sparse_high_degree_lt G Q hε₁_pos (by linarith only [hε₁_le_quarter])
      hd0.le hP_Q
    have hA_ge : (m₀ : ℝ) ≤ (#(P i j) : ℝ) := by
      simpa [m₀, M, card_univ] using Nat.cast_le (α := ℝ).2 (hQ_eq.average_le_card_part hP_Q)
    have hsd : (#(P i j \ S (P i j)) : ℝ) = (#(P i j) : ℝ) - (#(S (P i j)) : ℝ) := by
      rw [card_sdiff_of_subset (filter_subset _ _), Nat.cast_sub (card_filter_le _ _)]
    have hfl : (m : ℝ) ≤ (1 - ε₁) * (m₀ : ℝ) :=
      Nat.floor_le (by nlinarith only [hm₀_r, hε₁_le_quarter])
    exact_mod_cast (by nlinarith only [hS_lt, hA_ge, hsd, hfl, hε₁_le_quarter] :
      (m : ℝ) ≤ (#(P i j \ S (P i j)) : ℝ))
  choose C hC_sub_trim hC_card using fun (i : Fin t) (j : Fin ℓ) ↦
    exists_subset_card_eq (hm_le_trim i j)
  have hC_sub_P : ∀ i j, C i j ⊆ P i j := fun i j ↦ (hC_sub_trim i j).trans sdiff_subset
  have hC_sub_W : ∀ i j, C i j ⊆ W i := fun i j ↦
    (hC_sub_P i j).trans (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).2
  have hC_disj_all : ∀ {i i' : Fin t} {j j' : Fin ℓ},
      (i, j) ≠ (i', j') → Disjoint (C i j) (C i' j') := fun {i i' j j'} hne ↦ by
    by_cases hi : i = i'
    · subst hi
      exact (Q.disjoint (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).1
        (mem_filter.1 (mem_sdiff.1 (hP_mem i j')).1).1
        ((hP_inj i).ne fun h ↦ hne (Prod.ext rfl h))).mono (hC_sub_P i j) (hC_sub_P i j')
    · exact (hW_disj (Set.mem_univ i) (Set.mem_univ i') hi).mono (hC_sub_W i j) (hC_sub_W i' j')
  let W0 : Fin t → Finset V := fun i ↦ W i \ Finset.univ.biUnion (C i)
  let G' : SimpleGraph V :=
    { Adj := fun u v ↦ G.Adj u v ∧
        ∀ (i i' : Fin t) (j j' : Fin ℓ), u ∈ C i j → v ∈ C i' j' →
          G.IsUniform ε₁ (P i j) (P i' j') ∧ d + ε₁ ≤ (G.edgeDensity (P i j) (P i' j') : ℝ)
      symm := ⟨fun _ _ ⟨huv, hc⟩ ↦ ⟨huv.symm, fun i i' j j' hv hu ↦ by
        obtain ⟨hu', hd'⟩ := hc i' i j' j hu hv; exact ⟨hu'.symm, by rwa [G.edgeDensity_comm]⟩⟩⟩
      loopless := ⟨fun u h ↦ G.loopless.irrefl u h.1⟩ }
  refine ⟨ℓ, m, W0, C, G', inferInstance, hℓ₀_le_ℓ, hℓ_le_L₀,
    Nat.floor_pos.2 (by nlinarith only [hm₀_r, hε₁_le_quarter]), fun _ _ h ↦ h.1,
    fun _ ↦ sdiff_disjoint, fun _ _ _ _ _ hj ↦ hC_disj_all fun h ↦ hj (congrArg Prod.snd h),
    fun i ↦ sdiff_union_of_subset (biUnion_subset.2 fun j _ ↦ hC_sub_W i j), ?_, hC_card, ?_, ?_⟩
  · intro i
    have hsub_W : Finset.univ.biUnion (C i) ⊆ W i := biUnion_subset.2 fun j _ ↦ hC_sub_W i j
    have hbiU_card : #(Finset.univ.biUnion (C i)) = ℓ * m := by
      rw [card_biUnion (fun _ _ _ _ hab ↦ hC_disj_all fun h ↦ hab (congrArg Prod.snd h))]
      simp [hC_card]
    have hWi_ub : #(W i) ≤ q * (m₀ + 1) := by
      rw [← hsum_Wi i, ← hqi_eq i, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun A hA ↦ by
        simpa [m₀, M, card_univ] using hQ_eq.card_part_le_average_add_one (mem_filter.1 hA).1
    rw [show (#(W0 i) : ℝ) = (#(W i) : ℝ) - (ℓ : ℝ) * (m : ℝ) by
      rw [card_sdiff_of_subset hsub_W, hbiU_card, Nat.cast_sub (hbiU_card ▸ card_le_card hsub_W),
        Nat.cast_mul]]
    exact multipartite_exceptional_bound ht_pos hε_eff_pos hε_eff_le hε₁_pos
      (by linarith only [h2ε₁_le_eff8, hε₁_pos]) hε₁_le_quarter hm₀_ge10
      (htq_eq_M ▸ Nat.mul_div_le n M) (htq_eq_M ▸ hQ_card) ((le_max_right _ _).trans hn)
      hℓ_lb_real (by linarith only [Nat.lt_floor_add_one ((1 - ε₁) * (m₀ : ℝ))]) hWi_ub
  · exact multipartite_degree_loss_le G G' Q W P C hd0.le hε_eff_le hδ_pos
      (by linarith only [hδ_le_eff16]) h2ε₁_le_eff8 hQ_eq (hQ_card.trans (hM₀_le_L₀.trans hn))
      hW_indep (fun i j ↦ (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).1)
      (fun i j ↦ (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).2)
      (fun i j ↦ by
        by_contra hgt; push Not at hgt; exact (mem_sdiff.1 (hP_mem i j)).2
          (mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).1, hgt⟩))
      hC_sub_P (fun i j x hx ↦ by
        by_contra hgt; push Not at hgt
        exact (mem_sdiff.1 (hC_sub_trim i j hx)).2 (mem_filter.2 ⟨hC_sub_P i j hx, hgt⟩))
      hC_disj_all (fun _ _ ↦ Iff.rfl)
  · exact multipartite_pair_regular_or_empty G G' P C (by linarith only [hε₁_le_quarter])
      (by linarith only [h2ε₁_le_eff8, hε_eff_le, hε_eff_pos]) hC_sub_P
      (fun i j ↦ (hC_card i j).symm ▸ hm_half _ (mem_filter.1 (mem_sdiff.1 (hP_mem i j)).1).1)
      hC_disj_all (fun _ _ ↦ Iff.rfl)

end MultipartiteRegularity

/-! ### Section 3: Multipartite Reduced Graph and Minimum Degree Inheritance -/
section MultipartiteReducedGraph

/-- The multipartite reduced graph on cluster indices `Fin t × Fin ℓ`, where distinct indices
`p = (i, j)` and `q = (i', j')` are adjacent iff `(C i j, C i' j')` is `ε`-uniform in `G'` with
edge density at least `d`. -/
def multipartiteReducedGraph {V : Type*} {t ℓ : ℕ} (G' : SimpleGraph V) [DecidableRel G'.Adj]
    (C : Fin t → Fin ℓ → Finset V) (ε d : ℝ) : SimpleGraph (Fin t × Fin ℓ) where
  Adj p q := p ≠ q ∧ G'.IsUniform ε (C p.1 p.2) (C q.1 q.2) ∧
    d ≤ (G'.edgeDensity (C p.1 p.2) (C q.1 q.2) : ℝ)
  symm := ⟨fun _ _ ⟨hne, hu, hd⟩ ↦ ⟨hne.symm, hu.symm, by rwa [G'.edgeDensity_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SimpleGraph.multipartiteReducedGraph`. -/
@[simp, grind =]
theorem multipartiteReducedGraph_adj_iff {V : Type*} {t ℓ : ℕ} (G' : SimpleGraph V)
    [DecidableRel G'.Adj] (C : Fin t → Fin ℓ → Finset V) (ε d : ℝ) (p q : Fin t × Fin ℓ) :
    (G'.multipartiteReducedGraph C ε d).Adj p q ↔ p ≠ q ∧ G'.IsUniform ε (C p.1 p.2) (C q.1 q.2) ∧
      d ≤ (G'.edgeDensity (C p.1 p.2) (C q.1 q.2) : ℝ) := Iff.rfl

/-- If `d > 0` and each cluster `C i j` lies in an independent set `W i` of `G'`, then adjacent
cluster indices in `G'.multipartiteReducedGraph C ε d` belong to distinct parts of `Fin t`. -/
theorem multipartiteReducedGraph_ne_fst_of_adj {V : Type*} {t ℓ : ℕ} {G' : SimpleGraph V}
    [DecidableRel G'.Adj] {W : Fin t → Finset V} {C : Fin t → Fin ℓ → Finset V} {ε d : ℝ}
    (hd : 0 < d) (hCW : ∀ i j, C i j ⊆ W i) (hindep : ∀ i, G'.IsIndepSet (W i : Set V))
    {p q : Fin t × Fin ℓ} (hadj : (G'.multipartiteReducedGraph C ε d).Adj p q) : p.1 ≠ q.1 := by
  intro heq
  have hinter : G'.interedges (C p.1 p.2) (C q.1 q.2) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro ⟨u, v⟩ huv; rw [mem_interedges_iff] at huv
    exact hindep p.1 (hCW p.1 p.2 huv.1) (heq ▸ hCW q.1 q.2 huv.2.1) (G'.ne_of_adj huv.2.2) huv.2.2
  have hle := hadj.2.2; simp [edgeDensity_def, hinter] at hle; linarith

section ReducedMinDegree

variable {V : Type*} [Fintype V] [DecidableEq V] {t ℓ m : ℕ}
  (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
  (W W0 : Fin t → Finset V) (C : Fin t → Fin ℓ → Finset V) {ε d k : ℝ}
  [DecidableRel (G'.multipartiteReducedGraph C ε d).Adj]

/-- **Pointwise degree inheritance in the multipartite reduced graph.** -/
theorem degree_multipartiteReducedGraph_ge (hm : 0 < m)
    (hW_disj : (Set.univ : Set (Fin t)).PairwiseDisjoint W)
    (hW_union : Finset.univ.biUnion W = Finset.univ)
    (hC_disj : ∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i))
    (hW0_union : ∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = W i)
    (hW0_card : ∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (Fintype.card V : ℝ) / (t : ℝ))
    (hC_card : ∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m)
    (hC_indep : ∀ i : Fin t, ∀ j : Fin ℓ, G'.IsIndepSet (C i j : Set V))
    (hdeg_G' : ∀ x : V, (G.degree x : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤ (G'.degree x : ℝ))
    (hreg : ∀ i i' : Fin t, ∀ j j' : Fin ℓ,
      (G'.IsUniform ε (C i j) (C i' j') ∧ d ≤ (G'.edgeDensity (C i j) (C i' j') : ℝ)) ∨
      (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G'.Adj u v))
    (hminDeg : k * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ)) (p : Fin t × Fin ℓ) :
    (k - 2 * ε - d) * ((t * ℓ : ℕ) : ℝ) ≤ ((G'.multipartiteReducedGraph C ε d).degree p : ℝ) := by
  let R := G'.multipartiteReducedGraph C ε d; set n := Fintype.card V
  have hC_sub_W : ∀ i j, C i j ⊆ W i := fun i j ↦
    (subset_biUnion_of_mem (C i) (mem_univ j)).trans (subset_union_right.trans (hW0_union i).subset)
  obtain ⟨x, hx⟩ := card_pos.1 (hm.trans_eq (hC_card p.1 p.2).symm)
  have hnbr_cov : G'.neighborFinset x ⊆
      Finset.univ.biUnion W0 ∪ (R.neighborFinset p).biUnion (fun q ↦ C q.1 q.2) := by
    intro y hy; rw [G'.mem_neighborFinset] at hy
    obtain ⟨i', -, hyWi'⟩ := mem_biUnion.1 (hW_union ▸ mem_univ y)
    rw [← hW0_union i', mem_union] at hyWi'; rw [mem_union]
    rcases hyWi' with hy0 | hyC
    · exact Or.inl (mem_biUnion.2 ⟨i', mem_univ i', hy0⟩)
    · obtain ⟨j', -, hyij'⟩ := mem_biUnion.1 hyC
      refine Or.inr (mem_biUnion.2 ⟨(i', j'), (R.mem_neighborFinset p (i', j')).2 ?_, hyij'⟩)
      have hne : p ≠ (i', j') := fun hEq ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact hC_indep p.1 p.2 hx hyij' (G'.ne_of_adj hy) hy
      rcases hreg p.1 i' p.2 j' with hgood | hempty
      · exact ⟨hne, hgood.1, hgood.2⟩
      · exact absurd hy (hempty x hx y hyij')
  have hdeg_ub : (G'.degree x : ℝ) ≤
      ∑ i' : Fin t, (#(W0 i') : ℝ) + (R.degree p : ℝ) * (m : ℝ) := by
    have hnat : G'.degree x ≤ ∑ i' : Fin t, #(W0 i') + R.degree p * m := by
      rw [← G'.card_neighborFinset_eq_degree]
      exact ((card_le_card hnbr_cov).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_biUnion_le card_biUnion_le))).trans_eq
        (by simp [hC_card, R.card_neighborFinset_eq_degree])
    exact_mod_cast hnat
  have hW0_sum : ∑ i' : Fin t, (#(W0 i') : ℝ) ≤ ε * (n : ℝ) :=
    (sum_le_sum fun i' _ ↦ hW0_card i').trans_eq <| by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.2 p.1.pos.ne')]
  have hRm_lb : (k - 2 * ε - d) * (n : ℝ) ≤ (R.degree p : ℝ) * (m : ℝ) := by
    have hGx := hminDeg.trans (Nat.cast_le.2 (G.minDegree_le_degree x)); linarith [hdeg_G' x]
  have htℓm_le_n : ((t * ℓ : ℕ) : ℝ) * (m : ℝ) ≤ (n : ℝ) := by
    have hcard : #((Finset.univ : Finset (Fin t × Fin ℓ)).biUnion fun q ↦ C q.1 q.2) =
        t * ℓ * m := by
      rw [card_biUnion]
      · simp [hC_card]
      · intro q₁ _ q₂ _ hne; change Disjoint (C q₁.1 q₁.2) (C q₂.1 q₂.2)
        by_cases h1 : q₁.1 = q₂.1
        · rw [h1]; exact hC_disj q₂.1 (Set.mem_univ q₁.2) (Set.mem_univ q₂.2)
            fun h ↦ hne (Prod.ext h1 h)
        · exact (hW_disj (Set.mem_univ q₁.1) (Set.mem_univ q₂.1) h1).mono
            (hC_sub_W q₁.1 q₁.2) (hC_sub_W q₂.1 q₂.2)
    exact_mod_cast (hcard ▸ (card_le_card (subset_univ _)).trans_eq card_univ : t * ℓ * m ≤ n)
  by_cases hsign : 0 ≤ k - 2 * ε - d
  · exact le_of_mul_le_mul_right ((by ring : (k - 2 * ε - d) * ((t * ℓ : ℕ) : ℝ) * (m : ℝ) =
      (k - 2 * ε - d) * (((t * ℓ : ℕ) : ℝ) * (m : ℝ))).le.trans
      ((mul_le_mul_of_nonneg_left htℓm_le_n hsign).trans hRm_lb)) (Nat.cast_pos.2 hm)
  · push Not at hsign
    exact (mul_nonpos_of_nonpos_of_nonneg hsign.le (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)

/-- **Minimum degree inheritance in the multipartite reduced graph.** -/
theorem minDegree_multipartiteReducedGraph_ge (hm : 0 < m)
    (hW_disj : (Set.univ : Set (Fin t)).PairwiseDisjoint W)
    (hW_union : Finset.univ.biUnion W = Finset.univ)
    (hC_disj : ∀ i : Fin t, (Set.univ : Set (Fin ℓ)).PairwiseDisjoint (C i))
    (hW0_union : ∀ i : Fin t, W0 i ∪ Finset.univ.biUnion (C i) = W i)
    (hW0_card : ∀ i : Fin t, (#(W0 i) : ℝ) ≤ ε * (Fintype.card V : ℝ) / (t : ℝ))
    (hC_card : ∀ i : Fin t, ∀ j : Fin ℓ, #(C i j) = m)
    (hC_indep : ∀ i : Fin t, ∀ j : Fin ℓ, G'.IsIndepSet (C i j : Set V))
    (hdeg_G' : ∀ x : V, (G.degree x : ℝ) - (d + ε) * (Fintype.card V : ℝ) ≤ (G'.degree x : ℝ))
    (hreg : ∀ i i' : Fin t, ∀ j j' : Fin ℓ,
      (G'.IsUniform ε (C i j) (C i' j') ∧ d ≤ (G'.edgeDensity (C i j) (C i' j') : ℝ)) ∨
      (∀ u ∈ C i j, ∀ v ∈ C i' j', ¬ G'.Adj u v))
    (hminDeg : k * (Fintype.card V : ℝ) ≤ (G.minDegree : ℝ)) :
    (k - 2 * ε - d) * ((t * ℓ : ℕ) : ℝ) ≤ ((G'.multipartiteReducedGraph C ε d).minDegree : ℝ) := by
  by_cases hne : Nonempty (Fin t × Fin ℓ)
  · obtain ⟨p, hp⟩ := (G'.multipartiteReducedGraph C ε d).exists_minimal_degree_vertex
    rw [hp]; exact degree_multipartiteReducedGraph_ge G G' W W0 C hm hW_disj hW_union hC_disj
      hW0_union hW0_card hC_card hC_indep hdeg_G' hreg hminDeg p
  · have hzero : t * ℓ = 0 := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Fintype.card_eq_zero_iff.2 ⟨fun x ↦ hne ⟨x⟩⟩
    rw [hzero, Nat.cast_zero, mul_zero]; exact Nat.cast_nonneg _

end ReducedMinDegree
end MultipartiteReducedGraph

/-! ### Section 4: Komlós–Simonovits Key Lemma and Ordered-Graph Corollaries -/
section KeyLemma

/-- The finset of injective partite graph embeddings of `H` (on `Fin h`) into `(G, V)` respecting
cluster assignment `φ : Fin h → Fin k`. -/
def partiteEmbeddings {α : Type*} [DecidableEq α] {k h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph α) [DecidableRel G.Adj] (V : Fin k → Finset α)
    (φ : Fin h → Fin k) : Finset (Fin h → α) :=
  (Fintype.piFinset (V ∘ φ)).filter fun f ↦
    Function.Injective f ∧ ∀ u v : Fin h, H.Adj u v → G.Adj (f u) (f v)

/-- Definitional unfolding of `SimpleGraph.partiteEmbeddings`. -/
theorem partiteEmbeddings_def {α : Type*} [DecidableEq α] {k h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph α) [DecidableRel G.Adj] (V : Fin k → Finset α)
    (φ : Fin h → Fin k) :
    H.partiteEmbeddings G V φ = (Fintype.piFinset (V ∘ φ)).filter fun f ↦
      Function.Injective f ∧ ∀ u v : Fin h, H.Adj u v → G.Adj (f u) (f v) := by rfl

/-- Membership characterization for `SimpleGraph.partiteEmbeddings`. -/
@[simp, grind =]
theorem mem_partiteEmbeddings {α : Type*} [DecidableEq α] {k h : ℕ} (H : SimpleGraph (Fin h))
    [DecidableRel H.Adj] (G : SimpleGraph α) [DecidableRel G.Adj] (V : Fin k → Finset α)
    (φ : Fin h → Fin k) (f : Fin h → α) :
    f ∈ H.partiteEmbeddings G V φ ↔ (∀ w : Fin h, f w ∈ V (φ w)) ∧ Function.Injective f ∧
      ∀ u v : Fin h, H.Adj u v → G.Adj (f u) (f v) := by simp [partiteEmbeddings_def]

private def candSet {α : Type*} {k h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    (G : SimpleGraph α) [DecidableRel G.Adj] (V : Fin k → Finset α) (φ : Fin h → Fin k)
    {r : ℕ} (hr : r ≤ h) (f : Fin r → α) (v : Fin h) : Finset α :=
  (V (φ v)).filter fun y ↦ ∀ u : Fin r, H.Adj (u.castLE hr) v → G.Adj (f u) y

private def backDeg {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    {r : ℕ} (hr : r ≤ h) (v : Fin h) : ℕ :=
  #(Finset.univ.filter fun u : Fin r ↦ H.Adj (u.castLE hr) v)

private lemma backDeg_le_degree {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]
    {r : ℕ} (hr : r ≤ h) (v : Fin h) : backDeg H hr v ≤ H.degree v := by
  rw [backDeg, ← H.card_neighborFinset_eq_degree v]
  exact card_le_card_of_injOn (fun u : Fin r ↦ u.castLE hr)
    (fun u hu ↦ (H.mem_neighborFinset v _).2 (mem_filter.1 hu).2.symm)
    (fun _ _ _ _ hab ↦ Fin.castLE_injective hr hab)

private noncomputable def goodPartial {α : Type*} [DecidableEq α] {k h q r : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Fin k → Finset α) (φ : Fin h → Fin k) (δ : ℝ) (hr : r ≤ h) : Finset (Fin r → α) := by
  classical
  exact (Fintype.piFinset (fun u : Fin r ↦ V (φ (u.castLE hr)))).filter fun f ↦
    Function.Injective f ∧
    (∀ u₁ u₂ : Fin r, H.Adj (u₁.castLE hr) (u₂.castLE hr) → G.Adj (f u₁) (f u₂)) ∧
    (∀ v : Fin h, r ≤ v.val → δ ^ (backDeg H hr v) * (q : ℝ) ≤ (#(candSet H G V φ hr f v) : ℝ))

private lemma mem_goodPartial {α : Type*} [DecidableEq α] {k h q r : ℕ}
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] {G : SimpleGraph α} [DecidableRel G.Adj]
    {V : Fin k → Finset α} {φ : Fin h → Fin k} {δ : ℝ} {hr : r ≤ h} {f : Fin r → α} :
    f ∈ goodPartial (q := q) H G V φ δ hr ↔
      (∀ u : Fin r, f u ∈ V (φ (u.castLE hr))) ∧ Function.Injective f ∧
      (∀ u₁ u₂ : Fin r, H.Adj (u₁.castLE hr) (u₂.castLE hr) → G.Adj (f u₁) (f u₂)) ∧
      (∀ v : Fin h, r ≤ v.val →
        δ ^ (backDeg H hr v) * (q : ℝ) ≤ (#(candSet H G V φ hr f v) : ℝ)) := by
  classical
  simp [goodPartial]

private noncomputable def goodExt {α : Type*} {k h r : ℕ}
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (G : SimpleGraph α) [DecidableRel G.Adj]
    (V : Fin k → Finset α) (φ : Fin h → Fin k) (δ : ℝ) (hr1 : r + 1 ≤ h) (f : Fin r → α) :
    Finset α := by
  classical
  exact (candSet H G V φ (Nat.le_of_succ_le hr1) f ⟨r, hr1⟩).filter fun x ↦
    (∀ u : Fin r, f u ≠ x) ∧ (∀ v : Fin h, r + 1 ≤ v.val → H.Adj ⟨r, hr1⟩ v →
      δ * (#(candSet H G V φ (Nat.le_of_succ_le hr1) f v) : ℝ) ≤
        (#((candSet H G V φ (Nat.le_of_succ_le hr1) f v).filter (G.Adj x)) : ℝ))

section KeyLemmaCore

variable {α : Type*} [DecidableEq α] {k h q t : ℕ} {ε d : ℝ}
  {R : SimpleGraph (Fin k)} {V : Fin k → Finset α} {G : SimpleGraph α} [DecidableRel G.Adj]

private lemma snoc_mem_goodPartial {r : ℕ} {δ : ℝ} (hδ_pos : 0 < δ) (hr1 : r + 1 ≤ h)
    {H : SimpleGraph (Fin h)} [DecidableRel H.Adj] {φ : Fin h → Fin k} {f : Fin r → α} {x : α}
    (hf : f ∈ goodPartial (q := q) H G V φ δ (Nat.le_of_succ_le hr1))
    (hx : x ∈ goodExt H G V φ δ hr1 f) :
    (Fin.snoc f x : Fin (r + 1) → α) ∈ goodPartial (q := q) H G V φ δ hr1 := by
  classical
  have hr : r ≤ h := Nat.le_of_succ_le hr1
  obtain ⟨hf_pi, hf_inj, hf_adj, hcand⟩ := mem_goodPartial.1 hf
  obtain ⟨hxA, hx_ne, hx_fwd⟩ := by simpa [goodExt] using hx
  obtain ⟨hxV, hx_adj⟩ := mem_filter.1 hxA
  set v₀ : Fin h := ⟨r, hr1⟩
  have hcast_last : (Fin.last r).castLE hr1 = v₀ := rfl
  have hcast_succ : ∀ u' : Fin r, u'.castSucc.castLE hr1 = u'.castLE hr := fun _ ↦ rfl
  refine mem_goodPartial.2 ⟨fun u ↦ Fin.lastCases (by simpa [Fin.snoc_last, hcast_last] using hxV)
    (fun u' ↦ by simpa [Fin.snoc_castSucc, hcast_succ] using hf_pi u') u, fun a b hab ↦ ?_,
    fun a b hab ↦ ?_, fun v hv ↦ ?_⟩
  · revert hab; refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
    · rfl
    · rw [Fin.snoc_last, Fin.snoc_castSucc] at hab; exact absurd hab.symm (hx_ne b')
    · rw [Fin.snoc_castSucc, Fin.snoc_last] at hab; exact absurd hab (hx_ne a')
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab; exact congrArg Fin.castSucc (hf_inj hab)
  · revert hab; refine Fin.lastCases ?_ (fun a' ↦ ?_) a <;>
      refine Fin.lastCases ?_ (fun b' ↦ ?_) b <;> intro hab
    · exact absurd hab (H.loopless.irrefl _)
    · rw [Fin.snoc_last, Fin.snoc_castSucc]; exact (hx_adj b' hab.symm).symm
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hx_adj a' hab
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hf_adj a' b' hab
  · by_cases hadj : H.Adj v₀ v
    · have hcand_eq : candSet H G V φ hr1 (Fin.snoc f x) v =
          (candSet H G V φ hr f v).filter (G.Adj x) := by
        ext y; simp only [candSet, mem_filter]
        refine ⟨fun ⟨hyV, hall⟩ ↦ ⟨⟨hyV, fun u hu ↦ by
            simpa [Fin.snoc_castSucc] using hall u.castSucc hu⟩,
          by simpa [Fin.snoc_last] using hall (Fin.last r) (hcast_last.symm ▸ hadj)⟩,
          fun ⟨⟨hyV, hall⟩, hxy⟩ ↦ ⟨hyV, fun u hu ↦ by
            revert hu; exact Fin.lastCases (fun _ ↦ by simpa [Fin.snoc_last] using hxy)
              (fun u' hu ↦ by simpa [Fin.snoc_castSucc] using hall u' hu) u⟩⟩
      have hbd_eq : backDeg H hr1 v = backDeg H hr v + 1 := by
        have hsplit : (Finset.univ.filter fun u : Fin (r + 1) ↦ H.Adj (u.castLE hr1) v) =
            insert (Fin.last r) ((Finset.univ.filter fun u : Fin r ↦
              H.Adj (u.castLE hr) v).map Fin.castSuccEmb) := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_map,
            Fin.castSuccEmb_apply]
          exact Fin.lastCases (by simp [hcast_last, hadj])
            (fun u' ↦ by simp [Fin.castSucc_ne_last, hcast_succ]) u
        rw [backDeg, backDeg, hsplit, card_insert_of_notMem, card_map]; simp [Fin.castSucc_ne_last]
      rw [hcand_eq, hbd_eq, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hcand v (Nat.le_of_succ_le hv)) hδ_pos.le).trans
        (hx_fwd v hv hadj)
    · have hcand_eq : candSet H G V φ hr1 (Fin.snoc f x) v = candSet H G V φ hr f v := by
        ext y; simp only [candSet, mem_filter]
        refine and_congr_right fun _ ↦ ⟨fun hall u hu ↦ by
          simpa [Fin.snoc_castSucc] using hall u.castSucc hu, fun hall u hu ↦ by
          revert hu; exact Fin.lastCases (fun hu ↦ absurd (hcast_last ▸ hu) hadj)
            (fun u' hu ↦ by simpa [Fin.snoc_castSucc] using hall u' hu) u⟩
      have hbd_eq : backDeg H hr1 v = backDeg H hr v := by
        have hsplit : (Finset.univ.filter fun u : Fin (r + 1) ↦ H.Adj (u.castLE hr1) v) =
            (Finset.univ.filter fun u : Fin r ↦ H.Adj (u.castLE hr) v).map Fin.castSuccEmb := by
          ext u; simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castSuccEmb_apply]
          exact Fin.lastCases (by simp [hcast_last, hadj, Fin.castSucc_ne_last])
            (fun u' ↦ by simp [hcast_succ]) u
        rw [backDeg, backDeg, hsplit, card_map]
      rw [hcand_eq, hbd_eq]; exact hcand v (Nat.le_of_succ_le hv)

private lemma card_goodExt_ge {r : ℕ} (hε : 0 < ε) (hεd : ε < d) (hq : 0 < q) (hr1 : r + 1 ≤ h)
    (hV_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint V) (hV_card : ∀ i : Fin k, #(V i) = q)
    (hGR : ∀ i j : Fin k, R.Adj i j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (φ : H →g R)
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ))
    (hδ_pow_ge : ∀ e ≤ H.maxDegree, (d - ε) ^ H.maxDegree ≤ (d - ε) ^ e) {f : Fin r → α}
    (hf : f ∈ goodPartial (q := q) H G V φ (d - ε) (Nat.le_of_succ_le hr1)) :
    (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ) ≤
      (#(goodExt H G V φ (d - ε) hr1 f) : ℝ) := by
  classical
  have hr : r ≤ h := Nat.le_of_succ_le hr1; obtain ⟨hf_pi, _, _, hcand⟩ := mem_goodPartial.1 hf
  set Δ := H.maxDegree; set δ := d - ε; set ε₀ := δ ^ Δ / (2 + (Δ : ℝ))
  have hδ_pos : 0 < δ := sub_pos.2 hεd; let v₀ : Fin h := ⟨r, hr1⟩
  set Nfwd := Finset.univ.filter fun v : Fin h ↦ r + 1 ≤ v.val ∧ H.Adj v₀ v
  set A := candSet H G V φ hr f v₀; set Ext := goodExt H G V φ δ hr1 f
  have hNfwd_le : #Nfwd ≤ Δ :=
    (card_le_card fun v hv ↦ (H.mem_neighborFinset v₀ v).2 (mem_filter.1 hv).2.2).trans
      ((H.card_neighborFinset_eq_degree v₀).le.trans (H.degree_le_maxDegree v₀))
  have hA_lb' : δ ^ Δ * (q : ℝ) ≤ (#A : ℝ) := (mul_le_mul_of_nonneg_right
    (hδ_pow_ge _ ((backDeg_le_degree H hr v₀).trans (H.degree_le_maxDegree v₀)))
    (Nat.cast_nonneg _)).trans (hcand v₀ le_rfl)
  set Used := (Finset.univ.filter fun u : Fin r ↦ φ (u.castLE hr) = φ v₀).image f
  have hUsed_le : (#Used : ℝ) ≤ (t : ℝ) - 1 := by
    have hsub : (Finset.univ.filter fun u : Fin r ↦ φ (u.castLE hr) = φ v₀).image
        (fun u : Fin r ↦ u.castLE hr) ⊆
        (Finset.univ.filter fun w : Fin h ↦ φ w = φ v₀).erase v₀ := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hw
      exact mem_erase.2 ⟨fun hEq ↦ by have : u.val = r := congrArg Fin.val hEq; omega,
        mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2⟩⟩
    have hv₀_mem : v₀ ∈ Finset.univ.filter fun w : Fin h ↦ φ w = φ v₀ :=
      mem_filter.2 ⟨mem_univ _, rfl⟩
    have h2 := card_image_of_injective _ (Fin.castLE_injective hr) ▸ card_le_card hsub
    have h1 : #Used ≤ #{u : Fin r | φ (u.castLE hr) = φ v₀} := card_image_le
    have h3 := card_erase_of_mem hv₀_mem; have h4 := card_pos.2 ⟨v₀, hv₀_mem⟩; have h5 := hφ (φ v₀)
    have hcast : (#Used : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : #Used ≤ t - 1)
    rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hcast
  let BadV : Fin h → Finset α := fun v ↦ (V (φ v₀)).filter fun x ↦
    (#((candSet H G V φ hr f v).filter (G.Adj x)) : ℝ) < δ * (#(candSet H G V φ hr f v) : ℝ)
  have hBadV_le : ∀ v ∈ Nfwd, (#(BadV v) : ℝ) ≤ ε * (q : ℝ) := fun v hv ↦ by
    have ⟨hv_ge, hadj⟩ := (mem_filter.1 hv).2
    have ⟨hunif, hdens⟩ := hGR (φ v₀) (φ v) (φ.map_rel hadj)
    have h1 : ε ≤ δ ^ Δ := hε_le.trans
      (div_le_self (pow_nonneg hδ_pos.le Δ) (by linarith [Nat.cast_nonneg (α := ℝ) Δ]))
    have hB_lb : (#(V (φ v)) : ℝ) * ε ≤ (#(candSet H G V φ hr f v) : ℝ) := by
      rw [hV_card (φ v), mul_comm]
      exact (mul_le_mul_of_nonneg_right
        (h1.trans (hδ_pow_ge _ ((backDeg_le_degree H hr v).trans (H.degree_le_maxDegree v))))
        (Nat.cast_nonneg _)).trans (hcand v (Nat.le_of_succ_le hv_ge))
    have hBne : (candSet H G V φ hr f v).Nonempty := card_pos.1 (Nat.cast_pos.1
      ((mul_pos (Nat.cast_pos.2 (hV_card (φ v) ▸ hq)) hε).trans_le hB_lb))
    have hsub_le := card_filter_adj_le_subset_lt_of_isUniform hunif hdens
      (card_pos.1 (hV_card (φ v₀) ▸ hq)) hBne (filter_subset _ _) hB_lb
    have hlt := lt_of_le_of_lt (Nat.cast_le.2 (card_le_card
      (monotone_filter_right (V (φ v₀)) fun _ _ (h : _ < _) ↦ le_of_lt h))) hsub_le
    rw [hV_card (φ v₀)] at hlt; exact hlt.le
  have hcov : A ⊆ Ext ∪ Used ∪ Nfwd.biUnion BadV := fun x hxA ↦ by
    by_cases hxExt : x ∈ Ext
    · exact mem_union_left _ (mem_union_left _ hxExt)
    · have hnot : ¬ ((∀ u : Fin r, f u ≠ x) ∧
          ∀ v : Fin h, r + 1 ≤ v.val → H.Adj v₀ v →
            δ * (#(candSet H G V φ hr f v) : ℝ) ≤
              (#((candSet H G V φ hr f v).filter (G.Adj x)) : ℝ)) :=
        fun hc ↦ hxExt (by simpa [Ext, goodExt, v₀] using ⟨hxA, hc⟩)
      by_cases hused : ∃ u : Fin r, f u = x
      · obtain ⟨u, hfu⟩ := hused
        refine mem_union_left _ (mem_union_right _ (mem_image.2 ⟨u, mem_filter.2 ⟨mem_univ u, ?_⟩,
          hfu⟩))
        by_contra hne
        exact Finset.disjoint_left.1 (hV_disj (Set.mem_univ (φ (u.castLE hr))) (Set.mem_univ (φ v₀))
          hne) (hfu ▸ hf_pi u) (mem_filter.1 hxA).1
      · push Not at hused
        have hbad : ¬ ∀ v : Fin h, r + 1 ≤ v.val → H.Adj v₀ v →
            δ * (#(candSet H G V φ hr f v) : ℝ) ≤
              (#((candSet H G V φ hr f v).filter (G.Adj x)) : ℝ) := fun h ↦ hnot ⟨hused, h⟩
        push Not at hbad; obtain ⟨v, hv1, hv2, hlt⟩ := hbad
        exact mem_union_right _ (mem_biUnion.2 ⟨v, mem_filter.2 ⟨mem_univ v, hv1, hv2⟩,
          mem_filter.2 ⟨(mem_filter.1 hxA).1, hlt⟩⟩)
  have hcard_le : (#A : ℝ) ≤ (#Ext : ℝ) + (#Used : ℝ) + ∑ v ∈ Nfwd, (#(BadV v) : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans ((card_union_le _ _).trans
      (Nat.add_le_add (card_union_le _ _) card_biUnion_le))
  have hBad_sum : ∑ v ∈ Nfwd, (#(BadV v) : ℝ) ≤ (Δ : ℝ) * (ε₀ * (q : ℝ)) :=
    (sum_le_sum hBadV_le).trans <| (by rw [sum_const, nsmul_eq_mul] :
      ∑ _v ∈ Nfwd, (ε * (q : ℝ)) = (#Nfwd : ℝ) * (ε * (q : ℝ))).le.trans <|
      mul_le_mul (Nat.cast_le.2 hNfwd_le) (mul_le_mul_of_nonneg_right hε_le (Nat.cast_nonneg _))
        (by positivity) (Nat.cast_nonneg _)
  have hδΔ_eq : δ ^ Δ = (2 + (Δ : ℝ)) * ε₀ := by
    dsimp only [ε₀]; have hden : (2 + (Δ : ℝ)) ≠ 0 := by positivity
    field_simp
  nlinarith

private lemma card_goodPartial_ge (hε : 0 < ε) (hεd : ε < d) (hq : 0 < q)
    (hV_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint V) (hV_card : ∀ i : Fin k, #(V i) = q)
    (hGR : ∀ i j : Fin k, R.Adj i j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (φ : H →g R)
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) :
    ∀ r (hr : r ≤ h), (((d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) ^ r) ≤
      (#(goodPartial (q := q) H G V φ (d - ε) hr) : ℝ) := by
  classical
  set Δ := H.maxDegree; set δ := d - ε; set ε₀ := δ ^ Δ / (2 + (Δ : ℝ))
  have hδ_pos : 0 < δ := sub_pos.2 hεd
  have hε₀_pos : 0 < ε₀ := div_pos (pow_pos hδ_pos Δ) (by positivity)
  have hδ_pow_ge : ∀ e ≤ Δ, δ ^ Δ ≤ δ ^ e := fun e he ↦ by
    by_cases hΔ0 : Δ = 0
    · have : e = 0 := by omega
      simp [hΔ0, this]
    · have hHne : Nonempty (Fin h) := by
        by_contra hEmp
        have h0 : h = 0 := by simpa using Fintype.card_eq_zero_iff.2 ⟨fun x ↦ hEmp ⟨x⟩⟩
        subst h0; exact hΔ0 (by simp [Δ])
      obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
      obtain ⟨u, hu⟩ := card_pos.1 (by rw [H.card_neighborFinset_eq_degree w, ← hw]; omega)
      have hdens_le : (G.edgeDensity (V (φ w)) (V (φ u)) : ℝ) ≤ 1 := by
        exact_mod_cast G.edgeDensity_le_one _ _
      exact pow_le_pow_of_le_one hδ_pos.le
        (by linarith [(hGR (φ w) (φ u) (φ.map_rel ((H.mem_neighborFinset w u).1 hu))).2]) he
  intro r; induction r with
  | zero =>
    intro hr; rw [pow_zero]
    exact_mod_cast card_pos.2 ⟨(Fin.elim0 : Fin 0 → α), mem_goodPartial.2
      ⟨fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u, fun u ↦ Fin.elim0 u, fun v _ ↦ by
        have : candSet H G V φ hr Fin.elim0 v = V (φ v) := by ext y; simp [candSet]
        simp [backDeg, this, hV_card]⟩⟩
  | succ r ih =>
    intro hr1; have hr : r ≤ h := Nat.le_of_succ_le hr1
    have hcard_step : ∑ f ∈ goodPartial (q := q) H G V φ δ hr, #(goodExt H G V φ δ hr1 f) ≤
        #(goodPartial (q := q) H G V φ δ hr1) := by
      rw [← card_sigma]
      refine card_le_card_of_injOn
        (fun p : Σ _ : Fin r → α, α ↦ (Fin.snoc p.1 p.2 : Fin (r + 1) → α))
        (fun p hp ↦ snoc_mem_goodPartial hδ_pos hr1 (mem_sigma.1 hp).1 (mem_sigma.1 hp).2) ?_
      rintro ⟨f₁, x₁⟩ _ ⟨f₂, x₂⟩ _ heq
      have hx : x₁ = x₂ := by simpa [Fin.snoc_last] using congrFun heq (Fin.last r)
      have hf : f₁ = f₂ := funext fun u ↦ by
        simpa [Fin.snoc_castSucc] using congrFun heq u.castSucc
      subst hx; subst hf; rfl
    have hstep_r : ∑ f ∈ goodPartial (q := q) H G V φ δ hr, (#(goodExt H G V φ δ hr1 f) : ℝ) ≤
        (#(goodPartial (q := q) H G V φ δ hr1) : ℝ) := by exact_mod_cast hcard_step
    have hsum_lb : (#(goodPartial (q := q) H G V φ δ hr) : ℝ) * (ε₀ * (q : ℝ)) ≤
        ∑ f ∈ goodPartial (q := q) H G V φ δ hr, (#(goodExt H G V φ δ hr1 f) : ℝ) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun f hf ↦
        card_goodExt_ge hε hεd hq hr1 hV_disj hV_card hGR H φ hφ hε_le ht hδ_pow_ge hf
    exact (pow_succ _ r).le.trans
      ((mul_le_mul_of_nonneg_right (ih hr) (by positivity)).trans (hsum_lb.trans hstep_r))

/-- **Komlós–Simonovits Key Lemma.** Under `0 < ε < d`, pairwise disjoint `V i` of size `q`,
`(ε, d)`-regularity along edges of `R`, a homomorphism `φ : H →g R` with fibers of size `≤ t`,
`ε ≤ ε₀`, and `t - 1 ≤ ε₀ * q` (`ε₀ = (d - ε) ^ Δ / (2 + Δ)`), `#(H.partiteEmbeddings G V φ)` is
at least `(ε₀ * q) ^ h`. -/
theorem card_partiteEmbeddings_ge_of_isUniform (hε : 0 < ε) (hεd : ε < d)
    (hV_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint V) (hV_card : ∀ i : Fin k, #(V i) = q)
    (hGR : ∀ i j : Fin k, R.Adj i j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (φ : H →g R)
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) :
    (((d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) ^ h) ≤
      (#(H.partiteEmbeddings G V φ) : ℝ) := by
  classical
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · rw [pow_zero]; exact_mod_cast card_pos.2 ⟨(Fin.elim0 : Fin 0 → α),
      (mem_partiteEmbeddings H G V φ _).2
        ⟨fun w ↦ Fin.elim0 w, fun w ↦ Fin.elim0 w, fun w ↦ Fin.elim0 w⟩⟩
  · rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [Nat.cast_zero, mul_zero, zero_pow hh.ne']; exact Nat.cast_nonneg _
    · exact (card_goodPartial_ge hε hεd hq hV_disj hV_card hGR H φ hφ hε_le ht h le_rfl).trans
        (Nat.cast_le.2 (card_le_card fun f hf ↦ by
          obtain ⟨hpi, hinj, hadj, -⟩ := mem_goodPartial.1 hf
          exact (mem_partiteEmbeddings H G V φ f).2 ⟨fun w ↦ hpi w, hinj, hadj⟩))

/-- **Unlabelled vertex-set form of the Komlós–Simonovits Key Lemma.** -/
theorem card_image_sets_ge_of_key_lemma (hε : 0 < ε) (hεd : ε < d)
    (hV_disj : (Set.univ : Set (Fin k)).PairwiseDisjoint V) (hV_card : ∀ i : Fin k, #(V i) = q)
    (hGR : ∀ i j : Fin k, R.Adj i j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) [DecidableRel H.Adj] (φ : H →g R)
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤ (d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) :
    (((d - ε) ^ H.maxDegree / (2 + (H.maxDegree : ℝ)) * (q : ℝ)) ^ h) / (h.factorial : ℝ) ≤
      (#(((Finset.univ.biUnion V).powersetCard h).filter fun X ↦
        (∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i)) ∧
        ∃ f ∈ H.partiteEmbeddings G V φ, Finset.univ.image f = X) : ℝ) := by
  classical
  set E := H.partiteEmbeddings G V φ
  set S := ((Finset.univ.biUnion V).powersetCard h).filter fun X ↦
    (∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i)) ∧
    ∃ f ∈ E, Finset.univ.image f = X
  have hmaps : ∀ f ∈ E, Finset.univ.image f ∈ S := fun f hf ↦ by
    obtain ⟨hmem, hinj, _⟩ := (mem_partiteEmbeddings H G V φ f).1 hf
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx ↦ ?_, ?_⟩, fun i ↦ ?_, f, hf, rfl⟩
    · obtain ⟨w, -, rfl⟩ := mem_image.1 hx; exact mem_biUnion.2 ⟨φ w, mem_univ _, hmem w⟩
    · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    · have hinter : Finset.univ.image f ∩ V i =
          (Finset.univ.filter fun w : Fin h ↦ φ w = i).image f := by
        ext x; simp only [mem_inter, mem_image, mem_univ, true_and, mem_filter]
        refine ⟨fun ⟨⟨w, hfw⟩, hxi⟩ ↦ ⟨w, by
          by_contra hne
          exact Finset.disjoint_left.1 (hV_disj (Set.mem_univ (φ w)) (Set.mem_univ i) hne)
            (hmem w) (hfw ▸ hxi), hfw⟩, fun ⟨w, hφw, hfw⟩ ↦ ⟨⟨w, hfw⟩, hfw ▸ hφw ▸ hmem w⟩⟩
      rw [hinter, card_image_of_injective _ hinj]
  have hfiber : ∀ X ∈ S, #(E.filter fun f ↦ Finset.univ.image f = X) ≤ h.factorial := fun X hX ↦ by
    have hcard_emb : Fintype.card (Fin h ↪ X) = h.factorial := by
      rw [Fintype.card_embedding_eq, Fintype.card_coe, (mem_powersetCard.1 (mem_filter.1 hX).1).2,
        Fintype.card_fin, Nat.descFactorial_self]
    rw [← hcard_emb, ← card_univ, ← card_attach]
    refine card_le_card_of_injOn
      (fun f : {f // f ∈ E.filter fun f ↦ Finset.univ.image f = X} ↦
        ⟨fun w ↦ ⟨f.val w, by
            simpa [(mem_filter.1 f.property).2] using mem_image_of_mem f.val (mem_univ w)⟩,
          fun a b hab ↦
            ((mem_partiteEmbeddings H G V φ f.val).1 (mem_filter.1 f.property).1).2.1
              (congrArg Subtype.val hab)⟩) (fun _ _ ↦ mem_univ _) fun f₁ _ f₂ _ heq ↦
        Subtype.ext (funext fun w ↦ congrArg Subtype.val (DFunLike.congr_fun heq w))
  have hcount : #E ≤ #S * h.factorial := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun f : Fin h → α ↦ Finset.univ.image f) hmaps]
    exact (sum_le_sum hfiber).trans_eq (by rw [sum_const, smul_eq_mul])
  rw [div_le_iff₀ (Nat.cast_pos.2 (Nat.factorial_pos h))]
  exact (card_partiteEmbeddings_ge_of_isUniform hε hεd hV_disj hV_card hGR H φ hφ hε_le ht).trans
    (by exact_mod_cast hcount)

end KeyLemmaCore

section OrderedKeyLemma

variable {α : Type*} [LinearOrder α] {k h q t : ℕ} {ε d : ℝ}
  {V : Fin k → Finset α} {G : SimpleGraph α} [DecidableRel G.Adj]

private lemma pairwiseDisjoint_of_strictBlockOrder
    (hV_ord : ∀ a b : Fin k, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y) :
    (Set.univ : Set (Fin k)).PairwiseDisjoint V := fun a _ b _ hab ↦ by
  change Disjoint (V a) (V b); rw [Finset.disjoint_left]; intro x hxa hxb
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact lt_irrefl x (hV_ord a b hlt x hxa x hxb)
  · exact lt_irrefl x (hV_ord b a hgt x hxb x hxa)

private lemma orderEmbOfFin_mem_block_of_monotone
    (hV_ord : ∀ a b : Fin k, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y)
    {φ : Fin h → Fin k} (hφ_mono : Monotone φ) {X : Finset α} (hX_sub : X ⊆ Finset.univ.biUnion V)
    (hX_card : #X = h)
    (hX_fib : ∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i))
    (w : Fin h) : X.orderEmbOfFin hX_card w ∈ V (φ w) := by
  set g := X.orderEmbOfFin hX_card; have hV_disj := pairwiseDisjoint_of_strictBlockOrder hV_ord
  obtain ⟨j, -, hgw_Vj⟩ := mem_biUnion.1 (hX_sub (orderEmbOfFin_mem X hX_card w))
  suffices hj : j = φ w by rwa [← hj]
  have hcard_lt : #{x ∈ X | x < g w} = w.val := by
    have him : (Finset.Iio w).image g = {x ∈ X | x < g w} := by
      ext x; simp only [mem_image, mem_Iio, mem_filter]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨orderEmbOfFin_mem X hX_card u, g.strictMono hu⟩,
        fun ⟨hxX, hxlt⟩ ↦ by
          have hxIm : x ∈ Finset.univ.image g := by rwa [image_orderEmbOfFin_univ]
          obtain ⟨u, -, rfl⟩ := mem_image.1 hxIm; exact ⟨u, g.lt_iff_lt.1 hxlt, rfl⟩⟩
    rw [← him, card_image_of_injective _ g.injective, Fin.card_Iio]
  have hcard_le : #{x ∈ X | x ≤ g w} = w.val + 1 := by
    have him : (Finset.Iic w).image g = {x ∈ X | x ≤ g w} := by
      ext x; simp only [mem_image, mem_Iic, mem_filter]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ ⟨orderEmbOfFin_mem X hX_card u, g.monotone hu⟩,
        fun ⟨hxX, hxle⟩ ↦ by
          have hxIm : x ∈ Finset.univ.image g := by rwa [image_orderEmbOfFin_univ]
          obtain ⟨u, -, rfl⟩ := mem_image.1 hxIm; exact ⟨u, g.le_iff_le.1 hxle, rfl⟩⟩
    rw [← him, card_image_of_injective _ g.injective, Fin.card_Iic]
  have hblock_card : ∀ s : Finset (Fin k), #(X ∩ s.biUnion V) = #{u : Fin h | φ u ∈ s} := fun s ↦ by
    rw [inter_biUnion, card_biUnion (fun a _ b _ hab ↦
      (hV_disj (Set.mem_univ a) (Set.mem_univ b) hab).mono inter_subset_right inter_subset_right)]
    simp_rw [hX_fib]; rw [← card_biUnion]
    · congr 1; ext u; simp
    · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro u ha hb
      exact hab ((mem_filter.1 ha).2.symm.trans (mem_filter.1 hb).2)
  rcases lt_trichotomy j (φ w) with hlt | heq | hgt
  · exfalso
    have h1 : #{x ∈ X | x ≤ g w} ≤ #(X ∩ (Finset.univ.filter (· ≤ j)).biUnion V) :=
      card_le_card fun x hx ↦ by
        obtain ⟨hxX, hxle⟩ := mem_filter.1 hx; obtain ⟨a, -, hxa⟩ := mem_biUnion.1 (hX_sub hxX)
        refine mem_inter.2 ⟨hxX, mem_biUnion.2 ⟨a, mem_filter.2 ⟨mem_univ a, ?_⟩, hxa⟩⟩
        by_contra hja; push Not at hja; exact (not_lt.2 hxle) (hV_ord j a hja (g w) hgw_Vj x hxa)
    have h2 : #{u : Fin h | φ u ∈ Finset.univ.filter (· ≤ j)} ≤ #(Finset.Iio w) :=
      card_le_card fun u hu ↦ mem_Iio.2 (by
        by_contra hwu; push Not at hwu
        exact (not_le.2 hlt) ((hφ_mono hwu).trans (mem_filter.1 (mem_filter.1 hu).2).2))
    rw [hcard_le, hblock_card] at h1; rw [Fin.card_Iio] at h2; omega
  · exact heq
  · exfalso
    have h1 : #(X ∩ (Finset.univ.filter (· < j)).biUnion V) ≤ #{x ∈ X | x < g w} :=
      card_le_card fun x hx ↦ by
        obtain ⟨hxX, hxbi⟩ := mem_inter.1 hx; obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 hxbi
        exact mem_filter.2 ⟨hxX, hV_ord a j (mem_filter.1 ha).2 x hxa (g w) hgw_Vj⟩
    have h2 : #(Finset.Iic w) ≤ #{u : Fin h | φ u ∈ Finset.univ.filter (· < j)} :=
      card_le_card fun u hu ↦ mem_filter.2
        ⟨mem_univ u, mem_filter.2 ⟨mem_univ _, (hφ_mono (mem_Iic.1 hu)).trans_lt hgt⟩⟩
    rw [hblock_card, hcard_lt] at h1; rw [Fin.card_Iic] at h2; omega

/-- **Ordered-graph Key Lemma.** Across strictly ordered blocks `V 0 < ⋯ < V (k - 1)` of size `q`
with `(ε, d)`-regularity along edges of `R` and monotone `φ : Fin h → Fin k` sending edges of `H`
to edges of `R` with fibers of size `≤ t`, there exists a family `S` of at least `(ε₀ * q) ^ h / h!`
distinct `h`-subsets `X ⊆ ⋃ i, V i` matching the fiber sizes of `φ` and each spanning an
`H.OrderedCopy G` into `V ∘ φ`. -/
theorem card_orderedCopy_sets_ge_of_key_lemma (hε : 0 < ε) (hεd : ε < d)
    {R : SimpleGraph (Fin k)} [DecidableRel R.Adj]
    (hV_ord : ∀ a b : Fin k, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y)
    (hV_card : ∀ i : Fin k, #(V i) = q)
    (hGR : ∀ i j : Fin k, R.Adj i j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) (φ : Fin h → Fin k) (hφ_mono : Monotone φ)
    (hH_le : ∀ u v : Fin h, H.Adj u v → R.Adj (φ u) (φ v))
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ (R.comap φ).maxDegree / (2 + ((R.comap φ).maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤
      (d - ε) ^ (R.comap φ).maxDegree / (2 + ((R.comap φ).maxDegree : ℝ)) * (q : ℝ)) :
    ∃ S : Finset (Finset α),
      (∀ X ∈ S, X ⊆ Finset.univ.biUnion V ∧ #X = h ∧
        (∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i)) ∧
        ∃ g : H.OrderedCopy G, Finset.univ.image g = X ∧ ∀ w : Fin h, g w ∈ V (φ w)) ∧
      (((d - ε) ^ (R.comap φ).maxDegree / (2 + ((R.comap φ).maxDegree : ℝ)) * (q : ℝ)) ^ h) /
        (h.factorial : ℝ) ≤ (#S : ℝ) := by
  classical
  have hV_disj := pairwiseDisjoint_of_strictBlockOrder hV_ord
  let φHom : R.comap φ →g R := Hom.comap φ R
  set S := ((Finset.univ.biUnion V).powersetCard h).filter fun X ↦
    (∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i)) ∧
    ∃ f ∈ (R.comap φ).partiteEmbeddings G V φHom, Finset.univ.image f = X
  refine ⟨S, fun X hX ↦ ?_,
    card_image_sets_ge_of_key_lemma hε hεd hV_disj hV_card hGR (R.comap φ) φHom hφ hε_le ht⟩
  obtain ⟨hX_pc, hX_fib, f, hf, hf_im⟩ := mem_filter.1 hX
  obtain ⟨hX_sub, hX_card⟩ := mem_powersetCard.1 hX_pc
  obtain ⟨hf_mem, _, hf_adj⟩ := (mem_partiteEmbeddings (R.comap φ) G V φ f).1 hf
  let gFun : Fin h → α := X.orderEmbOfFin hX_card
  have hg_mem : ∀ w : Fin h, gFun w ∈ V (φ w) :=
    orderEmbOfFin_mem_block_of_monotone hV_ord hφ_mono hX_sub hX_card hX_fib
  have hφ_eq : ∀ {w w' : Fin h}, f w' = gFun w → φ w' = φ w := fun {w w'} hw' ↦ by
    by_contra hne
    exact Finset.disjoint_left.1 (hV_disj (Set.mem_univ (φ w')) (Set.mem_univ (φ w)) hne)
      (hf_mem w') (hw' ▸ hg_mem w)
  have hg_adj : ∀ {u v : Fin h}, H.Adj u v → G.Adj (gFun u) (gFun v) := fun {u v} huv ↦ by
    obtain ⟨u', -, hu'⟩ := mem_image.1 (by rw [hf_im]; exact orderEmbOfFin_mem X hX_card u)
    obtain ⟨v', -, hv'⟩ := mem_image.1 (by rw [hf_im]; exact orderEmbOfFin_mem X hX_card v)
    change G.Adj (X.orderEmbOfFin hX_card u) (X.orderEmbOfFin hX_card v)
    rw [← hu', ← hv']
    exact hf_adj u' v' (by rw [comap_adj, hφ_eq hu', hφ_eq hv']; exact hH_le u v huv)
  exact ⟨hX_sub, hX_card, hX_fib,
    OrderedCopy.ofStrictMono gFun (X.orderEmbOfFin hX_card).strictMono hg_adj,
    image_orderEmbOfFin_univ X hX_card, hg_mem⟩

/-- **Complete `k`-partite ordered-graph Key Lemma.** -/
theorem card_completePartite_orderedSets_ge_of_isUniform (hε : 0 < ε) (hεd : ε < d)
    (hV_ord : ∀ a b : Fin k, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y)
    (hV_card : ∀ i : Fin k, #(V i) = q)
    (hG_reg : ∀ i j : Fin k, i ≠ j →
      G.IsUniform ε (V i) (V j) ∧ d ≤ (G.edgeDensity (V i) (V j) : ℝ))
    (H : SimpleGraph (Fin h)) (φ : Fin h → Fin k) (hφ_mono : Monotone φ)
    (hH_col : ∀ u v : Fin h, H.Adj u v → φ u ≠ φ v)
    (hφ : ∀ i : Fin k, #(Finset.univ.filter fun w : Fin h ↦ φ w = i) ≤ t)
    (hε_le : ε ≤ (d - ε) ^ ((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree /
      (2 + (((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree : ℝ)))
    (ht : (t : ℝ) - 1 ≤
      (d - ε) ^ ((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree /
        (2 + (((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree : ℝ)) * (q : ℝ)) :
    ∃ S : Finset (Finset α),
      (∀ X ∈ S, X ⊆ Finset.univ.biUnion V ∧ #X = h ∧
        (∀ i : Fin k, #(X ∩ V i) = #(Finset.univ.filter fun w : Fin h ↦ φ w = i)) ∧
        ∃ g : H.OrderedCopy G, Finset.univ.image g = X ∧ ∀ w : Fin h, g w ∈ V (φ w)) ∧
      (((d - ε) ^ ((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree /
          (2 + (((⊤ : SimpleGraph (Fin k)).comap φ).maxDegree : ℝ)) * (q : ℝ)) ^ h) /
        (h.factorial : ℝ) ≤ (#S : ℝ) :=
  card_orderedCopy_sets_ge_of_key_lemma hε hεd (R := (⊤ : SimpleGraph (Fin k))) hV_ord hV_card
    (fun i j hij ↦ hG_reg i j hij) H φ hφ_mono (fun u v huv ↦ hH_col u v huv) hφ hε_le ht

end OrderedKeyLemma
end KeyLemma

/-! ### Section 5: Concrete Nontrivial Witnesses -/
section Witnesses

private def k22Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val < 2 ∧ 2 ≤ v.val) ∨ (v.val < 2 ∧ 2 ≤ u.val)
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

private instance instDecK22Graph : DecidableRel k22Graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

private lemma complete_pair_edgeDensity_eq_one {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    {A B : Finset (Fin 4)} (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v)
    (hAne : A.Nonempty) (hBne : B.Nonempty) : (G.edgeDensity A B : ℝ) = 1 := by
  have hinter : G.interedges A B = A ×ˢ B := by
    ext ⟨u, v⟩; simp only [mem_interedges_iff, mem_product]
    exact ⟨fun ⟨hu, hv, _⟩ ↦ ⟨hu, hv⟩, fun ⟨hu, hv⟩ ↦ ⟨hu, hv, hadj u hu v hv⟩⟩
  rw [edgeDensity_def, hinter, card_product, Nat.cast_mul, div_self
    (mul_ne_zero (Nat.cast_ne_zero.2 hAne.card_pos.ne') (Nat.cast_ne_zero.2 hBne.card_pos.ne'))]
  norm_num

private lemma complete_pair_two_isUniform_quarter {G : SimpleGraph (Fin 4)} [DecidableRel G.Adj]
    {A B : Finset (Fin 4)} (hA : #A = 2) (hB : #B = 2) (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    G.IsUniform (1 / 4 : ℝ) A B := fun X hX Y hY hcX hcY ↦ by
  rw [hA] at hcX; rw [hB] at hcY
  rw [complete_pair_edgeDensity_eq_one (fun u hu v hv ↦ hadj u (hX hu) v (hY hv))
      (card_pos.1 (Nat.cast_pos.1 (by norm_num at hcX; linarith : (0 : ℝ) < _)))
      (card_pos.1 (Nat.cast_pos.1 (by norm_num at hcY; linarith : (0 : ℝ) < _))),
    complete_pair_edgeDensity_eq_one hadj
      (card_pos.1 (by omega)) (card_pos.1 (by omega))]
  norm_num

private lemma k22_adj_all :
    ∀ u ∈ ({0, 1} : Finset (Fin 4)), ∀ v ∈ ({2, 3} : Finset (Fin 4)), k22Graph.Adj u v := by decide

/-- Concrete witness for the Slicing Lemma on `K_{2, 2}`. -/
theorem slicing_completeBipartite_two_two_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.IsUniform (1 / 4 : ℝ) {0, 1} {2, 3} ∧ G.IsUniform (1 / 2 : ℝ) {0} {2} ∧
      (G.edgeDensity {0, 1} {2, 3} : ℝ) - 1 / 4 ≤ (G.edgeDensity {0} {2} : ℝ) := by
  have hunif := complete_pair_two_isUniform_quarter (by decide) (by decide) k22_adj_all
  refine ⟨k22Graph, instDecK22Graph, hunif, ?_, by
    rw [complete_pair_edgeDensity_eq_one k22_adj_all (by decide) (by decide),
      complete_pair_edgeDensity_eq_one (by decide) (by decide) (by decide)]; norm_num⟩
  have hslice := hunif.slicing (A' := {0}) (B' := {2}) (α_s := (1 / 2 : ℝ))
    (by norm_num) (by decide) (by decide) (by norm_num) (by norm_num)
  rwa [(by norm_num : max ((1 / 4 : ℝ) / (1 / 2)) (2 * (1 / 4 : ℝ)) = 1 / 2)] at hslice

/-- Concrete witness for the Komlós–Simonovits Key Lemma on `K_4` with `V 0 = {0, 1}`,
`V 1 = {2, 3}`, `H = R = K_2`, `ε = 1 / 4`, `d = 1`. -/
theorem key_lemma_k4_edge_witness :
    ∃ V : Fin 2 → Finset (Fin 4),
      (∀ a b : Fin 2, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y) ∧ (∀ i : Fin 2, #(V i) = 2) ∧
      ((1 / 4 : ℝ) * 2) ^ 2 ≤
        (#((⊤ : SimpleGraph (Fin 2)).partiteEmbeddings (⊤ : SimpleGraph (Fin 4)) V id) : ℝ) ∧
      #((⊤ : SimpleGraph (Fin 2)).partiteEmbeddings (⊤ : SimpleGraph (Fin 4)) V id) = 4 := by
  let V : Fin 2 → Finset (Fin 4) := fun i ↦ if i = 0 then {0, 1} else {2, 3}
  have hord : ∀ a b : Fin 2, a < b → ∀ x ∈ V a, ∀ y ∈ V b, x < y := by
    intro a b hab x hx y hy; fin_cases a <;> fin_cases b <;> revert x y hx hy hab <;> decide
  have hcard : ∀ i : Fin 2, #(V i) = 2 := by intro i; fin_cases i <;> decide
  have hdisj := pairwiseDisjoint_of_strictBlockOrder hord
  have hreg : ∀ i j : Fin 2, (⊤ : SimpleGraph (Fin 2)).Adj i j →
      (⊤ : SimpleGraph (Fin 4)).IsUniform (1 / 4 : ℝ) (V i) (V j) ∧
        (1 : ℝ) ≤ ((⊤ : SimpleGraph (Fin 4)).edgeDensity (V i) (V j) : ℝ) := fun i j hij ↦ by
    have hadj : ∀ u ∈ V i, ∀ v ∈ V j, (⊤ : SimpleGraph (Fin 4)).Adj u v := fun u hu v hv ↦
      (hdisj (Set.mem_univ i) (Set.mem_univ j) hij).forall_ne_finset hu hv
    exact ⟨complete_pair_two_isUniform_quarter (hcard i) (hcard j) hadj,
      by rw [complete_pair_edgeDensity_eq_one hadj (card_pos.1 (by rw [hcard i]; omega))
        (card_pos.1 (by rw [hcard j]; omega))]⟩
  have hΔ : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  have hφ : ∀ i : Fin 2, #(Finset.univ.filter fun w : Fin 2 ↦
      (Hom.id (G := (⊤ : SimpleGraph (Fin 2)))) w = i) ≤ 1 := by intro i; fin_cases i <;> decide
  have hkey := card_partiteEmbeddings_ge_of_isUniform (ε := 1 / 4) (d := 1) (q := 2) (t := 1)
    (by norm_num) (by norm_num) hdisj hcard hreg (⊤ : SimpleGraph (Fin 2)) Hom.id hφ
    (by rw [hΔ]; norm_num) (by rw [hΔ]; norm_num)
  rw [hΔ, (by norm_num : ((1 - (1 / 4 : ℝ)) ^ 1 / (2 + ((1 : ℕ) : ℝ)) * ((2 : ℕ) : ℝ)) ^ 2 =
    ((1 / 4 : ℝ) * 2) ^ 2)] at hkey
  have hcount :
      #((⊤ : SimpleGraph (Fin 2)).partiteEmbeddings (⊤ : SimpleGraph (Fin 4)) V id) = 4 := by
    have heq : (⊤ : SimpleGraph (Fin 2)).partiteEmbeddings (⊤ : SimpleGraph (Fin 4)) V id =
        Fintype.piFinset (V ∘ id) := by
      rw [partiteEmbeddings_def]; refine filter_true_of_mem fun f hf ↦ ?_
      rw [Fintype.mem_piFinset] at hf
      refine ⟨fun a b hab ↦ ?_, fun u v huv ↦
        (hdisj (Set.mem_univ u) (Set.mem_univ v) huv).forall_ne_finset (hf u) (hf v)⟩
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj (Set.mem_univ a) (Set.mem_univ b) hne) (hf a) (hab ▸ hf b)
    rw [heq, Fintype.card_piFinset, Fin.prod_univ_two]; simp [V]
  exact ⟨V, hord, hcard, hkey, hcount⟩

/-- Concrete witness for `SimpleGraph.multipartiteReducedGraph` on `K_{2, 2}`. -/
theorem multipartiteReducedGraph_completeBipartite_two_two_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (C : Fin 2 → Fin 1 → Finset (Fin 4))
      (_ : DecidableRel (G.multipartiteReducedGraph C (1 / 4) 1).Adj),
      (G.multipartiteReducedGraph C (1 / 4) 1).Adj (0, 0) (1, 0) ∧
      (G.multipartiteReducedGraph C (1 / 4) 1).minDegree = 1 := by
  classical
  let C : Fin 2 → Fin 1 → Finset (Fin 4) := fun i _ ↦ if i = 0 then {0, 1} else {2, 3}
  have hadj01 : (k22Graph.multipartiteReducedGraph C (1 / 4) 1).Adj (0, 0) (1, 0) :=
    ⟨by decide, complete_pair_two_isUniform_quarter (by decide) (by decide) k22_adj_all, by
      change (1 : ℝ) ≤ (k22Graph.edgeDensity {0, 1} {2, 3} : ℝ)
      rw [complete_pair_edgeDensity_eq_one k22_adj_all (by decide) (by decide)]⟩
  refine ⟨k22Graph, instDecK22Graph, C, inferInstance, hadj01, ?_⟩
  let R := k22Graph.multipartiteReducedGraph C (1 / 4) 1
  have hdeg : ∀ p : Fin 2 × Fin 1, R.degree p = 1 := fun ⟨i, j⟩ ↦ by
    fin_cases j; fin_cases i
    · change #(R.neighborFinset (0, 0)) = 1
      rw [show R.neighborFinset (0, 0) = {(1, 0)} by
        ext ⟨a, b⟩; fin_cases b; fin_cases a
        · simp [SimpleGraph.mem_neighborFinset]
        · exact ⟨fun _ ↦ mem_singleton.2 rfl,
            fun _ ↦ (R.mem_neighborFinset (0, 0) (1, 0)).2 hadj01⟩, card_singleton]
    · change #(R.neighborFinset (1, 0)) = 1
      rw [show R.neighborFinset (1, 0) = {(0, 0)} by
        ext ⟨a, b⟩; fin_cases b; fin_cases a
        · exact ⟨fun _ ↦ mem_singleton.2 rfl,
            fun _ ↦ (R.mem_neighborFinset (1, 0) (0, 0)).2 hadj01.symm⟩
        · simp [SimpleGraph.mem_neighborFinset], card_singleton]
  obtain ⟨p, hp⟩ := R.exists_minimal_degree_vertex; rw [hp, hdeg p]
end Witnesses
end SimpleGraph
