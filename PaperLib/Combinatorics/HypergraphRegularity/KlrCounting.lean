module

public import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
public import PaperLib.Combinatorics.HypergraphRegularity.RandomRamseyRado
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Uniform

import Mathlib.Tactic.Positivity

/-!
# Pair-Edge Counting, Forest Leaf-Peeling, 2-Core Density, and Dense KŁR Counting

This module provides the deterministic combinatorial ingredients for the pure-proof in Lean with
standard axioms of the
probabilistic KŁR theorem (`SimpleGraph.probabilistic_klr`):

1. **Pair-edge sets (`SimpleGraph.pairEdges`)**: bipartite edge sets between disjoint vertex
   classes and lower bounds from sparse `(ε, p)`-regularity.
2. **Forest case (`SimpleGraph.probabilistic_klr_forest`)**: deterministic leaf-peeling embedding
   showing that when every nonempty induced subgraph of `F` has minimum degree `≤ 1`, the
   deletion-resilient KŁR property holds unconditionally for every host graph `G`.
3. **2-core density lower bound (`SimpleGraph.one_lt_maxDensity_of_two_core`)**: any graph `F`
   containing a nonempty 2-core satisfies `1 < m_2(F)`.
4. **One-sided dense counting (`SimpleGraph.exists_sparse_pair_of_few_copies`)**: any bipartite
   container edge-set with fewer than `((d / 4) ^ m / 2) ^ m * n ^ |V_0|` canonical copies of `F`
   contains an `F`-adjacent pair of large subsets with density `< d / 2`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Section 1: Pair-Edge Sets and Sparse-Regular Edge Lower Bounds -/

section PairEdges

variable {V : Type*}

/-- The unordered edges with one endpoint in `X` and one endpoint in `Y`. -/
def pairEdges [DecidableEq V] (X Y : Finset V) : Finset (Sym2 V) :=
  (X ×ˢ Y).image fun p ↦ s(p.1, p.2)

/-- Membership characterization for `SimpleGraph.pairEdges`. -/
@[simp] lemma mem_pairEdges [DecidableEq V] {X Y : Finset V} {e : Sym2 V} :
    e ∈ pairEdges X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, s(x, y) = e := by
  simp only [pairEdges, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Monotonicity of `SimpleGraph.pairEdges` in both vertex sets. -/
lemma pairEdges_mono [DecidableEq V] {X₁ X₂ Y₁ Y₂ : Finset V} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) :
    pairEdges X₁ Y₁ ⊆ pairEdges X₂ Y₂ :=
  image_subset_image (product_subset_product hX hY)

/-- Between disjoint sets `X` and `Y`, `pairEdges X Y` has cardinality `#X * #Y`. -/
lemma card_pairEdges_of_disjoint [DecidableEq V] {X Y : Finset V} (hdisj : Disjoint X Y) :
    #(pairEdges X Y) = #X * #Y := by
  rw [pairEdges, card_image_of_injOn, card_product]
  intro p₁ hp₁ p₂ hp₂ hEq
  rcases mem_product.mp hp₁ with ⟨hx₁, hy₁⟩
  rcases mem_product.mp hp₂ with ⟨hx₂, hy₂⟩
  rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Prod.ext h1 h2
  · exfalso; exact Finset.disjoint_left.mp hdisj hx₁ (h1 ▸ hy₂)

/-- Every edge between disjoint vertex sets `X` and `Y` lies in `(⊤ : SimpleGraph V).edgeFinset`. -/
lemma pairEdges_subset_top_edgeFinset [Fintype V] [DecidableEq V] {X Y : Finset V}
    (hdisj : Disjoint X Y) : pairEdges X Y ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  intro e he
  rcases mem_pairEdges.mp he with ⟨x, hx, y, hy, rfl⟩
  exact mem_edgeFinset.mpr fun hxy ↦
    Finset.disjoint_left.mp hdisj hx ((show x = y from hxy) ▸ hy)

private lemma card_inter_pairEdges_eq_sum_filter [DecidableEq V] {X Y : Finset V}
    (hdisj : Disjoint X Y) (C : Finset (Sym2 V)) :
    #(C ∩ pairEdges X Y) = ∑ x ∈ X, #(Y.filter fun y ↦ s(x, y) ∈ C) := by
  rw [← card_sigma]
  refine (card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    rcases mem_sigma.mp hp with ⟨hx, hy⟩
    rcases mem_filter.mp hy with ⟨hyY, hC⟩
    exact mem_inter.mpr ⟨hC, mem_pairEdges.mpr ⟨p.1, hx, p.2, hyY, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hx₁, hy₁⟩
    rcases mem_sigma.mp hp₂ with ⟨hx₂, hy₂⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exfalso; exact Finset.disjoint_left.mp hdisj hx₁ (h1 ▸ (mem_filter.mp hy₂).1)
  · intro e he
    rcases mem_inter.mp he with ⟨heC, heP⟩
    rcases mem_pairEdges.mp heP with ⟨x, hx, y, hy, rfl⟩
    exact ⟨⟨x, y⟩, mem_sigma.mpr ⟨hx, mem_filter.mpr ⟨hy, heC⟩⟩, rfl⟩

/-- Between disjoint sets `X` and `Y`, `H.edgeFinset ∩ pairEdges X Y` has the same cardinality as
`H.interedges X Y`. -/
lemma card_edgeFinset_inter_pairEdges [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {X Y : Finset V} (hdisj : Disjoint X Y) :
    #(H.edgeFinset ∩ pairEdges X Y) = #(H.interedges X Y) := by
  refine (card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_).symm
  · intro p hp
    rcases H.mem_interedges_iff.mp hp with ⟨hx, hy, hadj⟩
    exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj, mem_pairEdges.mpr ⟨p.1, hx, p.2, hy, rfl⟩⟩
  · intro p₁ hp₁ p₂ hp₂ hEq
    rcases H.mem_interedges_iff.mp hp₁ with ⟨hx₁, hy₁, _⟩
    rcases H.mem_interedges_iff.mp hp₂ with ⟨hx₂, hy₂, _⟩
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext h1 h2
    · exfalso; exact Finset.disjoint_left.mp hdisj hx₁ (h1 ▸ hy₂)
  · intro e he
    rcases mem_inter.mp he with ⟨heH, heP⟩
    rcases mem_pairEdges.mp heP with ⟨x, hx, y, hy, rfl⟩
    exact ⟨(x, y), H.mem_interedges_iff.mpr ⟨hx, hy, mem_edgeFinset.mp heH⟩, rfl⟩

/-- Lower bound on `#(H.interedges X' Y')` from `(ε, p)`-sparse-regularity and density `≥ d` on
`(X, Y)`. -/
lemma interedges_lower_of_sparseRegular (H : SimpleGraph V) [DecidableRel H.Adj]
    {ε d p : ℝ} (hε : 0 < ε) (hp : 0 < p) {X Y X' Y' : Finset V}
    (hreg : ∀ A ⊆ X, ∀ B ⊆ Y, ε * (#X : ℝ) ≤ (#A : ℝ) → ε * (#Y : ℝ) ≤ (#B : ℝ) →
      |(H.edgeDensity A B : ℝ) / p - (H.edgeDensity X Y : ℝ) / p| ≤ ε)
    (hd : d ≤ (H.edgeDensity X Y : ℝ) / p) (hX' : X' ⊆ X) (hY' : Y' ⊆ Y)
    (hXpos : 0 < #X) (hYpos : 0 < #Y)
    (hcX : ε * (#X : ℝ) ≤ (#X' : ℝ)) (hcY : ε * (#Y : ℝ) ≤ (#Y' : ℝ)) :
    (d - ε) * p * (#X' : ℝ) * (#Y' : ℝ) ≤ (#(H.interedges X' Y') : ℝ) := by
  have hdiff := hreg X' hX' Y' hY' hcX hcY
  have hlow : d - ε ≤ (H.edgeDensity X' Y' : ℝ) / p := by
    linarith only [(abs_le.mp hdiff).1, hd]
  have hX'pos : (0 : ℝ) < (#X' : ℝ) :=
    lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hXpos)) hcX
  have hY'pos : (0 : ℝ) < (#Y' : ℝ) :=
    lt_of_lt_of_le (mul_pos hε (Nat.cast_pos.mpr hYpos)) hcY
  have hed : (H.edgeDensity X' Y' : ℝ) =
      (#(H.interedges X' Y') : ℝ) / ((#X' : ℝ) * (#Y' : ℝ)) := by
    rw [edgeDensity_def]; push_cast; rfl
  have hmul : (d - ε) * p ≤ (H.edgeDensity X' Y' : ℝ) := (le_div_iff₀ hp).mp hlow
  rw [hed, le_div_iff₀ (mul_pos hX'pos hY'pos)] at hmul
  linarith only [hmul]

end PairEdges

/-! ### Section 2: Deterministic Leaf-Peeling for Forest Pattern Graphs -/

section ForestCase

private lemma forest_embedding_ind {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (hforest : ∀ S : Finset (Fin m), S.Nonempty → ∃ u ∈ S, #(S.filter (F.Adj u)) ≤ 1)
    {d p : ℝ} (hd₀ : 0 < d) (hp : 0 < p)
    (V : Fin m → Finset (Fin (m * n))) (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hcard : ∀ i, #(V i) = n)
    (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj]
    (hreg : ∀ i j : Fin m, F.Adj i j →
      (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
        min (d / 2) (1 / (4 * (m : ℝ))) * (#(V i) : ℝ) ≤ (#X' : ℝ) →
        min (d / 2) (1 / (4 * (m : ℝ))) * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
        |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤
          min (d / 2) (1 / (4 * (m : ℝ)))) ∧
      d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p)
    (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj]
    (hdel : (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ d / (16 * (m : ℝ)) * p * (n : ℝ) ^ 2) :
    ∀ k : ℕ, ∀ S : Finset (Fin m), #S = k →
      ∀ W : Fin m → Finset (Fin (m * n)),
        (∀ i ∈ S, W i ⊆ V i ∧
          (1 - (#((univ \ S).filter (F.Adj i)) : ℝ) * (1 / (4 * (m : ℝ)))) * (n : ℝ) ≤
            (#(W i) : ℝ)) →
        ∃ f : ↥S → Fin (m * n),
          (∀ i : ↥S, f i ∈ W i.val) ∧ ∀ i j : ↥S, F.Adj i.val j.val → H'.Adj (f i) (f j) := by
  let η : ℝ := 1 / (4 * (m : ℝ))
  let ε : ℝ := min (d / 2) η
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by positivity
  have hε_pos : 0 < ε := lt_min (by positivity) hη_pos
  have hε_le_d : ε ≤ d / 2 := min_le_left _ _
  have hε_le_η : ε ≤ η := min_le_right _ _
  have hη_le_half : η ≤ 1 / 2 := by
    dsimp only [η]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith only [hm3]
  intro k
  induction k with
  | zero =>
    intro S hS W _
    have hSe : S = ∅ := card_eq_zero.mp hS
    subst hSe
    exact ⟨fun i ↦ False.elim (notMem_empty i.val i.property),
      fun i ↦ False.elim (notMem_empty i.val i.property), fun i ↦ False.elim
          (notMem_empty i.val i.property)⟩
  | succ k ih =>
    intro S hS W hW
    have hSne : S.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, huS, hdeg⟩ := hforest S hSne
    let S' := S.erase u
    have hS'card : #S' = k := by rw [card_erase_of_mem huS, hS]; omega
    have hW_half : ∀ i ∈ S, (1 / 2 : ℝ) * (n : ℝ) ≤ (#(W i) : ℝ) := fun i hi ↦ by
      have hc : (#((univ \ S).filter (F.Adj i)) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin m)
      have h1 : (#((univ \ S).filter (F.Adj i)) : ℝ) * η ≤ 1 / 4 := by
        calc (#((univ \ S).filter (F.Adj i)) : ℝ) * η
            ≤ (m : ℝ) * (1 / (4 * (m : ℝ))) := mul_le_mul_of_nonneg_right hc hη_pos.le
          _ = 1 / 4 := by field_simp [hm_pos.ne']
      have h2 : (1 - (#((univ \ S).filter (F.Adj i)) : ℝ) * η) * (n : ℝ) ≤ (#(W i) : ℝ) :=
        (hW i hi).2
      have h3 : (1 / 2 : ℝ) * (n : ℝ) ≤
          (1 - (#((univ \ S).filter (F.Adj i)) : ℝ) * η) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith only [h1]) hn_pos.le
      exact h3.trans h2
    have hnbr_eq : S'.filter (F.Adj u) = S.filter (F.Adj u) := by
      ext v; simp only [S', mem_filter, mem_erase]
      exact ⟨fun ⟨⟨_, hvS⟩, huv⟩ ↦ ⟨hvS, huv⟩,
        fun ⟨hvS, huv⟩ ↦ ⟨⟨(F.ne_of_adj huv).symm, hvS⟩, huv⟩⟩
    have hdeg' : #(S'.filter (F.Adj u)) ≤ 1 := hnbr_eq ▸ hdeg
    have hfilter_no_adj : ∀ i ∈ S', ¬ F.Adj u i →
        #((univ \ S').filter (F.Adj i)) = #((univ \ S).filter (F.Adj i)) := fun i _ hno ↦ by
      congr 1; ext w
      simp only [S', mem_filter, mem_sdiff, mem_univ, true_and, mem_erase, not_and]
      constructor
      · intro ⟨hw, hiw⟩
        refine ⟨fun hwS ↦ ?_, hiw⟩
        have hwu : w = u := by by_contra hne; exact hw hne hwS
        exact hno (hwu ▸ hiw).symm
      · intro ⟨hwS, hiw⟩
        exact ⟨fun _ hw' ↦ absurd hw' hwS, hiw⟩
    by_cases hzero : #(S'.filter (F.Adj u)) = 0
    · have hno_nbr : ∀ i ∈ S', ¬ F.Adj u i := fun i hiS' hadj ↦ by
        have hmem : i ∈ S'.filter (F.Adj u) := mem_filter.mpr ⟨hiS', hadj⟩
        rw [card_eq_zero.mp hzero] at hmem; exact notMem_empty i hmem
      obtain ⟨g, hgW, hgAdj⟩ := ih S' hS'card W fun i hiS' ↦ by
        rw [hfilter_no_adj i hiS' (hno_nbr i hiS')]
        exact hW i (mem_of_mem_erase hiS')
      have hWune : (W u).Nonempty := card_pos.mp <| by
        have : (0 : ℝ) < (#(W u) : ℝ) := lt_of_lt_of_le (by positivity) (hW_half u huS)
        exact_mod_cast this
      obtain ⟨x₀, hx₀⟩ := hWune
      refine ⟨fun i ↦ if h : i.val =
          u then x₀ else g ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h
        · exact h ▸ hx₀
        · exact hgW ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩
      · intro i j hij
        have hi : i.val ≠ u := fun h ↦
          hno_nbr j.val (mem_erase.mpr ⟨(F.ne_of_adj (h ▸ hij)).symm, j.property⟩) (h ▸ hij)
        have hj : j.val ≠ u := fun h ↦
          hno_nbr i.val (mem_erase.mpr ⟨hi, i.property⟩) (h ▸ hij).symm
        simp only [hi, hj, ↓reduceDIte]
        exact hgAdj ⟨i.val, mem_erase.mpr ⟨hi, i.property⟩⟩ ⟨j.val, mem_erase.mpr ⟨hj,
            j.property⟩⟩ hij
    · have hone : #(S'.filter (F.Adj u)) = 1 := by omega
      obtain ⟨v, hv_eq⟩ := card_eq_one.mp hone
      have hv_mem : v ∈ S'.filter (F.Adj u) := hv_eq ▸ mem_singleton_self v
      rcases mem_filter.mp hv_mem with ⟨hvS', huv⟩
      have hvS : v ∈ S := mem_of_mem_erase hvS'
      have hvu : v ≠ u := (mem_erase.mp hvS').1
      let W' : Fin m → Finset (Fin (m * n)) := fun i ↦
        if i = v then (W v).filter fun y ↦ ∃ x ∈ W u, H'.Adj y x else W i
      let A : Finset (Fin (m * n)) := W v \ W' v
      have hW'v_sub : W' v ⊆ W v := by simp only [W', ↓reduceIte]; exact filter_subset _ _
      have hA_le : (#A : ℝ) ≤ η * (n : ℝ) := by
        by_contra hgt; push Not at hgt
        have hAsub : A ⊆ V v := sdiff_subset.trans (hW v hvS).1
        have hWusub : W u ⊆ V u := (hW u huS).1
        have hcA : ε * (#(V v) : ℝ) ≤ (#A : ℝ) := by
          rw [hcard v]; exact (mul_le_mul_of_nonneg_right hε_le_η hn_pos.le).trans hgt.le
        have hcWu : ε * (#(V u) : ℝ) ≤ (#(W u) : ℝ) := by
          rw [hcard u]
          exact (mul_le_mul_of_nonneg_right (hε_le_η.trans hη_le_half) hn_pos.le).trans
            (hW_half u huS)
        have hlow := interedges_lower_of_sparseRegular H hε_pos hp (hreg v u huv.symm).1
          (hreg v u huv.symm).2 hAsub hWusub (by rw [hcard v]; omega) (by rw [hcard u]; omega)
          hcA hcWu
        have hdisjAW : Disjoint A (W u) := (hdisj hvu).mono hAsub hWusub
        have hcard_le : #(H.interedges A (W u)) ≤ #(H.edgeFinset \ H'.edgeFinset) := by
          refine card_le_card_of_injOn (fun q ↦ s(q.1, q.2)) ?_ ?_
          · intro q hq
            rcases H.mem_interedges_iff.mp hq with ⟨hyA, hxWu, hadj⟩
            refine mem_sdiff.mpr ⟨mem_edgeFinset.mpr hadj, fun hH' ↦ ?_⟩
            have hyW' : q.1 ∈ W' v := by
              simp only [W', ↓reduceIte, mem_filter]
              exact ⟨(mem_sdiff.mp hyA).1, q.2, hxWu, mem_edgeFinset.mp hH'⟩
            exact (mem_sdiff.mp hyA).2 hyW'
          · intro q₁ hq₁ q₂ hq₂ hEq
            rcases H.mem_interedges_iff.mp hq₁ with ⟨hy₁, hx₁, _⟩
            rcases H.mem_interedges_iff.mp hq₂ with ⟨hy₂, hx₂, _⟩
            rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, _⟩
            · exact Prod.ext h1 h2
            · exfalso; exact Finset.disjoint_left.mp hdisjAW hy₁ (h1 ▸ hx₂)
        have hcast : (#(H.interedges A (W u)) : ℝ) ≤ d / (16 * (m : ℝ)) * p * (n : ℝ) ^ 2 :=
          (Nat.cast_le.mpr hcard_le).trans hdel
        have hd_sub_nn : 0 ≤ d - ε := by linarith only [hd₀, hε_le_d]
        have h1 : (d / 2) * p * (η * (n : ℝ)) < (d - ε) * p * (#A : ℝ) :=
          calc (d / 2) * p * (η * (n : ℝ))
              < (d / 2) * p * (#A : ℝ) := mul_lt_mul_of_pos_left hgt (by positivity)
            _ ≤ (d - ε) * p * (#A : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hε_le_d]) hp.le)
                  (Nat.cast_nonneg _)
        have h2 : (d / 2) * p * (η * (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ)) <
            (d - ε) * p * (#A : ℝ) * (#(W u) : ℝ) :=
          calc (d / 2) * p * (η * (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ))
              < (d - ε) * p * (#A : ℝ) * ((1 / 2 : ℝ) * (n : ℝ)) :=
                mul_lt_mul_of_pos_right h1 (by positivity)
            _ ≤ (d - ε) * p * (#A : ℝ) * (#(W u) : ℝ) :=
                mul_le_mul_of_nonneg_left (hW_half u huS)
                  (mul_nonneg (mul_nonneg hd_sub_nn hp.le) (Nat.cast_nonneg _))
        have heq : d / (16 * (m : ℝ)) * p * (n : ℝ) ^ 2 =
            (d / 2) * p * (η * (n : ℝ)) * ((1 / 2 : ℝ) * (n : ℝ)) := by
          dsimp only [η]; field_simp [hm_pos.ne']; ring
        linarith only [hlow, hcast, h2, heq]
      obtain ⟨g, hgW', hgAdj⟩ := ih S' hS'card W' fun i hiS' ↦ by
        by_cases hiv : i = v
        · subst hiv
          refine ⟨hW'v_sub.trans (hW i hvS).1, ?_⟩
          have hcard_ins : #((univ \ S').filter (F.Adj i)) =
              #((univ \ S).filter (F.Adj i)) + 1 := by
            have hEq : (univ \ S').filter (F.Adj i) =
                insert u ((univ \ S).filter (F.Adj i)) := by
              ext w
              simp only [S', mem_filter, mem_sdiff, mem_univ, true_and, mem_erase,
                mem_insert, not_and]
              constructor
              · intro ⟨hw, hiw⟩
                by_cases hwu : w = u
                · exact Or.inl hwu
                · exact Or.inr ⟨fun hwS ↦ hw hwu hwS, hiw⟩
              · rintro (rfl | ⟨hwS, hiw⟩)
                · exact ⟨fun h _ ↦ absurd rfl h, huv.symm⟩
                · exact ⟨fun _ hw' ↦ absurd hw' hwS, hiw⟩
            rw [hEq, card_insert_of_notMem]
            simp only [mem_filter, mem_sdiff, mem_univ, true_and]
            exact fun h ↦ h.1 huS
          have hsub_add : #(W' i) + #A = #(W i) := by
            dsimp only [A]; rw [add_comm]; exact card_sdiff_add_card_eq_card hW'v_sub
          have hcast_eq : (#(W' i) : ℝ) + (#A : ℝ) = (#(W i) : ℝ) := by exact_mod_cast hsub_add
          have hcnt : (#((univ \ S').filter (F.Adj i)) : ℝ) =
              (#((univ \ S).filter (F.Adj i)) : ℝ) + 1 := by exact_mod_cast hcard_ins
          have hWi : (1 - (#((univ \ S).filter (F.Adj i)) : ℝ) * η) * (n : ℝ) ≤ (#(W i) : ℝ) :=
            (hW i hvS).2
          have hlin : (1 - ((#((univ \ S).filter (F.Adj i)) : ℝ) + 1) * η) * (n : ℝ) =
              (1 - (#((univ \ S).filter (F.Adj i)) : ℝ) * η) * (n : ℝ) - η * (n : ℝ) := by ring
          rw [hcnt]
          change (1 - ((#((univ \ S).filter (F.Adj i)) : ℝ) + 1) * η) * (n : ℝ) ≤ (#(W' i) : ℝ)
          linarith only [hlin, hWi, hcast_eq, hA_le]
        · have hno : ¬ F.Adj u i := fun hadj ↦ by
            have hmem : i ∈ ({v} : Finset (Fin m)) := hv_eq ▸ mem_filter.mpr ⟨hiS', hadj⟩
            exact hiv (mem_singleton.mp hmem)
          simp only [W', hiv, ↓reduceIte]
          rw [hfilter_no_adj i hiS' hno]
          exact hW i (mem_of_mem_erase hiS')
      have hgv : g ⟨v, hvS'⟩ ∈ W' v := hgW' ⟨v, hvS'⟩
      simp only [W', ↓reduceIte, mem_filter] at hgv
      obtain ⟨_, x₀, hx₀Wu, hadj_vx₀⟩ := hgv
      refine ⟨fun i ↦ if h : i.val =
          u then x₀ else g ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩, ?_, ?_⟩
      · intro i; dsimp only; split_ifs with h
        · exact h ▸ hx₀Wu
        · have hsub : ∀ j : Fin m, W' j ⊆ W j := fun j ↦ by
            dsimp only [W']; split_ifs with hjv
            · subst hjv; exact filter_subset _ _
            · exact Subset.rfl
          exact hsub i.val (hgW' ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩)
      · intro i j hij
        by_cases hi : i.val = u
        · have hj : j.val ≠ u := (F.ne_of_adj (hi ▸ hij)).symm
          have hjv : j.val = v := by
            have hmem : j.val ∈ ({v} : Finset (Fin m)) :=
              hv_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hj, j.property⟩, hi ▸ hij⟩
            exact mem_singleton.mp hmem
          simp only [hi, hj, ↓reduceDIte]
          have hsub : (⟨j.val, mem_erase.mpr ⟨hj, j.property⟩⟩ : ↥S') = ⟨v, hvS'⟩ := Subtype.ext hjv
          rw [hsub]; exact hadj_vx₀.symm
        · by_cases hj : j.val = u
          · have hiv : i.val = v := by
              have hmem : i.val ∈ ({v} : Finset (Fin m)) :=
                hv_eq ▸ mem_filter.mpr ⟨mem_erase.mpr ⟨hi, i.property⟩, (hj ▸ hij).symm⟩
              exact mem_singleton.mp hmem
            simp only [hi, hj, ↓reduceDIte]
            have hsub : (⟨i.val, mem_erase.mpr ⟨hi, i.property⟩⟩ : ↥S') = ⟨v, hvS'⟩ :=
                Subtype.ext hiv
            rw [hsub]; exact hadj_vx₀
          · simp only [hi, hj, ↓reduceDIte]
            exact hgAdj ⟨i.val, mem_erase.mpr ⟨hi, i.property⟩⟩ ⟨j.val, mem_erase.mpr ⟨hj,
                j.property⟩⟩ hij

/-- Probabilistic KŁR theorem in the forest case: when every nonempty induced subgraph of `F` has a
vertex of degree `≤ 1`, the deletion-resilient KŁR property holds deterministically for every host
graph, giving probability `1`. -/
theorem probabilistic_klr_forest {m : ℕ} (hm : 3 ≤ m)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (hforest : ∀ S : Finset (Fin m), S.Nonempty → ∃ u ∈ S, #(S.filter (F.Adj u)) ≤ 1)
    {d : ℝ} (hd₀ : 0 < d) :
    ∃ β > 0, ∃ ε > 0, ∃ C > 0, ∃ c₁ > 0,
      ∀ (n : ℕ), 1 ≤ n → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        C * (n : ℝ) ^ (-(1 / F.toUniformHypergraph.maxDensity)) ≤ p →
        1 - Real.exp (-c₁ * p * (n : ℝ) ^ 2) ≤
          ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
            Set.indicator
              {E | ∀ (V : Fin m → Finset (Fin (m * n))),
                Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
                ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
                  (∀ i j : Fin m, F.Adj i j →
                    (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
                      ε * (#(V i) : ℝ) ≤ (#X' : ℝ) → ε * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
                      |(H.edgeDensity X' Y' : ℝ) / p -
                        (H.edgeDensity (V i) (V j) : ℝ) / p| ≤ ε) ∧
                    d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
                  ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
                    (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ β * p * (n : ℝ) ^ 2 →
                    ∃ f : Fin m → Fin (m * n),
                      (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)}
              (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨d / (16 * (m : ℝ)), by positivity, min (d / 2) (1 / (4 * (m : ℝ))),
    lt_min (by positivity) (by positivity), 1, zero_lt_one, 1, zero_lt_one,
    fun n hn p hp₀ _ _ ↦ ?_⟩
  have hgood : ∀ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
      E ∈ {E | ∀ (V : Fin m → Finset (Fin (m * n))),
        Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
        ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
          (∀ i j : Fin m, F.Adj i j →
            (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
              min (d / 2) (1 / (4 * (m : ℝ))) * (#(V i) : ℝ) ≤ (#X' : ℝ) →
              min (d / 2) (1 / (4 * (m : ℝ))) * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
              |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤
                min (d / 2) (1 / (4 * (m : ℝ)))) ∧
            d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
          ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
            (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ d / (16 * (m : ℝ)) * p * (n : ℝ) ^ 2 →
            ∃ f : Fin m → Fin (m * n),
              (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)} := by
    intro E _ V hdisj hcard H _ _ hreg H' _ _ hdel
    obtain ⟨f, hfV, hfAdj⟩ := forest_embedding_ind hm hn F hforest hd₀ hp₀ V hdisj hcard H hreg
      H' hdel m univ (by rw [card_univ, Fintype.card_fin]) V fun i _ ↦ by
        simp only [Finset.sdiff_self, filter_empty, card_empty, Nat.cast_zero,
          zero_mul, sub_zero, one_mul, hcard i]
        exact ⟨Subset.rfl, le_rfl⟩
    exact ⟨fun i ↦ f ⟨i, mem_univ i⟩, fun i ↦ hfV ⟨i, mem_univ i⟩,
      fun i j hij ↦ hfAdj ⟨i, mem_univ i⟩ ⟨j, mem_univ j⟩ hij⟩
  have hsum : ∑ E ∈ (⊤ : SimpleGraph (Fin (m * n))).edgeFinset.powerset,
      Set.indicator
        {E | ∀ (V : Fin m → Finset (Fin (m * n))),
          Pairwise (fun i j ↦ Disjoint (V i) (V j)) → (∀ i, #(V i) = n) →
          ∀ (H : SimpleGraph (Fin (m * n))) [DecidableRel H.Adj], H ≤ edgeSampleGraph E →
            (∀ i j : Fin m, F.Adj i j →
              (∀ X' ⊆ V i, ∀ Y' ⊆ V j,
                min (d / 2) (1 / (4 * (m : ℝ))) * (#(V i) : ℝ) ≤ (#X' : ℝ) →
                min (d / 2) (1 / (4 * (m : ℝ))) * (#(V j) : ℝ) ≤ (#Y' : ℝ) →
                |(H.edgeDensity X' Y' : ℝ) / p - (H.edgeDensity (V i) (V j) : ℝ) / p| ≤
                  min (d / 2) (1 / (4 * (m : ℝ)))) ∧
              d ≤ (H.edgeDensity (V i) (V j) : ℝ) / p) →
            ∀ (H' : SimpleGraph (Fin (m * n))) [DecidableRel H'.Adj], H' ≤ H →
              (#(H.edgeFinset \ H'.edgeFinset) : ℝ) ≤ d / (16 * (m : ℝ)) * p * (n : ℝ) ^ 2 →
              ∃ f : Fin m → Fin (m * n),
                (∀ i, f i ∈ V i) ∧ ∀ i j : Fin m, F.Adj i j → H'.Adj (f i) (f j)}
        (Finset.bernoulliWeight p (⊤ : SimpleGraph (Fin (m * n))).edgeFinset) E = 1 := by
    rw [sum_congr rfl fun E hE ↦ Set.indicator_of_mem (hgood E hE) _,
      Finset.sum_bernoulliWeight_powerset]
  rw [hsum]
  linarith [Real.exp_pos (-1 * p * (n : ℝ) ^ 2)]

end ForestCase

/-! ### Section 3: 2-Core Density Lower Bound (`1 < m_2(F)`) -/

section TwoCoreDensity

/-- Any graph `F` with a nonempty 2-core satisfies `1 < F.toUniformHypergraph.maxDensity`. -/
theorem one_lt_maxDensity_of_two_core {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    {S : Finset (Fin m)} (hSne : S.Nonempty) (hdeg : ∀ u ∈ S, 2 ≤ #(S.filter (F.Adj u))) :
    1 < F.toUniformHypergraph.maxDensity := by
  have hS3 : 3 ≤ #S := by
    obtain ⟨u, hu⟩ := hSne
    have hsub : insert u (S.filter (F.Adj u)) ⊆ S :=
      insert_subset hu (filter_subset _ _)
    have hnot : u ∉ S.filter (F.Adj u) := fun h ↦ F.ne_of_adj (mem_filter.mp h).2 rfl
    have h1 := card_le_card hsub
    rw [card_insert_of_notMem hnot] at h1
    have := hdeg u hu
    omega
  let E' : Finset (Finset (Fin m)) := F.toUniformHypergraph.edges.filter (· ⊆ S)
  have hdeg_le : ∀ u ∈ S, 2 ≤ #(E'.filter (u ∈ ·)) := fun u hu ↦ by
    refine (hdeg u hu).trans ?_
    refine card_le_card_of_injOn (fun v ↦ ({u, v} : Finset (Fin m))) ?_ ?_
    · intro v hv
      rcases mem_filter.mp hv with ⟨hvS, huv⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨?_, ?_⟩, mem_insert_self u {v}⟩
      · exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr huv
      · exact insert_subset hu (singleton_subset_iff.mpr hvS)
    · intro v₁ hv₁ v₂ _ hEq
      have hne₁ : v₁ ≠ u := (F.ne_of_adj (mem_filter.mp hv₁).2).symm
      have hv₁_mem : v₁ ∈ ({u, v₂} : Finset (Fin m)) := by
        have : ({u, v₁} : Finset (Fin m)) = {u, v₂} := hEq
        exact this ▸ mem_insert_of_mem (mem_singleton_self v₁)
      rcases mem_insert.mp hv₁_mem with rfl | hmem
      · exact absurd rfl hne₁
      · exact mem_singleton.mp hmem
  have hdouble : 2 * #S ≤ 2 * #E' := by
    have h1 : 2 * #S ≤ ∑ u ∈ S, #(E'.filter (u ∈ ·)) := by
      calc 2 * #S = ∑ _u ∈ S, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S, #(E'.filter (u ∈ ·)) := sum_le_sum hdeg_le
    have h2 : ∑ u ∈ S, #(E'.filter (u ∈ ·)) = 2 * #E' := by
      simp_rw [card_filter]
      rw [sum_comm]
      have hterm : ∀ e ∈ E', (∑ u ∈ S, if u ∈ e then 1 else 0) = 2 := fun e he ↦ by
        rcases mem_filter.mp he with ⟨heF, heS⟩
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr heS]
        exact F.toUniformHypergraph.edge_card e heF
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm]
    omega
  have hSE' : #S ≤ #E' := by omega
  have hbiU : E'.biUnion id = S := by
    refine Subset.antisymm (biUnion_subset.mpr fun e he ↦ (mem_filter.mp he).2) fun u hu ↦ ?_
    have hpos : 0 < #(E'.filter (u ∈ ·)) := lt_of_lt_of_le (by omega) (hdeg_le u hu)
    obtain ⟨e, he⟩ := card_pos.mp hpos
    rcases mem_filter.mp he with ⟨heE', hue⟩
    exact mem_biUnion.mpr ⟨e, heE', hue⟩
  have hle := TauCeti.UniformHypergraph.le_maxDensity_of_subset (F := F.toUniformHypergraph)
    (filter_subset _ _) (by omega : 2 ≤ #E')
  rw [hbiU] at hle
  have hden : (0 : ℝ) < (#S : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (#S : ℝ) := by exact_mod_cast hS3
    linarith
  have hgt : (1 : ℝ) < ((#E' : ℝ) - 1) / ((#S : ℝ) - 2) := by
    rw [one_lt_div hden]
    have : (#S : ℝ) ≤ (#E' : ℝ) := by exact_mod_cast hSE'
    linarith
  exact hgt.trans_le hle

end TwoCoreDensity

/-! ### Section 4: One-Sided Dense Counting Contrapositive -/

section DenseCounting

/-- Canonical embeddings of `F[S]` into vertex subsets `W` whose edges lie in `C`. -/
def copiesOn {m n : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (S : Finset (Fin m)) (W : Fin m → Finset (Fin (m * n)))
    (C : Finset (Sym2 (Fin (m * n)))) : Finset (↥S → Fin (m * n)) :=
  (Fintype.piFinset fun i : ↥S ↦ W i.val).filter fun f ↦
    ∀ i j : ↥S, F.Adj i.val j.val → s(f i, f j) ∈ C

/-- Membership characterization for `SimpleGraph.copiesOn`. -/
@[simp] lemma mem_copiesOn {m n : ℕ} {F : SimpleGraph (Fin m)} [DecidableRel F.Adj]
    {S : Finset (Fin m)} {W : Fin m → Finset (Fin (m * n))}
    {C : Finset (Sym2 (Fin (m * n)))} {f : ↥S → Fin (m * n)} :
    f ∈ copiesOn F S W C ↔
      (∀ i : ↥S, f i ∈ W i.val) ∧ ∀ i j : ↥S, F.Adj i.val j.val → s(f i, f j) ∈ C := by
  simp only [copiesOn, mem_filter, Fintype.mem_piFinset]

private lemma card_copiesOn_lower {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1)
    (V : Fin m → Finset (Fin (m * n))) (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (C : Finset (Sym2 (Fin (m * n))))
    (hdense : ∀ i j : Fin m, F.Adj i j → ∀ X ⊆ V i, ∀ Y ⊆ V j,
      (d / 4) ^ m / (2 * (m : ℝ)) * (n : ℝ) ≤ (#X : ℝ) →
      (d / 4) ^ m / (2 * (m : ℝ)) * (n : ℝ) ≤ (#Y : ℝ) →
      (d / 2) * (#X : ℝ) * (#Y : ℝ) ≤ (#(C ∩ pairEdges X Y) : ℝ)) :
    ∀ k : ℕ, ∀ S : Finset (Fin m), #S = k →
      ∀ W : Fin m → Finset (Fin (m * n)),
        (∀ i ∈ S, W i ⊆ V i ∧ (d / 4) ^ (m - #S) * (n : ℝ) ≤ (#(W i) : ℝ)) →
        ((d / 4) ^ m / 2) ^ #S * (n : ℝ) ^ #S ≤ (#(copiesOn F S W C) : ℝ) := by
  let α : ℝ := d / 4
  let η : ℝ := α ^ m / (2 * (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by dsimp only [α]; linarith
  have hη_pos : 0 < η := by positivity
  have hη_le_αm : η ≤ α ^ m := by
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 * (m : ℝ) := by
      have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    nlinarith [pow_pos hα_pos m]
  intro k
  induction k with
  | zero =>
    intro S hS W _
    have hSe : S = ∅ := card_eq_zero.mp hS
    subst hSe
    have hcard1 : #(copiesOn F ∅ W C) = 1 := by
      have hfilt : copiesOn F ∅ W C = Fintype.piFinset fun i : ↥(∅ : Finset (Fin m)) ↦ W i.val := by
        refine filter_true_of_mem fun f _ i ↦ False.elim (notMem_empty i.val i.property)
      rw [hfilt, Fintype.card_piFinset]
      simp only [univ_eq_empty, prod_empty]
    rw [card_empty, pow_zero, pow_zero, one_mul, hcard1, Nat.cast_one]
  | succ k ih =>
    intro S hS W hW
    have hSne : S.Nonempty := card_pos.mp (by omega)
    have hSm : #S ≤ m := (card_le_univ S).trans_eq (Fintype.card_fin m)
    obtain ⟨u, huS⟩ := hSne
    let S' := S.erase u
    have hS'card : #S' = k := by rw [card_erase_of_mem huS, hS]; omega
    let B : Fin m → Finset (Fin (m * n)) := fun j ↦
      (W u).filter fun x ↦ (#((W j).filter fun y ↦ s(x, y) ∈ C) : ℝ) < α * (#(W j) : ℝ)
    have hB_lt : ∀ j ∈ S'.filter (F.Adj u), (#(B j) : ℝ) < η * (n : ℝ) := fun j hj ↦ by
      rcases mem_filter.mp hj with ⟨hjS', huj⟩
      have hjS : j ∈ S := mem_of_mem_erase hjS'
      by_contra hge; push Not at hge
      have hBj_pos : 0 < #(B j) := by
        have : (0 : ℝ) < (#(B j) : ℝ) := lt_of_lt_of_le (mul_pos hη_pos hn_pos) hge
        exact_mod_cast this
      have hBj_sub : B j ⊆ V u := (filter_subset _ _).trans (hW u huS).1
      have hWj_sub : W j ⊆ V j := (hW j hjS).1
      have hWj_ge_αm : α ^ m * (n : ℝ) ≤ (#(W j) : ℝ) := by
        calc α ^ m * (n : ℝ)
            ≤ α ^ (m - #S) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hα_pos.le hα_le (Nat.sub_le m #S)) hn_pos.le
          _ ≤ (#(W j) : ℝ) := (hW j hjS).2
      have hWj_ge_η : η * (n : ℝ) ≤ (#(W j) : ℝ) :=
        (mul_le_mul_of_nonneg_right hη_le_αm hn_pos.le).trans hWj_ge_αm
      have hlow := hdense u j huj (B j) hBj_sub (W j) hWj_sub hge hWj_ge_η
      have hdisjBW : Disjoint (B j) (W j) :=
        (hdisj (F.ne_of_adj huj)).mono hBj_sub hWj_sub
      have hsum_eq : (#(C ∩ pairEdges (B j) (W j)) : ℝ) =
          ∑ x ∈ B j, (#((W j).filter fun y ↦ s(x, y) ∈ C) : ℝ) := by
        rw [card_inter_pairEdges_eq_sum_filter hdisjBW C]; push_cast; rfl
      have hsum_lt : ∑ x ∈ B j, (#((W j).filter fun y ↦ s(x, y) ∈ C) : ℝ) <
          ∑ _x ∈ B j, α * (#(W j) : ℝ) :=
        sum_lt_sum_of_nonempty (card_pos.mp hBj_pos) fun x hx ↦ (mem_filter.mp hx).2
      rw [sum_const, nsmul_eq_mul] at hsum_lt
      have hWj_pos : (0 : ℝ) < (#(W j) : ℝ) :=
        lt_of_lt_of_le (mul_pos (pow_pos hα_pos m) hn_pos) hWj_ge_αm
      have hBj_posR : (0 : ℝ) < (#(B j) : ℝ) := Nat.cast_pos.mpr hBj_pos
      have hstep : (#(B j) : ℝ) * (α * (#(W j) : ℝ)) < (d / 2) * (#(B j) : ℝ) * (#(W j) : ℝ) := by
        dsimp only [α]; nlinarith
      linarith only [hlow, hsum_eq, hsum_lt, hstep]
    let Gu : Finset (Fin (m * n)) := W u \ (S'.filter (F.Adj u)).biUnion B
    have hGu_ge : (α ^ m / 2) * (n : ℝ) ≤ (#Gu : ℝ) := by
      have hbiU_le : (#((S'.filter (F.Adj u)).biUnion B) : ℝ) ≤ (α ^ m / 2) * (n : ℝ) := by
        have h1 : (#((S'.filter (F.Adj u)).biUnion B) : ℝ) ≤
            ∑ j ∈ S'.filter (F.Adj u), (#(B j) : ℝ) := by
          exact_mod_cast card_biUnion_le
        have h2 : ∑ j ∈ S'.filter (F.Adj u), (#(B j) : ℝ) ≤
            (#(S'.filter (F.Adj u)) : ℝ) * (η * (n : ℝ)) := by
          calc ∑ j ∈ S'.filter (F.Adj u), (#(B j) : ℝ)
              ≤ ∑ _j ∈ S'.filter (F.Adj u), η * (n : ℝ) :=
                sum_le_sum fun j hj ↦ (hB_lt j hj).le
            _ = (#(S'.filter (F.Adj u)) : ℝ) * (η * (n : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        have h3 : (#(S'.filter (F.Adj u)) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (card_le_univ _).trans_eq (Fintype.card_fin m)
        calc (#((S'.filter (F.Adj u)).biUnion B) : ℝ)
            ≤ (#(S'.filter (F.Adj u)) : ℝ) * (η * (n : ℝ)) := h1.trans h2
          _ ≤ (m : ℝ) * (η * (n : ℝ)) := mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (α ^ m / 2) * (n : ℝ) := by dsimp only [η]; field_simp [hm_pos.ne']
      have hWu_le : #(W u) ≤ #Gu + #((S'.filter (F.Adj u)).biUnion B) := by
        calc #(W u) ≤ #(Gu ∪ (S'.filter (F.Adj u)).biUnion B) :=
              card_le_card fun x hx ↦ by
                by_cases h : x ∈ (S'.filter (F.Adj u)).biUnion B
                · exact mem_union_right _ h
                · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
          _ ≤ #Gu + #((S'.filter (F.Adj u)).biUnion B) := card_union_le _ _
      have hWu_ge : α ^ m * (n : ℝ) ≤ (#(W u) : ℝ) := by
        calc α ^ m * (n : ℝ)
            ≤ α ^ (m - #S) * (n : ℝ) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_of_le_one hα_pos.le hα_le (Nat.sub_le m #S)) hn_pos.le
          _ ≤ (#(W u) : ℝ) := (hW u huS).2
      have hWu_cast : (#(W u) : ℝ) ≤ (#Gu : ℝ) + (#((S'.filter (F.Adj u)).biUnion B) : ℝ) := by
        exact_mod_cast hWu_le
      linarith only [hbiU_le, hWu_ge, hWu_cast]
    let Wx : Fin (m * n) → Fin m → Finset (Fin (m * n)) := fun x j ↦
      if F.Adj u j then (W j).filter fun y ↦ s(x, y) ∈ C else W j
    have hWx_ih : ∀ x ∈ Gu, (α ^ m / 2) ^ k * (n : ℝ) ^ k ≤
        (#(copiesOn F S' (Wx x) C) : ℝ) := fun x hxGu ↦ by
      have hih := ih S' hS'card (Wx x) fun j hjS' ↦ by
        have hjS : j ∈ S := mem_of_mem_erase hjS'
        by_cases huj : F.Adj u j
        · simp only [Wx, huj, ↓reduceIte]
          refine ⟨(filter_subset _ _).trans (hW j hjS).1, ?_⟩
          have hx_notB : x ∉ B j := fun hxB ↦
            (mem_sdiff.mp hxGu).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨hjS', huj⟩, hxB⟩)
          have hge : α * (#(W j) : ℝ) ≤ (#((W j).filter fun y ↦ s(x, y) ∈ C) : ℝ) := by
            by_contra hlt; push Not at hlt
            exact hx_notB (mem_filter.mpr ⟨(mem_sdiff.mp hxGu).1, hlt⟩)
          have hexp : m - #S' = (m - #S) + 1 := by omega
          rw [hexp, pow_succ', mul_assoc]
          exact (mul_le_mul_of_nonneg_left (hW j hjS).2 hα_pos.le).trans hge
        · simp only [Wx, huj, ↓reduceIte]
          refine ⟨(hW j hjS).1, ?_⟩
          calc α ^ (m - #S') * (n : ℝ)
              ≤ α ^ (m - #S) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_of_le_one hα_pos.le hα_le (by omega)) hn_pos.le
            _ ≤ (#(W j) : ℝ) := (hW j hjS).2
      rwa [hS'card] at hih
    have hcard_sigma : ∑ x ∈ Gu, #(copiesOn F S' (Wx x) C) ≤ #(copiesOn F S W C) := by
      rw [← card_sigma]
      refine card_le_card_of_injOn
        (fun p (i : ↥S) ↦ if h : i.val =
            u then p.1 else p.2 ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩) ?_ ?_
      · intro p hp
        rcases mem_sigma.mp hp with ⟨hxGu, hg⟩
        rcases mem_filter.mp hg with ⟨hg_pi, hg_adj⟩
        refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, fun i j hij ↦ ?_⟩
        · dsimp only; split_ifs with h
          · exact h ▸ (mem_sdiff.mp hxGu).1
          · have hmem := Fintype.mem_piFinset.mp hg_pi ⟨i.val, mem_erase.mpr ⟨h, i.property⟩⟩
            dsimp only [Wx] at hmem
            split_ifs at hmem
            · exact (mem_filter.mp hmem).1
            · exact hmem
        · by_cases hi : i.val = u
          · have hj : j.val ≠ u := (F.ne_of_adj (hi ▸ hij)).symm
            simp only [hi, hj, ↓reduceDIte]
            have hmem := Fintype.mem_piFinset.mp hg_pi ⟨j.val, mem_erase.mpr ⟨hj, j.property⟩⟩
            have huj : F.Adj u j.val := hi ▸ hij
            simp only [Wx, huj, ↓reduceIte, mem_filter] at hmem
            exact hmem.2
          · by_cases hj : j.val = u
            · simp only [hi, hj, ↓reduceDIte]
              have hmem := Fintype.mem_piFinset.mp hg_pi ⟨i.val, mem_erase.mpr ⟨hi, i.property⟩⟩
              have hui : F.Adj u i.val := (hj ▸ hij).symm
              simp only [Wx, hui, ↓reduceIte, mem_filter] at hmem
              rw [Sym2.eq_swap]; exact hmem.2
            · simp only [hi, hj, ↓reduceDIte]
              exact hg_adj ⟨i.val, mem_erase.mpr ⟨hi, i.property⟩⟩ ⟨j.val, mem_erase.mpr ⟨hj,
                  j.property⟩⟩ hij
      · intro p₁ _ p₂ _ hEq
        have h1 : p₁.1 = p₂.1 := by
          have := congrFun hEq ⟨u, huS⟩
          simpa only [↓reduceDIte] using this
        have h2 : p₁.2 = p₂.2 := by
          funext j
          have hjne : j.val ≠ u := (mem_erase.mp j.property).1
          have := congrFun hEq ⟨j.val, mem_of_mem_erase j.property⟩
          simpa only [hjne, ↓reduceDIte] using this
        exact Sigma.ext h1 (heq_of_eq h2)
    have hsum_ge : (#Gu : ℝ) * ((α ^ m / 2) ^ k * (n : ℝ) ^ k) ≤
        (#(copiesOn F S W C) : ℝ) := by
      calc (#Gu : ℝ) * ((α ^ m / 2) ^ k * (n : ℝ) ^ k)
          = ∑ _x ∈ Gu, (α ^ m / 2) ^ k * (n : ℝ) ^ k := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ Gu, (#(copiesOn F S' (Wx x) C) : ℝ) := sum_le_sum hWx_ih
        _ ≤ (#(copiesOn F S W C) : ℝ) := by exact_mod_cast hcard_sigma
    rw [hS, pow_succ', pow_succ']
    calc (α ^ m / 2 * (α ^ m / 2) ^ k) * ((n : ℝ) * (n : ℝ) ^ k)
        = ((α ^ m / 2) * (n : ℝ)) * ((α ^ m / 2) ^ k * (n : ℝ) ^ k) := by ring
      _ ≤ (#Gu : ℝ) * ((α ^ m / 2) ^ k * (n : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_right hGu_ge (by positivity)
      _ ≤ (#(copiesOn F S W C) : ℝ) := hsum_ge

/-- One-sided dense counting contrapositive: if an edge set `C` contains fewer than
`((d / 4) ^ m / 2) ^ m * n ^ #V0` canonical copies of `F[V0]` across `V`, then some `F`-adjacent
pair `(V i, V j)` admits subsets `X ⊆ V i`, `Y ⊆ V j` of size `≥ ((d / 4) ^ m / (2 * m)) * n`
whose `C`-edge density is strictly less than `d / 2`. -/
theorem exists_sparse_pair_of_few_copies {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    (F : SimpleGraph (Fin m)) [DecidableRel F.Adj] {d : ℝ} (hd₀ : 0 < d) (hd₁ : d ≤ 1)
    (V : Fin m → Finset (Fin (m * n))) (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (hcard : ∀ i, #(V i) = n) (C : Finset (Sym2 (Fin (m * n))))
    (V0 : Finset (Fin m))
    (hlow : (#(copiesOn F V0 V C) : ℝ) < ((d / 4) ^ m / 2) ^ m * (n : ℝ) ^ #V0) :
    ∃ i j : Fin m, F.Adj i j ∧ ∃ X ⊆ V i, ∃ Y ⊆ V j,
      (d / 4) ^ m / (2 * (m : ℝ)) * (n : ℝ) ≤ (#X : ℝ) ∧
      (d / 4) ^ m / (2 * (m : ℝ)) * (n : ℝ) ≤ (#Y : ℝ) ∧
      (#(C ∩ pairEdges X Y) : ℝ) < (d / 2) * (#X : ℝ) * (#Y : ℝ) := by
  by_contra hno
  push Not at hno
  have hα_pos : (0 : ℝ) < d / 4 := by positivity
  have hα_le : d / 4 ≤ 1 := by linarith
  have hbase_le : (d / 4) ^ m / 2 ≤ 1 := by
    have : (d / 4) ^ m ≤ 1 := pow_le_one₀ hα_pos.le hα_le
    linarith
  have hV0m : #V0 ≤ m := (card_le_univ V0).trans_eq (Fintype.card_fin m)
  have hge := card_copiesOn_lower hm hn F hd₀ hd₁ V hdisj C hno #V0 V0 rfl V fun i _ ↦ by
    refine ⟨Subset.rfl, ?_⟩
    rw [hcard i]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) (pow_le_one₀ hα_pos.le hα_le)
  have hmono : ((d / 4) ^ m / 2) ^ m * (n : ℝ) ^ #V0 ≤
      ((d / 4) ^ m / 2) ^ #V0 * (n : ℝ) ^ #V0 :=
    mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by positivity) hbase_le hV0m) (by positivity)
  linarith only [hlow, hge, hmono]

end DenseCounting

end SimpleGraph
