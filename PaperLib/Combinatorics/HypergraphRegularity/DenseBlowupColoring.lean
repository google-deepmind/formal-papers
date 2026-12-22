module

public import PaperLib.Combinatorics.EdgeColoring.Vizing
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.HypergraphRegularity.SparseLowerRegularity
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import PaperLib.Probability.Concentration.MultiplicativeChernoff

import PaperLib.Combinatorics.GirthRamseyTheory.BernoulliGraph
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize

/-!
# Colorful Lower-Dense Subpairs in Sparse-Uniform Blow-Ups

This module develops multicolor one-sided lower-dense subpair extraction on bipartite
`(λ, p)`-sparse-uniform pairs following Conlon, Nenadov, and Trujić (*Adv. Comb.* 2022) and
Kohayakawa and Rödl (*Combinatorica* 2003), proves logarithmic expected-degree lower bounds and
matching-base blow-up extraction, establishes multiplicative Chernoff concentration for bipartite
`(λ, p)`-sparse-uniformity in `SimpleGraph.binomialRandom`, and proves `k = 1` density inheritance
and `1 / k` color-density ceiling sharpness witnesses under standard Lean axioms.

## Main declarations

- Single-edge `k`-colored lower-dense extraction (`namespace SimpleGraph`, standard Lean axioms):
  `SimpleGraph.exists_monochromatic_isLowerDensePair_of_bipartiteSparseUniform_le`.
- Blow-up cluster scaling, expected-degree lower bounds, and matching-base blow-up extraction
  (`namespace SimpleGraph`, standard Lean axioms):
  `SimpleGraph.card_eq_inv_mul_of_dvd`,
  `SimpleGraph.IsBipartiteSparseUniform.log_div_sixteen_le_mul`,
  `SimpleGraph.exists_blowup_edgeLabeling_isLowerDensePair_of_degree_le_one`,
  `SimpleGraph.exists_blowup_edgeLabeling_isLowerDensePair_fin_one`.
- Binomial random graph bipartite `(λ, p)`-sparse-uniformity concentration (`namespace SimpleGraph`,
  standard Lean axioms):
  `SimpleGraph.hasLaw_card_interedges_binomialRandom`,
  `SimpleGraph.binomialRandom_not_isBipartiteSparseUniform_le`.
- Base cases and `1 / k` density ceiling sharpness (`namespace SimpleGraph`, standard Lean axioms):
  `SimpleGraph.isLowerDensePair_labelGraph_zero_of_isBipartiteSparseUniform`,
  `SimpleGraph.exists_edgeLabeling_edgeDensity_le_inv`,
  `SimpleGraph.not_forall_exists_labelGraph_isLowerDensePair_gt_inv`.

## References

* Nemanja Draganić, Marc Kaufmann, David Munhá Correia, Kalina Petrova, Raphael Steiner,
  *Size‐Ramsey Numbers of Structurally Sparse Graphs* (`arXiv:2307.12028v1` header:
  *\vspace{-0.85 cm} Size-Ramsey numbers of structurally sparse graphs*)*, arXiv:2307.12028
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace SimpleGraph

/-! ### Section 1: Single-Edge `k`-Colored Bipartite Lower-Dense Extraction -/

section SingleEdge

private def bipRestrict {V : Type*} (H : SimpleGraph V) (X₀ Y₀ : Finset V) : SimpleGraph V where
  Adj u v := H.Adj u v ∧ ((u ∈ X₀ ∧ v ∈ Y₀) ∨ (u ∈ Y₀ ∧ v ∈ X₀))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inr ⟨h1.2, h1.1⟩)
    (fun h2 ↦ Or.inl ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun u h ↦ H.loopless.irrefl u h.1⟩

private instance instDecidableRelBipRestrict {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (X₀ Y₀ : Finset V) : DecidableRel (bipRestrict H X₀ Y₀).Adj :=
  fun _ _ ↦ instDecidableAnd

private lemma bipRestrict_le {V : Type*} (H : SimpleGraph V) (X₀ Y₀ : Finset V) :
    bipRestrict H X₀ Y₀ ≤ H := fun _ _ h ↦ h.1

private lemma sparseDensity_bipRestrict_eq {V : Type*} [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (p : ℝ) {X₀ Y₀ U W : Finset V} (hU : U ⊆ X₀) (hW : W ⊆ Y₀) :
    (bipRestrict H X₀ Y₀).sparseDensity p U W = H.sparseDensity p U W := by
  have hinter : (bipRestrict H X₀ Y₀).interedges U W = H.interedges U W := by
    ext ⟨u, w⟩; simp only [mem_interedges_iff]
    exact ⟨fun ⟨hu, hw, hadj⟩ ↦ ⟨hu, hw, hadj.1⟩,
      fun ⟨hu, hw, hadj⟩ ↦ ⟨hu, hw, hadj, Or.inl ⟨hU hu, hW hw⟩⟩⟩
  rw [sparseDensity_def, sparseDensity_def, edgeDensity_def, edgeDensity_def, hinter]

private lemma sum_card_interedges_labelGraph {V : Type*} {k : ℕ}
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (C : Γ.EdgeLabeling (Fin k)) (X Y : Finset V) :
    ∑ i : Fin k, #((C.labelGraph i).interedges X Y) = #(Γ.interedges X Y) := by
  classical
  have hbi : (univ : Finset (Fin k)).biUnion (fun i ↦ (C.labelGraph i).interedges X Y) =
      Γ.interedges X Y := by
    ext ⟨x, y⟩
    simp only [mem_biUnion, mem_univ, true_and, mem_interedges_iff, EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨_, hx, hy, hadj, _⟩ ↦ ⟨hx, hy, hadj⟩,
      fun ⟨hx, hy, hadj⟩ ↦ ⟨C ⟨s(x, y), hadj⟩, hx, hy, hadj, rfl⟩⟩
  have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin k)) : Set (Fin k))
      (fun i ↦ (C.labelGraph i).interedges X Y) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun ⟨x, y⟩ hi hj ↦ hij ?_
    obtain ⟨_, _, hadji⟩ := ((C.labelGraph i).mk_mem_interedges_iff).mp hi
    obtain ⟨_, _, hadjj⟩ := ((C.labelGraph j).mk_mem_interedges_iff).mp hj
    obtain ⟨_, hc1⟩ := (EdgeLabeling.labelGraph_adj x y).mp hadji
    obtain ⟨_, hc2⟩ := (EdgeLabeling.labelGraph_adj x y).mp hadjj
    exact hc1.symm.trans hc2
  rw [← card_biUnion hdisj, hbi]

private lemma sum_edgeDensity_labelGraph {V : Type*} {k : ℕ}
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (C : Γ.EdgeLabeling (Fin k)) (X Y : Finset V) :
    ∑ i : Fin k, ((C.labelGraph i).edgeDensity X Y : ℝ) = (Γ.edgeDensity X Y : ℝ) := by
  simp_rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
    ← sum_div]
  congr 1
  exact_mod_cast sum_card_interedges_labelGraph Γ C X Y

private lemma card_parts_filter_inter_ge {U : Type*} [Fintype U] [DecidableEq U]
    {P : Finpartition (univ : Finset U)} (hPeq : P.IsEquipartition)
    {m₀ : ℕ} (hcard : Fintype.card U = 2 * m₀) (ht8 : 8 * #P.parts ≤ m₀) (ht1 : 1 ≤ #P.parts)
    {S : Finset U} (hS : #S = m₀) :
    #P.parts ≤ 4 * #(P.parts.filter fun Q ↦ #Q ≤ 4 * #(Q ∩ S)) := by
  let t := #P.parts
  let q := (2 * m₀) / t
  have hq16 : 16 ≤ q := (Nat.le_div_iff_mul_le ht1).mpr (by omega)
  have htq_le : t * q ≤ 2 * m₀ := Nat.mul_div_le (2 * m₀) t
  let good := P.parts.filter fun Q ↦ #Q ≤ 4 * #(Q ∩ S)
  let bad := P.parts.filter fun Q ↦ ¬ (#Q ≤ 4 * #(Q ∩ S))
  have hpart_le : ∀ Q ∈ P.parts, #Q ≤ q + 1 := fun Q hQ ↦ by
    have havg := hPeq.card_parts_eq_average hQ
    rw [card_univ, hcard] at havg
    change #Q = q ∨ #Q = q + 1 at havg
    rcases havg with h1 | h2 <;> omega
  have hsum_S : ∑ Q ∈ P.parts, #(Q ∩ S) = m₀ := by
    have hbi : P.parts.biUnion (fun Q ↦ Q ∩ S) = S := by
      ext x; simp only [mem_biUnion, mem_inter]
      exact ⟨fun ⟨_, _, _, hxS⟩ ↦ hxS, fun hxS ↦
        let ⟨Q, hQ, hxQ⟩ := P.exists_mem (mem_univ x); ⟨Q, hQ, hxQ, hxS⟩⟩
    have hdisj : Set.PairwiseDisjoint (P.parts : Set (Finset U)) (fun Q ↦ Q ∩ S) :=
      fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ (P.disjoint hQ₁ hQ₂ hne).mono inter_subset_left inter_subset_left
    rw [← card_biUnion hdisj, hbi, hS]
  have hpart_split : good ∪ bad = P.parts := by
    ext Q; simp only [good, bad, mem_union, mem_filter]; tauto
  have hpart_disj : Disjoint good bad := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hcard_split : #good + #bad = t := by
    rw [← card_union_of_disjoint hpart_disj, hpart_split]
  have hsum4 : 4 * m₀ ≤ #good * (4 * q + 4) + #bad * q := by
    calc 4 * m₀ = ∑ Q ∈ P.parts, 4 * #(Q ∩ S) := by rw [← mul_sum, hsum_S]
      _ = ∑ Q ∈ good, 4 * #(Q ∩ S) + ∑ Q ∈ bad, 4 * #(Q ∩ S) := by
          rw [← hpart_split, sum_union hpart_disj]
      _ ≤ ∑ _Q ∈ good, (4 * q + 4) + ∑ _Q ∈ bad, q := by
          refine add_le_add (sum_le_sum fun Q hQ ↦ ?_) (sum_le_sum fun Q hQ ↦ ?_)
          · have h1 : #(Q ∩ S) ≤ #Q := card_le_card inter_subset_left
            have h2 := hpart_le Q (mem_filter.mp hQ).1
            omega
          · obtain ⟨hQP, hnot⟩ := mem_filter.mp hQ
            have h2 := hpart_le Q hQP
            omega
      _ = #good * (4 * q + 4) + #bad * q := by simp [sum_const]
  have hmul_split : #good * q + #bad * q = t * q := by rw [← add_mul, hcard_split]
  have hgood_bound : 2 * m₀ ≤ (4 * #good) * q := by nlinarith
  exact le_of_mul_le_mul_right (htq_le.trans hgood_bound) (by omega)

private lemma exists_sparseRegular_crossPair.{u} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    ∃ η_reg : ℝ, 0 < η_reg ∧ ∃ T₁ : ℕ, 12 ≤ T₁ ∧
      ∀ {V : Type u} [DecidableEq V] (Γ H : SimpleGraph V)
        [DecidableRel Γ.Adj] [DecidableRel H.Adj], H ≤ Γ →
        ∀ {A B X₀ Y₀ : Finset V}, Disjoint X₀ Y₀ → X₀ ⊆ A → Y₀ ⊆ B →
        ∀ {m m₀ : ℕ}, #A = m → #B = m → #X₀ = m₀ → #Y₀ = m₀ → 8 * T₁ ≤ m₀ →
        ∀ {η₁ p : ℝ}, η₁ ≤ 1 → 0 < p → p ≤ 1 →
        η₁ * (m : ℝ) ≤ η_reg * (m₀ : ℝ) → Γ.IsBipartiteSparseUniform η₁ p A B →
        ∃ X₁ Y₁ : Finset V, X₁ ⊆ X₀ ∧ Y₁ ⊆ Y₀ ∧ #X₁ = #Y₁ ∧
          m₀ / (2 * T₁) ≤ #X₁ ∧ H.IsSparseRegular δ p X₁ Y₁ := by
  obtain ⟨η_reg, hη_pos, T₁, hT₁, hKR⟩ :=
    kohayakawa_rodl_sparse_regularity.{u} (ε := δ / 32) (b := 4) (t₀ := 12)
      (by positivity) (by norm_num) (by omega)
  refine ⟨η_reg, hη_pos, T₁, hT₁, ?_⟩
  intro V _ Γ H _ _ hHΓ A B X₀ Y₀ hdX hX₀A hY₀B m m₀ hAm hBm hX₀m hY₀m hm₀T η₁ p hη₁ hp0 hp1
    hη_ineq hΓ
  let H₀ := bipRestrict H X₀ Y₀
  have hH₀Γ : H₀ ≤ Γ := (bipRestrict_le H X₀ Y₀).trans hHΓ
  let U₀ := (↑(X₀ ∪ Y₀) : Set V)
  have hcard_U₀ : Fintype.card U₀ = 2 * m₀ :=
    (Fintype.card_coe (X₀ ∪ Y₀)).trans (by rw [card_union_of_disjoint hdX, hX₀m, hY₀m, two_mul])
  have hU_unif : (H₀.induce U₀).IsUpperUniform η_reg 4 p :=
    hΓ.isUpperUniform_induce_of_support hH₀Γ (fun _ _ hadj ↦ hadj.2)
      hdX hX₀A hY₀B hAm hBm hX₀m hY₀m hη₁ hp0.le hη_ineq
  obtain ⟨P, hPeq, ht12, htT₁, hirr⟩ := hKR (H₀.induce U₀) hp0 hp1 (by omega) hU_unif
  let t := #P.parts
  let SX : Finset U₀ := univ.filter fun x ↦ x.val ∈ X₀
  let SY : Finset U₀ := univ.filter fun x ↦ x.val ∈ Y₀
  have hSX_card : #SX = m₀ := by
    rw [← hX₀m]
    exact card_bij (fun x _ ↦ x.val) (fun x hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
        ⟨⟨v, mem_coe.mpr (mem_union_left _ hv)⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  have hSY_card : #SY = m₀ := by
    rw [← hY₀m]
    exact card_bij (fun x _ ↦ x.val) (fun x hx ↦ (mem_filter.mp hx).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) fun v hv ↦
        ⟨⟨v, mem_coe.mpr (mem_union_right _ hv)⟩, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
  have ht8 : 8 * t ≤ m₀ := by change 8 * #P.parts ≤ m₀; omega
  let goodX := P.parts.filter fun Q ↦ #Q ≤ 4 * #(Q ∩ SX)
  let goodY := P.parts.filter fun Q ↦ #Q ≤ 4 * #(Q ∩ SY)
  have hgoodX : t ≤ 4 * #goodX :=
    card_parts_filter_inter_ge hPeq hcard_U₀ ht8 (by omega) hSX_card
  have hgoodY : t ≤ 4 * #goodY :=
    card_parts_filter_inter_ge hPeq hcard_U₀ ht8 (by omega) hSY_card
  let goodOff := (goodX ×ˢ goodY).filter fun pq ↦ pq.1 ≠ pq.2
  have hgoodOff_sub : goodOff ⊆ P.parts.offDiag := fun ⟨Q₁, Q₂⟩ hpq ↦ by
    obtain ⟨hp12, hne⟩ := mem_filter.mp hpq
    obtain ⟨h1, h2⟩ := mem_product.mp hp12
    exact mem_offDiag.mpr ⟨(mem_filter.mp h1).1, (mem_filter.mp h2).1, hne⟩
  have hgoodOff_card : #goodX * (#goodY - 1) ≤ #goodOff := by
    let diag := (goodX ×ˢ goodY).filter fun pq ↦ ¬ (pq.1 ≠ pq.2)
    have hdisj_gd : Disjoint goodOff diag := disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion_gd : goodOff ∪ diag = goodX ×ˢ goodY := by
      ext pq; simp only [goodOff, diag, mem_union, mem_filter]; tauto
    have hsplit : #goodOff + #diag = #goodX * #goodY := by
      rw [← card_union_of_disjoint hdisj_gd, hunion_gd, card_product]
    have hdiag_le : #diag ≤ #goodX := by
      refine (card_le_card (t := goodX.image fun Q ↦ (Q, Q)) fun pq hpq ↦ ?_).trans card_image_le
      rcases pq with ⟨Q₁, Q₂⟩
      obtain ⟨hp12, hnotne⟩ := mem_filter.mp hpq
      dsimp only at hnotne; push Not at hnotne; subst hnotne
      exact mem_image_of_mem _ (mem_product.mp hp12).1
    have hgy1 : 1 ≤ #goodY := by omega
    have hmul : #goodX * (#goodY - 1) + #goodX = #goodX * #goodY := by
      conv_rhs => rw [← Nat.sub_add_cancel hgy1, mul_add, mul_one]
    omega
  have hirr_lt : #((H₀.induce U₀).irregularSparsePairs (δ / 32) p P) < #goodOff := by
    have hoff_eq : #P.parts.offDiag = t * t - t := by rw [offDiag_card]
    have ht12' : 12 ≤ t := ht12
    have h48 : 2 * (t * t - t) ≤ 48 * #goodOff := by
      have h16 : t * (t - 4) ≤ 16 * (#goodX * (#goodY - 1)) := by
        calc t * (t - 4) ≤ (4 * #goodX) * (4 * (#goodY - 1)) :=
              Nat.mul_le_mul hgoodX (by omega)
          _ = 16 * (#goodX * (#goodY - 1)) := by ring
      have h3 : 2 * (t * t - t) ≤ 3 * (t * (t - 4)) := by
        have htt : t ≤ t * t := by nlinarith
        zify [htt, show 4 ≤ t by omega]
        nlinarith
      exact h3.trans ((Nat.mul_le_mul_left 3 h16).trans (by
        have := Nat.mul_le_mul_left 48 hgoodOff_card; omega))
    have hoff_pos : (0 : ℝ) < (#P.parts.offDiag : ℝ) := by
      rw [hoff_eq]
      have h2t : 2 * t ≤ t * t :=
        (show 2 * t ≤ 12 * t by omega).trans (Nat.mul_le_mul_right t ht12')
      exact Nat.cast_pos.mpr (by omega)
    have h48r : (2 : ℝ) * (#P.parts.offDiag : ℝ) ≤ 48 * (#goodOff : ℝ) := by
      rw [hoff_eq]; exact_mod_cast h48
    exact Nat.cast_lt.mp (hirr.trans_lt (by nlinarith))
  obtain ⟨⟨Q₁, Q₂⟩, hmem_good, hnot_irr⟩ := exists_mem_notMem_of_card_lt_card hirr_lt
  have hreg_Q : (H₀.induce U₀).IsSparseRegular (δ / 32) p Q₁ Q₂ := by
    by_contra hnot
    exact hnot_irr (mem_irregularSparsePairs_iff.mpr ⟨hgoodOff_sub hmem_good, hnot⟩)
  obtain ⟨hprod_Q, _⟩ := mem_filter.mp hmem_good
  obtain ⟨hQ₁_good, hQ₂_good⟩ := mem_product.mp hprod_Q
  obtain ⟨hQ₁_mem, hQ₁_inter⟩ := mem_filter.mp hQ₁_good
  obtain ⟨hQ₂_mem, hQ₂_inter⟩ := mem_filter.mp hQ₂_good
  let m₁ : ℕ := m₀ / (2 * t)
  have hm₁_ge : m₀ / (2 * T₁) ≤ m₁ := Nat.div_le_div_left (by omega) (by omega)
  have hQ_bounds : ∀ Q ∈ P.parts, 4 * m₁ ≤ #Q ∧ #Q ≤ 8 * m₁ := fun Q hQ ↦ by
    have havg := hPeq.card_parts_eq_average hQ
    rw [card_univ, hcard_U₀] at havg
    change #Q = (2 * m₀) / t ∨ #Q = (2 * m₀) / t + 1 at havg
    have ht_pos : 0 < t := by omega
    have h2t_pos : 0 < 2 * t := by omega
    have hm₁_pos : 1 ≤ m₁ := (Nat.le_div_iff_mul_le h2t_pos).mpr (by omega)
    have h4m₁ : 4 * m₁ ≤ (2 * m₀) / t :=
      (Nat.le_div_iff_mul_le ht_pos).mpr (by
        have hle : (2 * t) * m₁ ≤ m₀ := Nat.mul_div_le m₀ (2 * t)
        linarith)
    have hdiv_lt : (2 * m₀) / t < 4 * m₁ + 4 :=
      (Nat.div_lt_iff_lt_mul ht_pos).mpr (by
        have h1 : m₀ = (2 * t) * m₁ + m₀ % (2 * t) := (Nat.div_add_mod m₀ (2 * t)).symm
        have h2 : m₀ % (2 * t) < 2 * t := Nat.mod_lt m₀ h2t_pos
        nlinarith only [h1, h2])
    rcases havg with h1 | h2 <;> exact ⟨by omega, by omega⟩
  have hm₁_sub1 : m₁ ≤ #(Q₁ ∩ SX) := by
    have h4 : 4 * m₁ ≤ #Q₁ := (hQ_bounds Q₁ hQ₁_mem).1
    have hQ₁_le : #Q₁ ≤ 4 * #(Q₁ ∩ SX) := hQ₁_inter
    omega
  have hm₁_sub2 : m₁ ≤ #(Q₂ ∩ SY) := by
    have h4 : 4 * m₁ ≤ #Q₂ := (hQ_bounds Q₂ hQ₂_mem).1
    have hQ₂_le : #Q₂ ≤ 4 * #(Q₂ ∩ SY) := hQ₂_inter
    omega
  obtain ⟨U₁, hU₁_sub, hU₁_card⟩ := exists_subset_card_eq hm₁_sub1
  obtain ⟨U₂, hU₂_sub, hU₂_card⟩ := exists_subset_card_eq hm₁_sub2
  let emb : H₀.induce U₀ ↪g H₀ := ⟨Function.Embedding.subtype _, Iff.rfl⟩
  let X₁ : Finset V := U₁.map emb.toEmbedding
  let Y₁ : Finset V := U₂.map emb.toEmbedding
  have hX₁_sub : X₁ ⊆ X₀ := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨x, hx, rfl⟩
    exact (mem_filter.mp (inter_subset_right (hU₁_sub hx))).2
  have hY₁_sub : Y₁ ⊆ Y₀ := fun v hv ↦ by
    rcases mem_map.mp hv with ⟨x, hx, rfl⟩
    exact (mem_filter.mp (inter_subset_right (hU₂_sub hx))).2
  have hX₁_card : #X₁ = m₁ := (card_map _).trans hU₁_card
  have hY₁_card : #Y₁ = m₁ := (card_map _).trans hU₂_card
  refine ⟨X₁, Y₁, hX₁_sub, hY₁_sub, hX₁_card.trans hY₁_card.symm, hX₁_card ▸ hm₁_ge, ?_⟩
  rw [isSparseRegular_iff]
  intro X' hX' Y' hY' hcX' hcY'
  let U₁' : Finset U₀ := U₁.filter fun x ↦ x.val ∈ X'
  let U₂' : Finset U₀ := U₂.filter fun x ↦ x.val ∈ Y'
  have hmap_U₁' : U₁'.map emb.toEmbedding = X' := by
    ext v; simp only [U₁', mem_map, mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hv⟩, rfl⟩; exact hv, fun hv ↦ ?_⟩
    rcases mem_map.mp (hX' hv) with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
  have hmap_U₂' : U₂'.map emb.toEmbedding = Y' := by
    ext v; simp only [U₂', mem_map, mem_filter]
    refine ⟨by rintro ⟨x, ⟨_, hv⟩, rfl⟩; exact hv, fun hv ↦ ?_⟩
    rcases mem_map.mp (hY' hv) with ⟨x, hx, rfl⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
  have hsd_eq : ∀ (A₀ B₀ : Finset U₀),
      A₀.map emb.toEmbedding ⊆ X₀ → B₀.map emb.toEmbedding ⊆ Y₀ →
      (H₀.induce U₀).sparseDensity p A₀ B₀ =
        H.sparseDensity p (A₀.map emb.toEmbedding) (B₀.map emb.toEmbedding) := by
    intro A₀ B₀ hA₀ hB₀
    rw [← sparseDensity_bipRestrict_eq H p hA₀ hB₀, sparseDensity_def, sparseDensity_def]
    congr 1
    exact_mod_cast (edgeDensity_map_embedding emb A₀ B₀).symm
  have hQ₁_le8 : (#Q₁ : ℝ) ≤ 8 * (m₁ : ℝ) := by exact_mod_cast (hQ_bounds Q₁ hQ₁_mem).2
  have hQ₂_le8 : (#Q₂ : ℝ) ≤ 8 * (m₁ : ℝ) := by exact_mod_cast (hQ_bounds Q₂ hQ₂_mem).2
  have hU₁_ge : (δ / 32) * (#Q₁ : ℝ) ≤ (#U₁ : ℝ) := by
    rw [hU₁_card]
    calc (δ / 32) * (#Q₁ : ℝ) ≤ (δ / 32) * (8 * (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₁_le8 (by positivity)
      _ = (δ / 4) * (m₁ : ℝ) := by ring
      _ ≤ 1 * (m₁ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (m₁ : ℝ) := one_mul _
  have hU₂_ge : (δ / 32) * (#Q₂ : ℝ) ≤ (#U₂ : ℝ) := by
    rw [hU₂_card]
    calc (δ / 32) * (#Q₂ : ℝ) ≤ (δ / 32) * (8 * (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₂_le8 (by positivity)
      _ = (δ / 4) * (m₁ : ℝ) := by ring
      _ ≤ 1 * (m₁ : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = (m₁ : ℝ) := one_mul _
  have hU₁'_ge : (δ / 32) * (#Q₁ : ℝ) ≤ (#U₁' : ℝ) := by
    have hc : (#U₁' : ℝ) = (#X' : ℝ) := by rw [← hmap_U₁', card_map]
    rw [hX₁_card] at hcX'
    calc (δ / 32) * (#Q₁ : ℝ) ≤ (δ / 32) * (8 * (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₁_le8 (by positivity)
      _ ≤ δ * (m₁ : ℝ) := by nlinarith only [hδ0]
      _ ≤ (#X' : ℝ) := hcX'
      _ = (#U₁' : ℝ) := hc.symm
  have hU₂'_ge : (δ / 32) * (#Q₂ : ℝ) ≤ (#U₂' : ℝ) := by
    have hc : (#U₂' : ℝ) = (#Y' : ℝ) := by rw [← hmap_U₂', card_map]
    rw [hY₁_card] at hcY'
    calc (δ / 32) * (#Q₂ : ℝ) ≤ (δ / 32) * (8 * (m₁ : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₂_le8 (by positivity)
      _ ≤ δ * (m₁ : ℝ) := by nlinarith only [hδ0]
      _ ≤ (#Y' : ℝ) := hcY'
      _ = (#U₂' : ℝ) := hc.symm
  have hb1 := isSparseRegular_iff.mp hreg_Q U₁ (hU₁_sub.trans inter_subset_left)
    U₂ (hU₂_sub.trans inter_subset_left) hU₁_ge hU₂_ge
  have hb2 := isSparseRegular_iff.mp hreg_Q U₁'
    ((filter_subset _ U₁).trans (hU₁_sub.trans inter_subset_left))
    U₂' ((filter_subset _ U₂).trans (hU₂_sub.trans inter_subset_left)) hU₁'_ge hU₂'_ge
  rw [hsd_eq U₁ U₂ hX₁_sub hY₁_sub] at hb1
  rw [hsd_eq U₁' U₂' (hmap_U₁'.symm ▸ hX'.trans hX₁_sub)
    (hmap_U₂'.symm ▸ hY'.trans hY₁_sub), hmap_U₁', hmap_U₂'] at hb2
  have habs_tri := abs_sub_le (H.sparseDensity p X' Y')
    ((H₀.induce U₀).sparseDensity p Q₁ Q₂) (H.sparseDensity p X₁ Y₁)
  rw [abs_sub_comm ((H₀.induce U₀).sparseDensity p Q₁ Q₂) (H.sparseDensity p X₁ Y₁)] at habs_tri
  exact habs_tri.trans (by linarith only [hb1, hb2, hδ0])

private structure ColorTower.{u} (r : ℕ) (k : ℕ) (ε : ℝ) : Type (u + 1) where
  M : ℕ
  hM : 1 ≤ M
  η : ℝ
  hη0 : 0 < η
  hη1 : η ≤ 1
  step : ∀ {V : Type u} [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
    (H : Fin r → SimpleGraph V) [∀ j, DecidableRel (H j).Adj],
    (∀ j, H j ≤ Γ) →
    ∀ {A B X₀ Y₀ : Finset V}, Disjoint X₀ Y₀ → X₀ ⊆ A → Y₀ ⊆ B →
    ∀ {m m₀ : ℕ}, #A = m → #B = m → #X₀ = m₀ → #Y₀ = m₀ → 8 * M ≤ m₀ →
    ∀ {η₁ p : ℝ}, η₁ ≤ 1 → 0 < p → p ≤ 1 →
    η₁ * (m : ℝ) ≤ η * (m₀ : ℝ) → Γ.IsBipartiteSparseUniform η₁ p A B →
    (∃ (j : Fin r) (A' B' : Finset V),
      A' ⊆ X₀ ∧ B' ⊆ Y₀ ∧ #A' = #B' ∧ m₀ / M ≤ #A' ∧
      (H j).IsLowerDensePair ε (1 / (2 * (k : ℝ))) p A' B') ∨
    (∃ X_end Y_end : Finset V,
      X_end ⊆ X₀ ∧ Y_end ⊆ Y₀ ∧ #X_end = #Y_end ∧ m₀ / M ≤ #X_end ∧
      ∀ j : Fin r, ((H j).edgeDensity X_end Y_end : ℝ) ≤ (3 / (4 * (k : ℝ))) * p)

private noncomputable def buildColorTowerStep.{u} (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε)
    {r : ℕ} (tail : ColorTower.{u} r k ε) : ColorTower.{u} (r + 1) k ε :=
  let δ₀ : ℝ := min (1 / 100) (min ε (1 / (4 * (k : ℝ))) / (2 * (tail.M : ℝ)))
  have hδ₀_pos : 0 < δ₀ := by have : 0 < tail.M := tail.hM; positivity
  have hδ₀_le : δ₀ ≤ 1 / 100 := min_le_left _ _
  let cross := exists_sparseRegular_crossPair.{u} hδ₀_pos hδ₀_le
  let η_reg := cross.choose
  let hη_reg := cross.choose_spec.1
  let T₁ := cross.choose_spec.2.choose
  let hT₁ := cross.choose_spec.2.choose_spec.1
  let M_new : ℕ := (2 * T₁) * tail.M
  let η_new : ℝ := min 1 (min η_reg (tail.η / (4 * (T₁ : ℝ))))
  { M := M_new
    hM := Nat.mul_pos (by omega) tail.hM
    η := η_new
    hη0 := by
      have h1 : 0 < T₁ := by omega
      have h2 := tail.hη0
      positivity
    hη1 := min_le_left 1 _
    step := by
      intro V _ Γ _ H _ hHΓ A B X₀ Y₀ hdX hX₀A hY₀B m m₀ hAm hBm hX₀m hY₀m hm₀M η₁ p
        hη₁ hp0 hp1 hη_in hΓ
      have hm₀_8T : 8 * T₁ ≤ m₀ := by
        have h1 : 8 * T₁ ≤ 8 * ((2 * T₁) * tail.M) := by have := tail.hM; nlinarith
        exact h1.trans hm₀M
      have hη_reg_in : η₁ * (m : ℝ) ≤ η_reg * (m₀ : ℝ) :=
        hη_in.trans (mul_le_mul_of_nonneg_right
          ((min_le_right 1 _).trans (min_le_left _ _)) (Nat.cast_nonneg _))
      obtain ⟨X₁, Y₁, hX₁X₀, hY₁Y₀, hXY₁_eq, hm₁_ge, hreg₀⟩ :=
        cross.choose_spec.2.choose_spec.2 Γ (H 0) (hHΓ 0) hdX hX₀A hY₀B hAm hBm hX₀m hY₀m
          hm₀_8T hη₁ hp0 hp1 hη_reg_in hΓ
      let m₁ := #X₁
      have hm₀_mul : 8 * tail.M * (2 * T₁) ≤ m₀ := by
        change 8 * ((2 * T₁) * tail.M) ≤ m₀ at hm₀M; linarith
      have hm₁_8tail : 8 * tail.M ≤ m₁ :=
        ((Nat.le_div_iff_mul_le (by omega)).mpr hm₀_mul).trans hm₁_ge
      have h2M : (1 : ℝ) ≤ 2 * (tail.M : ℝ) := by
        have : (1 : ℝ) ≤ (tail.M : ℝ) := by exact_mod_cast tail.hM
        linarith
      have hδ₀_le_ε : δ₀ ≤ ε :=
        (min_le_right _ _).trans ((div_le_self (by positivity) h2M).trans (min_le_left _ _))
      have hdiv_le : m₀ / M_new ≤ m₁ / tail.M := by
        rw [show M_new = (2 * T₁) * tail.M from rfl, ← Nat.div_div_eq_div_mul]
        exact Nat.div_le_div_right hm₁_ge
      by_cases hd_hi : (1 / (2 * (k : ℝ))) * p ≤ ((H 0).edgeDensity X₁ Y₁ : ℝ)
      · exact Or.inl ⟨0, X₁, Y₁, hX₁X₀, hY₁Y₀, hXY₁_eq,
          hdiv_le.trans (Nat.div_le_self m₁ tail.M), hreg₀.isLowerDensePair hp0 hd_hi hδ₀_le_ε⟩
      · push Not at hd_hi
        have hη_tail_in : η₁ * (m : ℝ) ≤ tail.η * (m₁ : ℝ) := by
          have hT0 : 0 < T₁ := by omega
          have hT_ne : (T₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT0.ne'
          have h2m₁ : (m₀ : ℝ) ≤ 4 * (T₁ : ℝ) * (m₁ : ℝ) := by
            have hmod := (Nat.div_add_mod m₀ (2 * T₁)).symm
            have hlt := Nat.mod_lt m₀ (by omega : 0 < 2 * T₁)
            have hm₁_pos : 1 ≤ m₀ / (2 * T₁) :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by have := tail.hM; linarith)
            have hnat : m₀ ≤ 4 * T₁ * m₁ := by change m₀ / (2 * T₁) ≤ m₁ at hm₁_ge; nlinarith
            exact_mod_cast hnat
          have h1 : η_new * (m₀ : ℝ) ≤ (tail.η / (4 * (T₁ : ℝ))) * (m₀ : ℝ) :=
            mul_le_mul_of_nonneg_right ((min_le_right 1 _).trans (min_le_right _ _))
              (Nat.cast_nonneg _)
          calc η₁ * (m : ℝ) ≤ (tail.η / (4 * (T₁ : ℝ))) * (m₀ : ℝ) := hη_in.trans h1
            _ ≤ (tail.η / (4 * (T₁ : ℝ))) * (4 * (T₁ : ℝ) * (m₁ : ℝ)) :=
                mul_le_mul_of_nonneg_left h2m₁ (by have := tail.hη0; positivity)
            _ = tail.η * (m₁ : ℝ) := by field_simp
        have hrec := tail.step Γ (fun j ↦ H j.succ) (fun j ↦ hHΓ j.succ)
          (Disjoint.mono hX₁X₀ hY₁Y₀ hdX) (hX₁X₀.trans hX₀A) (hY₁Y₀.trans hY₀B)
          hAm hBm rfl hXY₁_eq.symm hm₁_8tail hη₁ hp0 hp1 hη_tail_in hΓ
        rcases hrec with ⟨j, A', B', hA'X₁, hB'Y₁, hAB'_eq, hA'_ge, hld⟩ |
          ⟨Xe, Ye, hXeX₁, hYeY₁, hXYe_eq, hXe_ge, hall_le⟩
        · exact Or.inl ⟨j.succ, A', B', hA'X₁.trans hX₁X₀, hB'Y₁.trans hY₁Y₀,
            hAB'_eq, hdiv_le.trans hA'_ge, hld⟩
        · right
          refine ⟨Xe, Ye, hXeX₁.trans hX₁X₀, hYeY₁.trans hY₁Y₀, hXYe_eq,
            hdiv_le.trans hXe_ge, fun j ↦ ?_⟩
          refine Fin.cases ?_ (fun j' ↦ hall_le j') j
          have hXe_frac : δ₀ * (m₁ : ℝ) ≤ (#Xe : ℝ) := by
            have hq_pos : 1 ≤ m₁ / tail.M := (Nat.le_div_iff_mul_le tail.hM).mpr (by omega)
            have hmod := (Nat.div_add_mod m₁ tail.M).symm
            have hlt := Nat.mod_lt m₁ tail.hM
            have hnat : m₁ ≤ #Xe * (2 * tail.M) := by nlinarith
            have h2 : (m₁ : ℝ) / (2 * (tail.M : ℝ)) ≤ (#Xe : ℝ) := by
              rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
            have hmin_le : min ε (1 / (4 * (k : ℝ))) ≤ 1 :=
              (min_le_right _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
            have hδ_le_inv : δ₀ ≤ 1 / (2 * (tail.M : ℝ)) :=
              (min_le_right _ _).trans ((div_le_div_iff_of_pos_right (by positivity)).mpr
                hmin_le)
            calc δ₀ * (m₁ : ℝ) ≤ (1 / (2 * (tail.M : ℝ))) * (m₁ : ℝ) :=
                  mul_le_mul_of_nonneg_right hδ_le_inv (Nat.cast_nonneg _)
              _ = (m₁ : ℝ) / (2 * (tail.M : ℝ)) := by ring
              _ ≤ (#Xe : ℝ) := h2
          have hYe_frac : δ₀ * (#Y₁ : ℝ) ≤ (#Ye : ℝ) := by
            rw [← hXY₁_eq, ← hXYe_eq]; exact hXe_frac
          have habs := isSparseRegular_iff.mp hreg₀ Xe hXeX₁ Ye hYeY₁ hXe_frac hYe_frac
          rw [(H 0).sparseDensity_def, (H 0).sparseDensity_def, ← sub_div, abs_le] at habs
          have hup := (div_le_iff₀ hp0).mp habs.2
          have hδ₀_4k : δ₀ ≤ 1 / (4 * (k : ℝ)) :=
            (min_le_right _ _).trans ((div_le_self (by positivity) h2M).trans (min_le_right _ _))
          have hsum_k : (1 / (2 * (k : ℝ))) * p + (1 / (4 * (k : ℝ))) * p =
              (3 / (4 * (k : ℝ))) * p := by ring
          linarith only [hup, mul_le_mul_of_nonneg_right hδ₀_4k hp0.le, hd_hi, hsum_k] }

private noncomputable def buildColorTower.{u} (k : ℕ) (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ r : ℕ, ColorTower.{u} r k ε
  | 0 =>
    { M := 1
      hM := le_rfl
      η := 1
      hη0 := zero_lt_one
      hη1 := le_rfl
      step := by
        intro V _ Γ _ H _ _ A B X₀ Y₀ _ _ _ m m₀ _ _ hX₀ hY₀ _ η₁ p _ _ _ _ _
        exact Or.inr ⟨X₀, Y₀, Subset.rfl, Subset.rfl, hX₀.trans hY₀.symm, by simp [hX₀],
          fun j ↦ Fin.elim0 j⟩ }
  | r + 1 => buildColorTowerStep k hk hε (buildColorTower k hk hε r)

/-- Single-edge `k`-colored lower-dense subpair extraction (under standard Lean axioms): for every
`1 ≤ k` and `0 < ε`, there exist `M₁ ≥ 1`, `N₁ ≥ 1`, and `0 < η₁ ≤ 1` such that every `k`-edge
coloring `C` of a bipartite `(η₁, p)`-sparse-uniform pair `(A, B)` of equal size `m ≥ N₁`
(`0 < p ≤ 1`) admits a color `i : Fin k` and equal-sized subsets `A' ⊆ A`, `B' ⊆ B` of cardinality
at least `m / M₁ ≥ 1` on which `C.labelGraph i` is `(ε, 1 / (2 * k), p)`-lower-dense. -/
theorem exists_monochromatic_isLowerDensePair_of_bipartiteSparseUniform_le.{u}
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₁ : ℕ, 1 ≤ M₁ ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∃ η₁ : ℝ, 0 < η₁ ∧ η₁ ≤ 1 ∧
      ∀ {V : Type u} [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj]
        {A B : Finset V}, Disjoint A B →
        ∀ {m : ℕ}, N₁ ≤ m → #A = m → #B = m →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 → Γ.IsBipartiteSparseUniform η₁ p A B →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (i : Fin k) (A' B' : Finset V),
          A' ⊆ A ∧ B' ⊆ B ∧ #A' = #B' ∧ m / M₁ ≤ #A' ∧ 1 ≤ m / M₁ ∧
          (C.labelGraph i).IsLowerDensePair ε (1 / (2 * (k : ℝ))) p A' B' := by
  let tow := buildColorTower.{u} k hk hε k
  let M₁ := tow.M
  let N₁ := 8 * M₁
  let η₁ := min (1 / 8) (min tow.η (1 / (2 * (M₁ : ℝ))))
  have hM₁ : 1 ≤ M₁ := tow.hM
  have hN₁ : 1 ≤ N₁ := by omega
  have hη₁0 : 0 < η₁ := by have := tow.hη0; positivity
  have hη₁1 : η₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨M₁, hM₁, N₁, hN₁, η₁, hη₁0, hη₁1, ?_⟩
  intro V _ Γ _ A B hd m hm hAm hBm p hp0 hp1 hΓ C
  have hm_div_pos : 1 ≤ m / M₁ := (Nat.le_div_iff_mul_le hM₁).mpr (by omega)
  have hη_tow : η₁ ≤ tow.η := (min_le_right _ _).trans (min_le_left _ _)
  have hres := tow.step Γ (fun j ↦ C.labelGraph j) (fun _ ↦ EdgeLabeling.labelGraph_le C)
    hd Subset.rfl Subset.rfl hAm hBm hAm hBm hm hη₁1 hp0 hp1
    (mul_le_mul_of_nonneg_right hη_tow (Nat.cast_nonneg _)) hΓ
  rcases hres with ⟨i, A', B', hA'A, hB'B, hAB'_eq, hA'_ge, hld⟩ |
    ⟨Xe, Ye, hXeA, hYeB, hXYe_eq, hXe_ge, hall_le⟩
  · exact ⟨i, A', B', hA'A, hB'B, hAB'_eq, hA'_ge, hm_div_pos, hld⟩
  · exfalso
    have hsum_le : (Γ.edgeDensity Xe Ye : ℝ) ≤ (3 / 4 : ℝ) * p := by
      rw [← sum_edgeDensity_labelGraph Γ C Xe Ye]
      calc ∑ j : Fin k, ((C.labelGraph j).edgeDensity Xe Ye : ℝ)
          ≤ ∑ _j : Fin k, (3 / (4 * (k : ℝ))) * p := sum_le_sum fun j _ ↦ hall_le j
        _ = (k : ℝ) * ((3 / (4 * (k : ℝ))) * p) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (3 / 4 : ℝ) * p := by
            have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
    have hXe_frac : η₁ * (m : ℝ) ≤ (#Xe : ℝ) := by
      have hmod := (Nat.div_add_mod m M₁).symm
      have hlt := Nat.mod_lt m hM₁
      have hnat : m ≤ #Xe * (2 * M₁) := by nlinarith
      have hreal : (m : ℝ) / (2 * (M₁ : ℝ)) ≤ (#Xe : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; exact_mod_cast hnat
      have hη_inv : η₁ ≤ 1 / (2 * (M₁ : ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
      calc η₁ * (m : ℝ) ≤ (1 / (2 * (M₁ : ℝ))) * (m : ℝ) :=
            mul_le_mul_of_nonneg_right hη_inv (Nat.cast_nonneg _)
        _ = (m : ℝ) / (2 * (M₁ : ℝ)) := by ring
        _ ≤ (#Xe : ℝ) := hreal
    have hlow := (isBipartiteSparseUniform_iff.mp hΓ Xe hXeA Ye hYeB
      (by rwa [hAm]) (by rw [hBm, ← hXYe_eq]; exact hXe_frac)).1
    have hη_eighth : η₁ ≤ 1 / 8 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right (show (7 / 8 : ℝ) ≤ 1 - η₁ by linarith) hp0.le]

end SingleEdge

/-! ### Section 2: Blow-Up Scaling, Logarithmic Degree Bounds, and Matching / `k = 1` Blow-Ups -/

section BlowupUtilities

/-- Real cardinality identity `#U = M⁻¹ * n` whenever `#U = n / M`, `1 ≤ M`, and `M ∣ n`
(for example when `n = M * m`). -/
lemma card_eq_inv_mul_of_dvd {V : Type*} {U : Finset V} {n M : ℕ}
    (hM : 1 ≤ M) (hU : #U = n / M) (hdvd : M ∣ n) :
    (#U : ℝ) = (M : ℝ)⁻¹ * (n : ℝ) := by
  rcases hdvd with ⟨m, rfl⟩
  rw [hU, Nat.mul_div_cancel_left m (by omega), Nat.cast_mul, inv_mul_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (by omega)

private lemma pow_sub_two_mul_mul_choose_le :
    ∀ k {n D : ℕ}, 2 * k ≤ n → 2 * D ≤ n →
      (n - 2 * D) ^ k * n.choose k ≤ n ^ k * (n - D).choose k
  | 0, _, _, _, _ => by simp
  | k + 1, n, D, hk, hD => by
    have hstep := pow_sub_two_mul_mul_choose_le k (n := n) (D := D) (by omega) hD
    have h1 : (n - 2 * D) * (n - k) ≤ n * (n - D - k) := by
      rw [Nat.sub_sub]
      zify [hD, show k ≤ n by omega, show D + k ≤ n by omega]
      nlinarith
    have hchoose1 : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) :=
      Nat.choose_succ_right_eq n k
    have hchoose2 : (n - D).choose (k + 1) * (k + 1) = (n - D).choose k * (n - D - k) :=
      Nat.choose_succ_right_eq (n - D) k
    refine le_of_mul_le_mul_right ?_ (Nat.succ_pos k)
    calc (n - 2 * D) ^ (k + 1) * n.choose (k + 1) * (k + 1)
        = (n - 2 * D) ^ k * (n.choose (k + 1) * (k + 1)) * (n - 2 * D) := by ring
      _ = ((n - 2 * D) ^ k * n.choose k) * ((n - 2 * D) * (n - k)) := by rw [hchoose1]; ring
      _ ≤ (n ^ k * (n - D).choose k) * (n * (n - D - k)) := Nat.mul_le_mul hstep h1
      _ = n ^ (k + 1) * ((n - D).choose (k + 1) * (k + 1)) := by rw [hchoose2]; ring
      _ = n ^ (k + 1) * (n - D).choose (k + 1) * (k + 1) := by ring

/-- Logarithmic expected-degree lower bound forced by bipartite `(λ, p)`-sparse-uniformity: if
`(A, B)` of equal size `n` is bipartite `(λ, p)`-sparse-uniform with `0 < λ ≤ 1 / 4`, `0 < p ≤ 1`,
and `16 / λ ^ 2 ≤ n`, then `Real.log (1 / (2 * λ)) / 16 ≤ p * (λ * n)`. In particular, when
`λ = M⁻¹`, choosing `M` large forces `p * (n / M)` above any prescribed constant `C₀`. -/
theorem IsBipartiteSparseUniform.log_div_sixteen_le_mul {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam p : ℝ} {A B : Finset V} {n : ℕ}
    (hG : G.IsBipartiteSparseUniform lam p A B) (hA : #A = n) (hB : #B = n)
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1 / 4) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hn : 16 / lam ^ 2 ≤ (n : ℝ)) :
    Real.log (1 / (2 * lam)) / 16 ≤ p * (lam * (n : ℝ)) := by
  classical
  have h16_lam : 16 / lam ≤ lam * (n : ℝ) := by
    have hmul := (div_le_iff₀ (sq_pos_of_pos hlam0)).mp hn
    rw [div_le_iff₀ hlam0]; nlinarith
  have h64 : 64 ≤ lam * (n : ℝ) := by
    have : 64 ≤ 16 / lam := (le_div_iff₀ hlam0).mpr (by linarith)
    linarith
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_pos : 0 < n := Nat.cast_pos.mp hn_pos_real
  by_cases hp_big : 1 / 8 ≤ p
  · have hlog_le : Real.log (1 / (2 * lam)) ≤ 1 / (2 * lam) := by
      have hexp := Real.add_one_le_exp (Real.log (1 / (2 * lam)))
      rw [Real.exp_log (by positivity)] at hexp; linarith
    have hp_rhs : 2 / lam ≤ p * (lam * (n : ℝ)) := by
      calc 2 / lam = (1 / 8) * (16 / lam) := by ring
        _ ≤ p * (lam * (n : ℝ)) := mul_le_mul hp_big h16_lam (by positivity) hp0.le
    have hdiv16 : (1 / (2 * lam)) / 16 ≤ 2 / lam := by
      rw [div_div, div_le_div_iff₀ (by positivity) hlam0]; linarith
    exact ((div_le_div_iff_of_pos_right (by norm_num)).mpr hlog_le).trans (hdiv16.trans hp_rhs)
  · push Not at hp_big
    let k : ℕ := ⌈lam * (n : ℝ)⌉₊
    have hk_ge : lam * (n : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_lt : (k : ℝ) < lam * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hk_le2 : (k : ℝ) ≤ 2 * (lam * (n : ℝ)) := by linarith
    have h2k_n : 2 * k ≤ n := Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith)
    let D : ℕ := ⌊2 * p * (n : ℝ)⌋₊
    have hD_le_real : (D : ℝ) ≤ 2 * p * (n : ℝ) := Nat.floor_le (by positivity)
    have h2D_n : 2 * D ≤ n := Nat.cast_le (α := ℝ).mp (by push_cast; nlinarith)
    let degA : V → ℕ := fun b ↦ #{a ∈ A | G.Adj a b}
    let B_hi : Finset V := {b ∈ B | 2 * p * (n : ℝ) < (degA b : ℝ)}
    let B_lo : Finset V := {b ∈ B | degA b ≤ D}
    have hpartB : B_hi ∪ B_lo = B := by
      ext b; simp only [B_hi, B_lo, mem_union, mem_filter]
      refine ⟨fun h ↦ h.elim And.left And.left, fun hb ↦ ?_⟩
      by_cases hgt : 2 * p * (n : ℝ) < (degA b : ℝ)
      · exact Or.inl ⟨hb, hgt⟩
      · push Not at hgt
        exact Or.inr ⟨hb, Nat.le_floor hgt⟩
    have hdisjB : Disjoint B_hi B_lo := disjoint_filter.mpr fun b _ h1 h2 ↦
      not_le_of_gt h1 ((Nat.cast_le.mpr h2).trans hD_le_real)
    have hB_hi_lt : #B_hi < k := by
      by_contra hge; push Not at hge
      obtain ⟨W, hW_sub, hW_card⟩ := exists_subset_card_eq hge
      have hup := (isBipartiteSparseUniform_iff.mp hG.symm W
        (hW_sub.trans (filter_subset _ B)) A Subset.rfl
        (by rw [hB, hW_card]; exact hk_ge) (by rw [hA]; nlinarith)).2
      have hW_pos : (0 : ℝ) < (#W : ℝ) := by rw [hW_card]; linarith
      have hsum_gt : ∑ _b ∈ W, (2 * p * (n : ℝ)) < ((#(G.interedges W A) : ℕ) : ℝ) := by
        rw [G.interedges_def, card_filter, sum_product]
        simp_rw [← card_filter]
        rw [Nat.cast_sum]
        refine sum_lt_sum_of_nonempty (card_pos.mp (Nat.cast_pos.mp hW_pos)) fun b hb ↦ ?_
        have hmem := (mem_filter.mp (hW_sub hb)).2
        have hsym : #{a ∈ A | G.Adj b a} = degA b :=
          congrArg card (filter_congr fun a _ ↦ G.adj_comm b a)
        rwa [hsym]
      rw [sum_const, nsmul_eq_mul] at hsum_gt
      rw [edgeDensity_def, hA, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, div_le_iff₀ (mul_pos hW_pos hn_pos_real)] at hup
      nlinarith [mul_pos hp0 (mul_pos hW_pos hn_pos_real)]
    have hB_lo_half : (n : ℝ) / 2 ≤ (#B_lo : ℝ) := by
      have hsum : #B_hi + #B_lo = n := by rw [← card_union_of_disjoint hdisjB, hpartB, hB]
      have : n ≤ 2 * #B_lo := by omega
      have hr : (n : ℝ) ≤ 2 * (#B_lo : ℝ) := by exact_mod_cast this
      linarith
    let nonNbr : V → Finset V := fun b ↦ {a ∈ A | ¬ G.Adj a b}
    have hlow_sum : #B_lo * (n - D).choose k ≤
        ∑ b ∈ B_lo, #(A.powersetCard k |>.filter fun U ↦ U ⊆ nonNbr b) := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_le_sum fun b hb ↦ ?_
      have hdeg_le : degA b ≤ D := (mem_filter.mp hb).2
      have hcard_non : n - D ≤ #(nonNbr b) := by
        have hadd := card_filter_add_card_filter_not (s := A) (p := fun a ↦ G.Adj a b)
        rw [hA] at hadd; dsimp [degA, nonNbr] at hdeg_le ⊢; omega
      have heq_ps : (A.powersetCard k).filter (fun U ↦ U ⊆ nonNbr b) =
          (nonNbr b).powersetCard k := by
        ext U; simp only [mem_filter, mem_powersetCard]
        exact ⟨fun ⟨⟨_, hUk⟩, hsub⟩ ↦ ⟨hsub, hUk⟩,
          fun ⟨hsub, hUk⟩ ↦ ⟨⟨hsub.trans (filter_subset _ A), hUk⟩, hsub⟩⟩
      rw [heq_ps, card_powersetCard]
      exact Nat.choose_le_choose k hcard_non
    have hswap_sum : (∑ b ∈ B_lo, #(A.powersetCard k |>.filter fun U ↦ U ⊆ nonNbr b)) =
        ∑ U ∈ A.powersetCard k, #(B_lo.filter fun b ↦ U ⊆ nonNbr b) := by
      simp_rw [card_filter]; exact sum_comm
    have hup_each : ∀ U ∈ A.powersetCard k,
        (#(B_lo.filter fun b ↦ U ⊆ nonNbr b) : ℝ) ≤ lam * (n : ℝ) := fun U hU ↦ by
      by_contra hgt; push Not at hgt
      obtain ⟨hUA, hUk⟩ := mem_powersetCard.mp hU
      let W_U := B_lo.filter fun b ↦ U ⊆ nonNbr b
      have hemp : G.interedges U W_U = ∅ :=
        eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hab ↦ by
          obtain ⟨ha, hbW, hadj⟩ := (G.mk_mem_interedges_iff).mp hab
          exact (mem_filter.mp ((mem_filter.mp hbW).2 ha)).2 hadj
      have hlow := (isBipartiteSparseUniform_iff.mp hG U hUA W_U
        ((filter_subset _ B_lo).trans (filter_subset _ B))
        (by rw [hA, hUk]; exact hk_ge) (by rw [hB]; exact hgt.le)).1
      rw [edgeDensity_def, hemp, card_empty, Nat.cast_zero, zero_div, Rat.cast_zero] at hlow
      nlinarith
    have hineq_choose : ((n - D).choose k : ℝ) ≤ 2 * lam * (n.choose k : ℝ) := by
      have h1 : (#B_lo : ℝ) * ((n - D).choose k : ℝ) ≤
          ∑ U ∈ A.powersetCard k, (#(B_lo.filter fun b ↦ U ⊆ nonNbr b) : ℝ) := by
        rw [← Nat.cast_sum, ← hswap_sum]; exact_mod_cast hlow_sum
      have h2 : (∑ U ∈ A.powersetCard k, (#(B_lo.filter fun b ↦ U ⊆ nonNbr b) : ℝ)) ≤
          (n.choose k : ℝ) * (lam * (n : ℝ)) := by
        refine (sum_le_sum hup_each).trans ?_
        rw [sum_const, card_powersetCard, hA, nsmul_eq_mul]
      have h3 : ((n : ℝ) / 2) * ((n - D).choose k : ℝ) ≤ (#B_lo : ℝ) * ((n - D).choose k : ℝ) :=
        mul_le_mul_of_nonneg_right hB_lo_half (Nat.cast_nonneg _)
      have h4 : ((n : ℝ) / 2) * ((n - D).choose k : ℝ) ≤ (n.choose k : ℝ) * (lam * (n : ℝ)) :=
        h3.trans (h1.trans h2)
      exact le_of_mul_le_mul_left (by nlinarith : (n : ℝ) * ((n - D).choose k : ℝ) ≤
        (n : ℝ) * (2 * lam * (n.choose k : ℝ))) hn_pos_real
    have hpow_nat : ((n - 2 * D : ℕ) : ℝ) ^ k * (n.choose k : ℝ) ≤
        (n : ℝ) ^ k * ((n - D).choose k : ℝ) := by
      exact_mod_cast pow_sub_two_mul_mul_choose_le k h2k_n h2D_n
    have hchoose_pos : (0 : ℝ) < (n.choose k : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hratio : ((n - 2 * D : ℕ) : ℝ) ^ k ≤ 2 * lam * (n : ℝ) ^ k := by
      have hmul := mul_le_mul_of_nonneg_left hineq_choose (pow_nonneg hn_pos_real.le k)
      have hcomb : ((n - 2 * D : ℕ) : ℝ) ^ k * (n.choose k : ℝ) ≤
          (2 * lam * (n : ℝ) ^ k) * (n.choose k : ℝ) :=
        hpow_nat.trans (by linarith)
      exact le_of_mul_le_mul_right hcomb hchoose_pos
    have hsub_ge : (1 - 4 * p) * (n : ℝ) ≤ ((n - 2 * D : ℕ) : ℝ) := by
      rw [Nat.cast_sub h2D_n, Nat.cast_mul, Nat.cast_ofNat]; nlinarith
    have hexp_base : Real.exp (-8 * p) ≤ 1 - 4 * p := by
      rw [show -8 * p = -(8 * p) by ring, Real.exp_neg,
        inv_le_iff_one_le_mul₀' (Real.exp_pos _)]
      nlinarith [Real.add_one_le_exp (8 * p)]
    have hexp_k : Real.exp (-8 * p * (k : ℝ)) ≤ 2 * lam := by
      have hbase_n : (Real.exp (-8 * p) * (n : ℝ)) ^ k ≤ ((n - 2 * D : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_right hexp_base hn_pos_real.le).trans hsub_ge) k
      rw [mul_pow, ← Real.exp_natCast_mul] at hbase_n
      have hmul_k : (k : ℕ) * (-8 * p) = -8 * p * (k : ℝ) := by ring
      rw [hmul_k] at hbase_n
      exact le_of_mul_le_mul_right (hbase_n.trans hratio) (pow_pos hn_pos_real k)
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_k
    rw [Real.log_exp] at hlog
    have hlog_inv : Real.log (1 / (2 * lam)) = -Real.log (2 * lam) := by
      rw [one_div, Real.log_inv]
    have h8pk : Real.log (1 / (2 * lam)) ≤ 8 * p * (k : ℝ) := by linarith
    have h16 : 8 * p * (k : ℝ) ≤ 16 * (p * (lam * (n : ℝ))) := by nlinarith
    linarith

/-- Unconditional colorful lower-dense extraction on any bounded-degree-`1` base graph `H`
(a vertex-disjoint union of edges and isolated vertices) under standard Lean axioms, with uniform
hypothesis `Γ.IsBipartiteSparseUniform ((M : ℝ)⁻¹) p (part x) (part y)`. -/
theorem exists_blowup_edgeLabeling_isLowerDensePair_of_degree_le_one.{u}
    {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
      ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
        (H : SimpleGraph W), (∀ x : W, (H.neighborSet x).ncard ≤ 1) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : W⦄, H.Adj x y → Γ.IsBipartiteSparseUniform ((M : ℝ)⁻¹) p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin k),
        ∃ (φ : H.EdgeLabeling (Fin k)) (U : W → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, n / M ≤ #(U x)) ∧ 1 ≤ n / M ∧
          (∀ ⦃x y : W⦄, H.Adj x y → #(U x) = #(U y)) ∧
          ∀ ⦃x y : W⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (k : ℝ))) p (U x) (U y) := by
  obtain ⟨M₁, hM₁, N₁, hN₁, η₁, hη₁0, hη₁1, hsingle⟩ :=
    exists_monochromatic_isLowerDensePair_of_bipartiteSparseUniform_le.{u} hk hε
  let M : ℕ := max M₁ ⌈1 / η₁⌉₊
  have hM : 1 ≤ M := le_trans hM₁ (le_max_left _ _)
  let N₀ : ℕ := max N₁ M
  have hN₀ : 1 ≤ N₀ := le_trans hN₁ (le_max_left _ _)
  have hMinv_le : (M : ℝ)⁻¹ ≤ η₁ := by
    have hceil : 1 / η₁ ≤ (M : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right M₁ _))
    rw [inv_eq_one_div]
    exact (div_le_iff₀ (by positivity)).mpr
      ((div_le_iff₀ hη₁0).mp hceil |>.trans_eq (mul_comm _ _))
  refine ⟨M, hM, N₀, hN₀, ?_⟩
  intro W V _ _ H hdeg Γ _ part hdisj n hn hcard p hp0 hp1 hΓ C
  classical
  have hn_N₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn_M : M ≤ n := (le_max_right N₁ M).trans hn
  have hn_div_pos : 1 ≤ n / M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hdiv_le_M₁ : n / M ≤ n / M₁ := Nat.div_le_div_left (le_max_left _ _) hM₁
  have hpair : ∀ x y : W, H.Adj x y →
      ∃ (i : Fin k) (A' B' : Finset V),
        A' ⊆ part x ∧ B' ⊆ part y ∧ #A' = #B' ∧ n / M ≤ #A' ∧
        (C.labelGraph i).IsLowerDensePair ε (1 / (2 * (k : ℝ))) p A' B' := by
    intro x y hxy
    obtain ⟨i, A', B', hA', hB', heq, hge, _, hld⟩ :=
      hsingle Γ (hdisj (H.ne_of_adj hxy)) hn_N₁ (hcard x) (hcard y) hp0 hp1
        ((hΓ hxy).mono_lam hMinv_le hp0.le) C
    exact ⟨i, A', B', hA', hB', heq, hdiv_le_M₁.trans hge, hld⟩
  let colXY (x y : W) (hxy : H.Adj x y) : Fin k := (hpair x y hxy).choose
  let leftXY (x y : W) (hxy : H.Adj x y) : Finset V := (hpair x y hxy).choose_spec.choose
  let rightXY (x y : W) (hxy : H.Adj x y) : Finset V :=
    (hpair x y hxy).choose_spec.choose_spec.choose
  have hspecXY (x y : W) (hxy : H.Adj x y) :=
    (hpair x y hxy).choose_spec.choose_spec.choose_spec
  have hunique : ∀ x y₁ y₂ : W, H.Adj x y₁ → H.Adj x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    by_contra hne
    have hsub : ({y₁, y₂} : Set W) ⊆ H.neighborSet x := fun z hz ↦ by
      rcases hz with rfl | rfl <;> simpa [mem_neighborSet]
    have h2 : 2 ≤ (H.neighborSet x).ncard := by
      have hc := Set.ncard_le_ncard hsub (Set.toFinite _)
      rwa [Set.ncard_pair hne] at hc
    exact absurd (h2.trans (hdeg x)) (by omega)
  let U (x : W) : Finset V :=
    if hex : ∃ y : W, H.Adj x y then
      if WellOrderingRel x hex.choose then leftXY x hex.choose hex.choose_spec
      else rightXY hex.choose x hex.choose_spec.symm
    else part x
  let col₀ (x y : W) (hxy : H.Adj x y) : Fin k :=
    if WellOrderingRel x y then colXY x y hxy else colXY y x hxy.symm
  have hcol₀_symm : ∀ x y (hxy : H.Adj x y), col₀ x y hxy = col₀ y x hxy.symm := by
    intro x y hxy; dsimp only [col₀]
    rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
    · have hn : ¬ WellOrderingRel y x := asymm hlt
      simp [hlt, hn]
    · exact absurd heq (H.ne_of_adj hxy)
    · have hn : ¬ WellOrderingRel x y := asymm hgt
      simp [hgt, hn]
  let φ : H.EdgeLabeling (Fin k) :=
    EdgeLabeling.mk col₀ (fun x y hxy ↦ (hcol₀_symm x y hxy).symm)
  have hU_edge : ∀ x y (hxy : H.Adj x y),
      U x = (if WellOrderingRel x y then leftXY x y hxy else rightXY y x hxy.symm) := by
    intro x y hxy
    have hcases : ∀ y₀ (hy₀ : H.Adj x y₀), y₀ = y →
        (if WellOrderingRel x y₀ then leftXY x y₀ hy₀ else rightXY y₀ x hy₀.symm) =
        (if WellOrderingRel x y then leftXY x y hxy else rightXY y x hxy.symm) := by
      rintro y₀ hy₀ rfl; rfl
    dsimp only [U]
    rw [dite_eq_left_of_eq_true (eq_true ⟨y, hxy⟩)]
    exact hcases _ (Exists.choose_spec ⟨y, hxy⟩) (hunique x _ y (Exists.choose_spec ⟨y, hxy⟩) hxy)
  refine ⟨φ, U, ?_, ?_, hn_div_pos, ?_, ?_⟩
  · intro x; dsimp only [U]
    split_ifs with hex hwo
    · exact (hspecXY x hex.choose hex.choose_spec).1
    · exact (hspecXY hex.choose x hex.choose_spec.symm).2.1
    · exact Subset.rfl
  · intro x; dsimp only [U]
    split_ifs with hex hwo
    · exact (hspecXY x hex.choose hex.choose_spec).2.2.2.1
    · have hsp := hspecXY hex.choose x hex.choose_spec.symm
      exact hsp.2.2.1 ▸ hsp.2.2.2.1
    · rw [hcard x]; exact Nat.div_le_self n M
  · intro x y hxy
    rw [hU_edge x y hxy, hU_edge y x hxy.symm]
    rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
    · have hn : ¬ WellOrderingRel y x := asymm hlt
      simp only [hlt, hn, ↓reduceIte]; exact (hspecXY x y hxy).2.2.1
    · exact absurd heq (H.ne_of_adj hxy)
    · have hn : ¬ WellOrderingRel x y := asymm hgt
      simp only [hgt, hn, ↓reduceIte]; exact (hspecXY y x hxy.symm).2.2.1.symm
  · intro x y hxy
    change (C.labelGraph (col₀ x y hxy)).IsLowerDensePair ε (1 / (2 * (k : ℝ))) p (U x) (U y)
    rw [hU_edge x y hxy, hU_edge y x hxy.symm]
    dsimp only [col₀]
    rcases trichotomous_of WellOrderingRel x y with hlt | heq | hgt
    · have hn : ¬ WellOrderingRel y x := asymm hlt
      simp only [hlt, hn, ↓reduceIte]; exact (hspecXY x y hxy).2.2.2.2
    · exact absurd heq (H.ne_of_adj hxy)
    · have hn : ¬ WellOrderingRel x y := asymm hgt
      simp only [hgt, hn, ↓reduceIte]; exact (hspecXY y x hxy.symm).2.2.2.2.symm

end BlowupUtilities

/-! ### Section 3: Random Bipartite `(λ, p)`-Sparse-Uniformity Concentration -/

section BinomialRandomUniformity

private noncomputable def bipEdgeFinset {V : Type*} [DecidableEq V] (U W : Finset V) :
    Finset (Sym2 V) :=
  (U ×ˢ W).image fun xy ↦ s(xy.1, xy.2)

private lemma card_bipEdgeFinset {V : Type*} [DecidableEq V] {U W : Finset V}
    (hd : Disjoint U W) : #(bipEdgeFinset U W) = #U * #W := by
  rw [bipEdgeFinset, card_image_of_injOn, card_product]
  intro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
  obtain ⟨hu₁, _⟩ := mem_product.mp h₁
  obtain ⟨_, hw₂⟩ := mem_product.mp h₂
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact absurd hw₂ (Finset.disjoint_left.mp hd hu₁)

private lemma bipEdgeFinset_subset_top {V : Type*} [Fintype V] [DecidableEq V]
    {U W : Finset V} (hd : Disjoint U W) :
    bipEdgeFinset U W ⊆ (⊤ : SimpleGraph V).edgeFinset := by
  classical
  intro e he
  rcases mem_image.mp he with ⟨⟨u, w⟩, huw, rfl⟩
  obtain ⟨hu, hw⟩ := mem_product.mp huw
  exact mem_edgeFinset.mpr (hd.forall_ne_finset hu hw)

private lemma card_interedges_eq_card_inter_bipEdgeFinset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] {U W : Finset V}
    (hd : Disjoint U W) :
    #(G.interedges U W) = #(G.edgeFinset ∩ bipEdgeFinset U W) := by
  refine card_bij (fun xy _ ↦ s(xy.1, xy.2)) ?_ ?_ ?_
  · intro ⟨u, w⟩ hmem
    obtain ⟨hu, hw, hadj⟩ := (G.mk_mem_interedges_iff).mp hmem
    exact mem_inter.mpr ⟨mem_edgeFinset.mpr hadj,
      mem_image.mpr ⟨(u, w), mem_product.mpr ⟨hu, hw⟩, rfl⟩⟩
  · intro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
    obtain ⟨hu₁, _, _⟩ := (G.mk_mem_interedges_iff).mp h₁
    obtain ⟨_, hw₂, _⟩ := (G.mk_mem_interedges_iff).mp h₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hw₂ (Finset.disjoint_left.mp hd hu₁)
  · intro e he
    obtain ⟨heG, heUW⟩ := mem_inter.mp he
    rcases mem_image.mp heUW with ⟨⟨u, w⟩, huw, rfl⟩
    obtain ⟨hu, hw⟩ := mem_product.mp huw
    exact ⟨(u, w), (G.mk_mem_interedges_iff).mpr ⟨hu, hw, mem_edgeFinset.mp heG⟩, rfl⟩

private lemma binomialRandom_real_singleton_eq_bernoulliWeight {V : Type*} [Fintype V]
    [DecidableEq V] (p : unitInterval) (G : SimpleGraph V) [Fintype G.edgeSet] :
    (SimpleGraph.binomialRandom V p).real {G} =
      Finset.bernoulliWeight (p : ℝ) (⊤ : SimpleGraph V).edgeFinset G.edgeFinset := by
  classical
  have htop_card : #(⊤ : SimpleGraph V).edgeFinset = (Fintype.card V).choose 2 := by
    simpa using @card_edgeFinset_top_eq_card_choose_two V _ _
  have hsub : G.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset := edgeFinset_mono le_top
  have hncard : G.edgeSet.ncard = #G.edgeFinset := by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
  rw [measureReal_def, SimpleGraph.binomialRandom_singleton, hncard,
    Nat.card_eq_fintype_card, Finset.bernoulliWeight_def, card_sdiff_of_subset hsub, htop_card]
  simp [ENNReal.toReal_mul, ENNReal.toReal_pow, unitInterval.coe_symm_eq]

private lemma bernoulliWeight_union_of_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hd : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    Finset.bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      Finset.bernoulliWeight p F₁ A₁ * Finset.bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := hd.mono hA₁ hA₂
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x; simp only [mem_sdiff, mem_union]
    refine ⟨fun ⟨hxF, hxA⟩ ↦ hxF.elim
      (fun h1 ↦ Or.inl ⟨h1, fun h ↦ hxA (Or.inl h)⟩)
      (fun h2 ↦ Or.inr ⟨h2, fun h ↦ hxA (Or.inr h)⟩), ?_⟩
    rintro (⟨h1, hn1⟩ | ⟨h2, hn2⟩)
    · exact ⟨Or.inl h1, by rintro (ha1 | ha2); exacts [hn1 ha1,
        Finset.disjoint_left.mp hd h1 (hA₂ ha2)]⟩
    · exact ⟨Or.inr h2, by rintro (ha1 | ha2); exacts [
        Finset.disjoint_left.mp hd (hA₁ ha1) h2, hn2 ha2]⟩
  rw [Finset.bernoulliWeight_def, Finset.bernoulliWeight_def, Finset.bernoulliWeight_def,
    card_union_of_disjoint hdA, hsdiff,
    card_union_of_disjoint (hd.mono sdiff_subset sdiff_subset), pow_add, pow_add]
  ring

/-- For any disjoint vertex subsets `U, W` in a finite vertex type `V`, the interedge count
`#(G.interedges U W)` under `SimpleGraph.binomialRandom V p` has law `Bin(#U * #W, p)`. -/
theorem hasLaw_card_interedges_binomialRandom {V : Type*} [Finite V]
    (p : unitInterval) {U W : Finset V} (hd : Disjoint U W) :
    HasLaw (fun G : SimpleGraph V ↦ by classical exact #(G.interedges U W))
      Bin(#U * #W, p) (SimpleGraph.binomialRandom V p) := by
  classical
  let _ := Fintype.ofFinite V
  let X : SimpleGraph V → ℕ := fun G ↦ #(G.interedges U W)
  have hmeas : Measurable X := measurable_of_countable X
  refine ⟨hmeas.aemeasurable, Measure.ext_of_singleton fun k ↦ ?_⟩
  have hfin_map : ((SimpleGraph.binomialRandom V p).map X) {k} ≠ ⊤ := measure_ne_top _ _
  have hfin_bin : Bin(#U * #W, p) {k} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin_map, ← ENNReal.ofReal_toReal hfin_bin,
    ← measureReal_def, ← measureReal_def]
  congr 1
  rw [map_measureReal_apply hmeas (measurableSet_singleton k), binomial_real_singleton]
  let E₀ := bipEdgeFinset U W
  let E_all := (⊤ : SimpleGraph V).edgeFinset
  let E_rem := E_all \ E₀
  have hE₀_sub : E₀ ⊆ E_all := bipEdgeFinset_subset_top hd
  have hE₀_card : #E₀ = #U * #W := card_bipEdgeFinset hd
  have hd_E : Disjoint E₀ E_rem := disjoint_sdiff_self_right
  have hunion_E : E₀ ∪ E_rem = E_all := union_sdiff_of_subset hE₀_sub
  let fib : Finset (SimpleGraph V) := univ.filter fun G ↦ X G = k
  have hpre : X ⁻¹' {k} = (⋃ G ∈ fib, ({G} : Set (SimpleGraph V))) := by
    ext G; simp [fib]
  rw [hpre, measureReal_biUnion_finset
    (fun G₁ _ G₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun G _ ↦ measurableSet_singleton G)]
  simp_rw [binomialRandom_real_singleton_eq_bernoulliWeight p]
  have hbij : ∑ G ∈ fib, Finset.bernoulliWeight (p : ℝ) E_all G.edgeFinset =
      ∑ P ∈ E₀.powersetCard k ×ˢ E_rem.powerset,
        Finset.bernoulliWeight (p : ℝ) E_all (P.1 ∪ P.2) := by
    refine sum_bij (fun G _ ↦ (G.edgeFinset ∩ E₀, G.edgeFinset ∩ E_rem)) ?_ ?_ ?_ ?_
    · intro G hG
      have hkG : X G = k := (mem_filter.mp hG).2
      dsimp only [X] at hkG
      rw [card_interedges_eq_card_inter_bipEdgeFinset G hd] at hkG
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hkG⟩,
        mem_powerset.mpr inter_subset_right⟩
    · intro G₁ _ G₂ _ heq
      have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp only at h1 h2
      have hu : ∀ G : SimpleGraph V, (G.edgeFinset ∩ E₀) ∪ (G.edgeFinset ∩ E_rem) =
          G.edgeFinset := fun G ↦ by
        rw [← inter_union_distrib_left, hunion_E, inter_eq_left.mpr (edgeFinset_mono le_top)]
      exact edgeFinset_inj.mp (by rw [← hu G₁, ← hu G₂, h1, h2])
    · intro ⟨A₁, A₂⟩ hP
      obtain ⟨hA₁, hA₂⟩ := mem_product.mp hP
      obtain ⟨hA₁_sub, hA₁_card⟩ := mem_powersetCard.mp hA₁
      have hA₂_sub : A₂ ⊆ E_rem := mem_powerset.mp hA₂
      let G := SimpleGraph.fromEdgeSet (↑(A₁ ∪ A₂) : Set (Sym2 V))
      have hG_edge : G.edgeFinset = A₁ ∪ A₂ := by
        ext e; rw [mem_edgeFinset]
        induction e using Sym2.ind with
        | _ u w =>
          rw [SimpleGraph.mem_edgeSet, fromEdgeSet_adj, Finset.mem_coe]
          refine ⟨fun h ↦ h.1, fun hmem ↦ ⟨hmem, ?_⟩⟩
          have he_top : s(u, w) ∈ E_all := by
            rcases mem_union.mp hmem with h1 | h2
            · exact hE₀_sub (hA₁_sub h1)
            · exact sdiff_subset (hA₂_sub h2)
          exact (⊤ : SimpleGraph V).ne_of_adj
            ((⊤ : SimpleGraph V).mem_edgeSet.mp (mem_edgeFinset.mp he_top))
      have hA₁_inter : (A₁ ∪ A₂) ∩ E₀ = A₁ := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hx0⟩ ↦ h.elim id fun hx2 ↦
          absurd (hA₂_sub hx2) (Finset.disjoint_left.mp hd_E hx0),
          fun hx1 ↦ ⟨Or.inl hx1, hA₁_sub hx1⟩⟩
      have hA₂_inter : (A₁ ∪ A₂) ∩ E_rem = A₂ := by
        ext x; simp only [mem_inter, mem_union]
        exact ⟨fun ⟨h, hxr⟩ ↦ h.elim (fun hx1 ↦
          absurd hxr (Finset.disjoint_left.mp hd_E (hA₁_sub hx1))) id,
          fun hx2 ↦ ⟨Or.inr hx2, hA₂_sub hx2⟩⟩
      have hG_edge₁ : G.edgeFinset ∩ E₀ = A₁ := by rw [hG_edge, hA₁_inter]
      have hG_edge₂ : G.edgeFinset ∩ E_rem = A₂ := by rw [hG_edge, hA₂_inter]
      refine ⟨G, mem_filter.mpr ⟨mem_univ G, ?_⟩, ?_⟩
      · dsimp only [X]
        convert (card_interedges_eq_card_inter_bipEdgeFinset G hd).trans _
        rw [hG_edge₁, hA₁_card]
      · exact Prod.ext (by convert hG_edge₁) (by convert hG_edge₂)
    · intro G _
      rw [← inter_union_distrib_left, hunion_E, inter_eq_left.mpr (edgeFinset_mono le_top)]
  rw [hbij, sum_product]
  have hinner : ∀ A₁ ∈ E₀.powersetCard k,
      ∑ A₂ ∈ E_rem.powerset, Finset.bernoulliWeight (p : ℝ) E_all (A₁ ∪ A₂) =
        (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (#E₀ - k) := by
    intro A₁ hA₁
    obtain ⟨hA₁_sub, hA₁_card⟩ := mem_powersetCard.mp hA₁
    have hcongr : ∀ A₂ ∈ E_rem.powerset,
        Finset.bernoulliWeight (p : ℝ) E_all (A₁ ∪ A₂) =
          Finset.bernoulliWeight (p : ℝ) E₀ A₁ * Finset.bernoulliWeight (p : ℝ) E_rem A₂ := by
      intro A₂ hA₂; rw [← hunion_E]
      exact bernoulliWeight_union_of_disjoint (p : ℝ) hd_E hA₁_sub (mem_powerset.mp hA₂)
    rw [sum_congr rfl hcongr, ← mul_sum, Finset.sum_bernoulliWeight_powerset, mul_one,
      Finset.bernoulliWeight_def, card_sdiff_of_subset hA₁_sub, hA₁_card]
  rw [sum_congr rfl hinner, sum_const, card_powersetCard, hE₀_card, nsmul_eq_mul, mul_assoc]

/-- Multiplicative Chernoff concentration for bipartite `(λ, p)`-sparse-uniformity in
`SimpleGraph.binomialRandom V p`: for disjoint `A, B ⊆ V` of equal cardinality `m ≥ 1`,
`0 < λ ≤ 1`, and `p : unitInterval` with `0 < p`, the failure probability of
`G.IsBipartiteSparseUniform lam p A B` is at most
`2 ^ (2 * m + 1) * exp (-(lam ^ 4 / 3) * p * m ^ 2)`. -/
theorem binomialRandom_not_isBipartiteSparseUniform_le {V : Type*} [Finite V]
    {A B : Finset V} (hd : Disjoint A B) {m : ℕ} (hm : 1 ≤ m) (hAm : #A = m) (hBm : #B = m)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) {p : unitInterval} (hp : 0 < (p : ℝ)) :
    (SimpleGraph.binomialRandom V p).real
      {G | ¬ by classical exact G.IsBipartiteSparseUniform lam (p : ℝ) A B} ≤
      (2 : ℝ) ^ (2 * m + 1) * Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) := by
  classical
  let _ := Fintype.ofFinite V
  let μ := SimpleGraph.binomialRandom V p
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let badPair (UW : Finset V × Finset V) : Set (SimpleGraph V) :=
    if lam * (m : ℝ) ≤ (#UW.1 : ℝ) ∧ lam * (m : ℝ) ≤ (#UW.2 : ℝ) then
      {G | ((by classical exact #(G.interedges UW.1 UW.2) : ℕ) : ℝ) ≤
          (1 - lam) * ((p : ℝ) * ((#UW.1 * #UW.2 : ℕ) : ℝ))} ∪
        {G | (1 + lam) * ((p : ℝ) * ((#UW.1 * #UW.2 : ℕ) : ℝ)) ≤
          ((by classical exact #(G.interedges UW.1 UW.2) : ℕ) : ℝ)}
    else ∅
  have hcov : {G : SimpleGraph V |
        ¬ by classical exact G.IsBipartiteSparseUniform lam (p : ℝ) A B} ⊆
      ⋃ UW ∈ A.powerset ×ˢ B.powerset, badPair UW := by
    intro G hG
    rw [Set.mem_ofPred_eq, isBipartiteSparseUniform_iff] at hG
    push Not at hG
    obtain ⟨U, hUA, W, hWB, hcU, hcW, hfail⟩ := hG
    rw [hAm] at hcU; rw [hBm] at hcW
    have hU_pos : (0 : ℝ) < (#U : ℝ) := (mul_pos hlam0 hm_pos).trans_le hcU
    have hW_pos : (0 : ℝ) < (#W : ℝ) := (mul_pos hlam0 hm_pos).trans_le hcW
    have hUW_pos : (0 : ℝ) < (#U : ℝ) * (#W : ℝ) := mul_pos hU_pos hW_pos
    have hmem_prod : (U, W) ∈ A.powerset ×ˢ B.powerset :=
      mem_product.mpr ⟨mem_powerset.mpr hUA, mem_powerset.mpr hWB⟩
    refine Set.mem_biUnion hmem_prod ?_
    dsimp only [badPair]
    rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hcU, hcW⟩ hnot]
    by_cases hlt : (G.edgeDensity U W : ℝ) < (1 - lam) * (p : ℝ)
    · left
      change ((#(G.interedges U W) : ℕ) : ℝ) ≤
        (1 - lam) * ((p : ℝ) * ((#U * #W : ℕ) : ℝ))
      rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, div_lt_iff₀ hUW_pos] at hlt
      push_cast; linarith
    · right
      have hgt : (1 + lam) * (p : ℝ) < (G.edgeDensity U W : ℝ) := hfail (not_lt.mp hlt)
      change (1 + lam) * ((p : ℝ) * ((#U * #W : ℕ) : ℝ)) ≤
        ((#(G.interedges U W) : ℕ) : ℝ)
      rw [edgeDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_mul, Rat.cast_natCast,
        Rat.cast_natCast, lt_div_iff₀ hUW_pos] at hgt
      push_cast; linarith
  have hterm : ∀ UW ∈ A.powerset ×ˢ B.powerset,
      μ.real (badPair UW) ≤ 2 * Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) := by
    intro ⟨U, W⟩ hUW
    obtain ⟨hUA, hWB⟩ := mem_product.mp hUW
    have hdUW : Disjoint U W := hd.mono (mem_powerset.mp hUA) (mem_powerset.mp hWB)
    dsimp only [badPair]
    split_ifs with hlarge
    · obtain ⟨hcU, hcW⟩ := hlarge
      have hlaw := hasLaw_card_interedges_binomialRandom p hdUW
      have hlow := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw hlam0.le
      have hhigh := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial
        hlaw hlam0.le hlam1
      have hprod_ge : lam ^ 2 * (m : ℝ) ^ 2 ≤ ((#U * #W : ℕ) : ℝ) := by
        rw [Nat.cast_mul]
        calc lam ^ 2 * (m : ℝ) ^ 2 = (lam * (m : ℝ)) * (lam * (m : ℝ)) := by ring
          _ ≤ (#U : ℝ) * (#W : ℝ) := mul_le_mul hcU hcW (by positivity) (Nat.cast_nonneg _)
      have hp_mul : (p : ℝ) * (lam ^ 2 * (m : ℝ) ^ 2) ≤ (p : ℝ) * ((#U * #W : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_ge hp.le
      have hp_lam4 : lam ^ 4 * (p : ℝ) * (m : ℝ) ^ 2 ≤
          ((p : ℝ) * ((#U * #W : ℕ) : ℝ)) * lam ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_right hp_mul (sq_nonneg lam)
        linarith [show (p : ℝ) * (lam ^ 2 * (m : ℝ) ^ 2) * lam ^ 2 =
          lam ^ 4 * (p : ℝ) * (m : ℝ) ^ 2 by ring]
      have hexp_low : Real.exp (-((p : ℝ) * ((#U * #W : ℕ) : ℝ)) * lam ^ 2 / 2) ≤
          Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [show 0 ≤ lam ^ 4 * (p : ℝ) * (m : ℝ) ^ 2 by positivity])
      have hexp_high : Real.exp (-((p : ℝ) * ((#U * #W : ℕ) : ℝ)) * lam ^ 2 / 3) ≤
          Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by linarith)
      exact (measureReal_union_le _ _).trans
        ((add_le_add (hlow.trans hexp_low) (hhigh.trans hexp_high)).trans_eq (two_mul _).symm)
    · rw [measureReal_empty]; positivity
  have hmono : μ.real {G | ¬ G.IsBipartiteSparseUniform lam (p : ℝ) A B} ≤
      μ.real (⋃ UW ∈ A.powerset ×ˢ B.powerset, badPair UW) :=
    measureReal_mono hcov (measure_ne_top μ _)
  have h2pow : (#(A.powerset ×ˢ B.powerset) : ℝ) * 2 = (2 : ℝ) ^ (2 * m + 1) := by
    rw [card_product, card_powerset, card_powerset, hAm, hBm, ← pow_add, ← two_mul,
      Nat.cast_pow, Nat.cast_ofNat, pow_succ]
  calc μ.real {G | ¬ G.IsBipartiteSparseUniform lam (p : ℝ) A B}
      ≤ ∑ UW ∈ A.powerset ×ˢ B.powerset, μ.real (badPair UW) :=
        hmono.trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _UW ∈ A.powerset ×ˢ B.powerset,
          2 * Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) := sum_le_sum hterm
    _ = ((#(A.powerset ×ˢ B.powerset) : ℝ) * 2) *
          Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ = (2 : ℝ) ^ (2 * m + 1) * Real.exp (-(lam ^ 4 / 3) * (p : ℝ) * (m : ℝ) ^ 2) := by
        rw [h2pow]

end BinomialRandomUniformity

/-! ### Section 4: Base Cases and Sharpness of the `1 / k` Color-Density Ceiling -/

section BaseCasesAndSharpness

/-- Unconditional `k = 1` density inheritance: every `Fin 1`-edge-labeling `C` of a bipartite
`(λ, p)`-sparse-uniform pair `(A, B)` satisfies `(C.labelGraph 0).IsLowerDensePair ε (1 / 2) p A B`
whenever `λ ≤ min 1 ε` and `0 ≤ p` (with no regularity or container shrinking needed). -/
theorem isLowerDensePair_labelGraph_zero_of_isBipartiteSparseUniform {V : Type*}
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] {lam ε p : ℝ} {A B : Finset V}
    (hΓ : Γ.IsBipartiteSparseUniform lam p A B) (hlam : lam ≤ min 1 ε) (hp : 0 ≤ p)
    (C : Γ.EdgeLabeling (Fin 1)) :
    (C.labelGraph 0).IsLowerDensePair ε (1 / 2) p A B := by
  have hlbl_eq : C.labelGraph 0 = Γ := by
    ext x y; rw [EdgeLabeling.labelGraph_adj]
    exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, Subsingleton.elim _ 0⟩⟩
  rw [isLowerDensePair_iff]
  intro X' hX' Y' hY' hcX hcY
  have hlam_ε : lam ≤ ε := hlam.trans (min_le_right 1 ε)
  have hlow := (isBipartiteSparseUniform_iff.mp hΓ X' hX' Y' hY'
    ((mul_le_mul_of_nonneg_right hlam_ε (Nat.cast_nonneg _)).trans hcX)
    ((mul_le_mul_of_nonneg_right hlam_ε (Nat.cast_nonneg _)).trans hcY)).1
  have hinter : (C.labelGraph 0).interedges X' Y' = Γ.interedges X' Y' := by
    ext ⟨u, v⟩; simp [hlbl_eq]
  have hdens : ((C.labelGraph 0).edgeDensity X' Y' : ℝ) = (Γ.edgeDensity X' Y' : ℝ) := by
    rw [edgeDensity_def, edgeDensity_def, hinter]
  rw [hdens]
  exact (mul_le_mul_of_nonneg_right (by linarith) hp).trans hlow

/-- Unconditional `k = 1` bounded-degree blow-up lower-dense extraction (retaining full cluster
size `M = 1`, `#(U x) = n / 1 = n`, for arbitrary degree bound `Δ`). -/
theorem exists_blowup_edgeLabeling_isLowerDensePair_fin_one.{u}
    {Δ : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 ∧
      ∀ {W : Type*} {V : Type u} [Fintype W] [DecidableEq V]
        (H : SimpleGraph W), (∀ x : W, (H.neighborSet x).ncard ≤ Δ) →
        ∀ (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (part : W → Finset V),
        Pairwise (fun x y ↦ Disjoint (part x) (part y)) →
        ∀ {n : ℕ}, N₀ ≤ n → (∀ x, #(part x) = n) →
        ∀ {p : ℝ}, 0 < p → p ≤ 1 →
        (∀ ⦃x y : W⦄, H.Adj x y → Γ.IsBipartiteSparseUniform η₀ p (part x) (part y)) →
        ∀ C : Γ.EdgeLabeling (Fin 1),
        ∃ (φ : H.EdgeLabeling (Fin 1)) (U : W → Finset V),
          (∀ x, U x ⊆ part x) ∧
          (∀ x, #(U x) = n / M) ∧ 1 ≤ n / M ∧
          ∀ ⦃x y : W⦄ (hxy : H.Adj x y),
            (C.labelGraph (φ.get x y hxy)).IsLowerDensePair
              ε (1 / (2 * (1 : ℝ))) p (U x) (U y) := by
  refine ⟨1, le_rfl, 1, le_rfl, min 1 ε, by positivity, min_le_left 1 ε, ?_⟩
  intro W V _ _ H _ Γ _ part _ n hn hcard p hp0 _ hΓ C
  refine ⟨EdgeLabeling.mk (fun _ _ _ ↦ 0) (fun _ _ _ ↦ rfl), part, fun _ ↦ Subset.rfl,
    fun x ↦ by simp [hcard x], by simpa using hn, fun x y hxy ↦ ?_⟩
  have h0 : (EdgeLabeling.mk (fun _ _ _ ↦ (0 : Fin 1)) (fun _ _ _ ↦ rfl)).get x y hxy = 0 :=
    Subsingleton.elim _ 0
  rw [h0, mul_one]
  exact isLowerDensePair_labelGraph_zero_of_isBipartiteSparseUniform (hΓ hxy) le_rfl hp0.le C

/-- Sharpness of the `1 / k` color-density ceiling on balanced `k`-colorings of `K_{m, m}`:
whenever `1 ≤ k`, `1 ≤ s`, and `m = k * s`, the complete graph `⊤` on `Sum (Fin m) (Fin m)` is
`(η, 1)`-bipartite-sparse-uniform on `(A, B)` for every `η > 0`, yet admits a `Fin k`-edge-labeling
`C` in which every color class `i : Fin k` has global edge density `d_{C_i}(A, B) = 1 / k`. -/
theorem exists_edgeLabeling_edgeDensity_le_inv {k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) :
    let m := k * s
    let A : Finset (Fin m ⊕ Fin m) := univ.map Function.Embedding.inl
    let B : Finset (Fin m ⊕ Fin m) := univ.map Function.Embedding.inr
    Disjoint A B ∧ #A = m ∧ #B = m ∧
      (∀ η : ℝ, 0 < η → (⊤ : SimpleGraph (Fin m ⊕ Fin m)).IsBipartiteSparseUniform η 1 A B) ∧
      ∃ C : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).EdgeLabeling (Fin k),
        ∀ i : Fin k, ((C.labelGraph i).edgeDensity A B : ℝ) = 1 / (k : ℝ) := by
  intro m A B
  have hm_pos : 0 < m := Nat.mul_pos hk hs
  have hdAB : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun x hxA hxB ↦ ?_
    rcases mem_map.mp hxA with ⟨a, _, rfl⟩
    rcases mem_map.mp hxB with ⟨b, _, heq⟩
    exact Sum.inl_ne_inr heq.symm
  have hA_card : #A = m := by simp [A]
  have hB_card : #B = m := by simp [B]
  have hunif : ∀ η : ℝ, 0 < η →
      (⊤ : SimpleGraph (Fin m ⊕ Fin m)).IsBipartiteSparseUniform η 1 A B := by
    intro η hη
    rw [isBipartiteSparseUniform_iff]
    intro U hUA W hWB hcU hcW
    rw [hA_card] at hcU; rw [hB_card] at hcW
    have hU_ne : U.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hη (Nat.cast_pos.mpr hm_pos)).trans_le hcU))
    have hW_ne : W.Nonempty := card_pos.mp (Nat.cast_pos.mp
      ((mul_pos hη (Nat.cast_pos.mpr hm_pos)).trans_le hcW))
    have hdUW : Disjoint U W := hdAB.mono hUA hWB
    have hinter : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).interedges U W = U ×ˢ W := by
      ext ⟨u, w⟩; simp only [mem_interedges_iff, mem_product, top_adj, ne_eq]
      exact ⟨fun ⟨hu, hw, _⟩ ↦ ⟨hu, hw⟩, fun ⟨hu, hw⟩ ↦ ⟨hu, hw, hdUW.forall_ne_finset hu hw⟩⟩
    have hdens : ((⊤ : SimpleGraph (Fin m ⊕ Fin m)).edgeDensity U W : ℝ) = 1 := by
      rw [edgeDensity_def, hinter, card_product]
      push_cast
      exact div_self (mul_ne_zero (Nat.cast_ne_zero.mpr hU_ne.card_pos.ne')
        (Nat.cast_ne_zero.mpr hW_ne.card_pos.ne'))
    rw [hdens]
    exact ⟨by linarith, by linarith⟩
  let idxOf : Fin m ⊕ Fin m → ℕ
    | Sum.inl x => x.val
    | Sum.inr y => y.val
  let C : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).EdgeLabeling (Fin k) :=
    EdgeLabeling.mk
      (fun u v _ ↦ ⟨(idxOf u + idxOf v) % k, Nat.mod_lt _ hk⟩)
      (fun u v _ ↦ by simp [add_comm])
  refine ⟨hdAB, hA_card, hB_card, hunif, C, fun i ↦ ?_⟩
  have hinter_card : #((C.labelGraph i).interedges A B) = m * s := by
    let pairs_i : Finset (Fin m × Fin m) :=
      univ.filter (fun xy : Fin m × Fin m ↦ (xy.1.val + xy.2.val) % k = i.val)
    let pairEmb : Fin m × Fin m ↪ (Fin m ⊕ Fin m) × (Fin m ⊕ Fin m) :=
      ⟨fun xy ↦ (Sum.inl xy.1, Sum.inr xy.2),
        fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
          injection h with h1 h2
          exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)⟩
    have hprod_eq : (C.labelGraph i).interedges A B = pairs_i.map pairEmb := by
      ext ⟨u, w⟩
      simp only [pairs_i, pairEmb, mem_interedges_iff, A, B, mem_map, mem_univ, true_and,
        Function.Embedding.inl_apply, Function.Embedding.inr_apply, EdgeLabeling.labelGraph_adj,
        top_adj, ne_eq, mem_filter]
      constructor
      · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩, _, hcol⟩
        refine ⟨(a, b), ?_, rfl⟩
        have hget : C.get (Sum.inl a) (Sum.inr b) Sum.inl_ne_inr = i := by
          simpa [EdgeLabeling.get_eq] using hcol
        exact congrArg Fin.val hget
      · rintro ⟨⟨a, b⟩, hmod, heq⟩
        injection heq with hu hw
        subst hu; subst hw
        refine ⟨⟨a, rfl⟩, ⟨b, rfl⟩, Sum.inl_ne_inr, ?_⟩
        change C.get (Sum.inl a) (Sum.inr b) Sum.inl_ne_inr = i
        exact Fin.ext hmod
    rw [hprod_eq, card_map]
    have hsum_a : #pairs_i =
        ∑ a : Fin m, #(univ.filter fun b : Fin m ↦ (a.val + b.val) % k = i.val) := by
      dsimp only [pairs_i]
      rw [← univ_product_univ, card_filter, sum_product]
      simp_rw [card_filter]
    rw [hsum_a]
    have hinner_card : ∀ a : Fin m,
        #(univ.filter fun b : Fin m ↦ (a.val + b.val) % k = i.val) = s := by
      intro a
      let r₀ : ℕ := (k - a.val % k + i.val) % k
      have hr₀_lt : r₀ < k := Nat.mod_lt _ hk
      rw [← Fintype.card_fin s, ← card_univ]
      refine card_bij (fun (b : Fin m) _ ↦ (⟨b.val / k, ?_⟩ : Fin s)) ?_ ?_ ?_
      · exact (Nat.div_lt_iff_lt_mul hk).mpr (by have := b.isLt; dsimp [m] at this; linarith)
      · intro _ _; exact mem_univ _
      · intro b₁ hb₁ b₂ hb₂ hdiv
        have hq : b₁.val / k = b₂.val / k := congrArg Fin.val hdiv
        have hm₁ : (a.val + b₁.val) % k = i.val := (mem_filter.mp hb₁).2
        have hm₂ : (a.val + b₂.val) % k = i.val := (mem_filter.mp hb₂).2
        have hmod_eq : b₁.val % k = b₂.val % k := by
          have h1 : (a.val % k + b₁.val % k) % k = i.val := by rw [← Nat.add_mod, hm₁]
          have h2 : (a.val % k + b₂.val % k) % k = i.val := by rw [← Nat.add_mod, hm₂]
          have hlt1 : b₁.val % k < k := Nat.mod_lt _ hk
          have hlt2 : b₂.val % k < k := Nat.mod_lt _ hk
          have halt : a.val % k < k := Nat.mod_lt _ hk
          by_cases hc1 : a.val % k + b₁.val % k < k <;> by_cases hc2 : a.val % k + b₂.val % k < k
          · rw [Nat.mod_eq_of_lt hc1] at h1; rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · push Not at hc2
            rw [Nat.mod_eq_of_lt hc1] at h1
            rw [Nat.mod_eq_sub_mod hc2, Nat.mod_eq_of_lt (by omega)] at h2; omega
          · push Not at hc1
            rw [Nat.mod_eq_sub_mod hc1, Nat.mod_eq_of_lt (by omega)] at h1
            rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · push Not at hc1 hc2
            rw [Nat.mod_eq_sub_mod hc1, Nat.mod_eq_of_lt (by omega)] at h1
            rw [Nat.mod_eq_sub_mod hc2, Nat.mod_eq_of_lt (by omega)] at h2; omega
        exact Fin.ext (by rw [← Nat.div_add_mod b₁.val k, ← Nat.div_add_mod b₂.val k, hq, hmod_eq])
      · intro q _
        let val : ℕ := k * q.val + r₀
        have hval_lt : val < m := by have := q.isLt; dsimp [val, m]; nlinarith
        refine ⟨⟨val, hval_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext ?_⟩
        · dsimp only [val, r₀]
          have halt : a.val % k < k := Nat.mod_lt _ hk
          have hilt : i.val < k := i.isLt
          calc (a.val + (k * q.val + (k - a.val % k + i.val) % k)) % k
              = (a.val % k + (k * q.val + (k - a.val % k + i.val) % k) % k) % k := Nat.add_mod _ _ _
            _ = ((a.val % k) % k + (k - a.val % k + i.val) % k) % k := by
                rw [Nat.mul_add_mod_self_left, Nat.mod_mod, Nat.mod_eq_of_lt halt]
            _ = (a.val % k + (k - a.val % k + i.val)) % k := (Nat.add_mod _ _ _).symm
            _ = (k + i.val) % k := by congr 1; omega
            _ = i.val := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hilt]
        · dsimp only [val]
          rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hr₀_lt, add_zero]
    rw [sum_congr rfl fun a _ ↦ hinner_card a, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [edgeDensity_def, hinter_card, hA_card, hB_card]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_real : (m : ℝ) = (k : ℝ) * (s : ℝ) := by exact_mod_cast rfl
  push_cast
  rw [hm_real]
  field_simp

/-- No density threshold `α > 1 / k` can hold universally on `(A, B)`: for every `1 ≤ k` and every
`α > 1 / k`, taking `ε := min (1 / 2) ((α - 1 / k) / 2) > 0` yields a bipartite
`(η, 1)`-sparse-uniform pair `(A, B)` (for all `η > 0`) and a `Fin k`-edge-labeling `C` such that
no color class `C.labelGraph i` is `(ε, α, 1)`-lower-dense on `(A, B)`. -/
theorem not_forall_exists_labelGraph_isLowerDensePair_gt_inv {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 1 / (k : ℝ) < α) :
    ∃ ε > 0, ∃ (m : ℕ) (A B : Finset (Fin m ⊕ Fin m)),
      1 ≤ m ∧ Disjoint A B ∧ #A = m ∧ #B = m ∧
      (∀ η : ℝ, 0 < η → (⊤ : SimpleGraph (Fin m ⊕ Fin m)).IsBipartiteSparseUniform η 1 A B) ∧
      ∃ C : (⊤ : SimpleGraph (Fin m ⊕ Fin m)).EdgeLabeling (Fin k),
        ∀ i : Fin k, ¬ (C.labelGraph i).IsLowerDensePair ε α 1 A B := by
  let ε : ℝ := min (1 / 2) ((α - 1 / (k : ℝ)) / 2)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨hdAB, hA_card, hB_card, hunif, C, hdens⟩ :=
    exists_edgeLabeling_edgeDensity_le_inv hk (s := 1) le_rfl
  refine ⟨ε, hε0, k * 1, _, _, by omega, hdAB, hA_card, hB_card, hunif, C, fun i hld ↦ ?_⟩
  have hstep := isLowerDensePair_iff.mp hld _ Subset.rfl _ Subset.rfl
    (by nlinarith [Nat.cast_nonneg (α := ℝ) #(univ.map Function.Embedding.inl :
      Finset (Fin (k * 1) ⊕ Fin (k * 1)))])
    (by nlinarith [Nat.cast_nonneg (α := ℝ) #(univ.map Function.Embedding.inr :
      Finset (Fin (k * 1) ⊕ Fin (k * 1)))])
  rw [hdens i, mul_one] at hstep
  have hε_gap : ε ≤ (α - 1 / (k : ℝ)) / 2 := min_le_right _ _
  linarith

end BaseCasesAndSharpness

end SimpleGraph
