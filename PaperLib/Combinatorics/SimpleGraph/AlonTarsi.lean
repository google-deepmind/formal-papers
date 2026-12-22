module

public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.SimpleGraph.GallaiTree
public import PaperLib.Combinatorics.SimpleGraph.ImproperColoring

import Mathlib.Combinatorics.Nullstellensatz

/-!
# Equitable Orientations and the Alon–Tarsi List-Coloring Theorem

This module develops equitable (half-degree) orientations of finite simple graphs, the parity
counts $\mathrm{ee}(D)$ and $\mathrm{eo}(D)$ of even-arc and odd-arc balanced (Eulerian) spanning
subdigraphs of a finite digraph, the canonical multivariate Alon–Tarsi directed graph polynomial
over `ℤ`, the Alon–Tarsi list-coloring theorem (1992) via Alon's Combinatorial Nullstellensatz, and
its $(\lceil \deg_G(v) / 2 \rceil + 1)$-list-coloring consequences and sharpness obstructions:

1. **Subdigraph arc reversal and equitable orientations (`Digraph.reverseSubdigraph`,
   `SimpleGraph.exists_isOrientationOf_outDegree_and_inDegree_le`)**: reversing any `P ≤ D` in an
   orientation `D` of `G` yields `D.reverseSubdigraph P = (D \ P) ⊔ P.reverse` shifting
   `outDegree - inDegree` by `-2 * (P.outDegree v - P.inDegree v)`. Minimizing
   `∑ v, (outDegree v - inDegree v)^2` yields an orientation with `outDegree v` and `inDegree v` at
   most `(G.degree v + 1) / 2` (and `outDegree v ≤ ⌈(G.degree v : ℝ) / 2⌉₊`).
2. **Balanced spanning subdigraph parity counts (`Digraph.evenBalancedSubdigraphCount`,
   `Digraph.oddBalancedSubdigraphCount`)**: cardinalities of
   `{H ≤ D | H.IsBalanced ∧ Even H.arcCount}` and `{H ≤ D | H.IsBalanced ∧ Odd H.arcCount}`, with
   `Finset.card` formulas, `@[simp]` values on `⊥`, `1 ≤ D.evenBalancedSubdigraphCount`,
   monotonicity, converse invariance, sum partition, and `Digraph.Iso` invariance.
3. **Alon–Tarsi polynomial and list-coloring theorem (`Digraph.alonTarsiPolynomial`,
   `Digraph.outDegreeFinsupp`,
   `Digraph.IsOrientationOf.hasListColoring_of_evenBalancedSubdigraphCount_ne`)**: identifies
   `P_D.coeff t_D = ee(D) - eo(D)` in `ℤ`, proves self-loop parity cancellation, and deduces
   `G.HasListColoring L` whenever `ee(D) ≠ eo(D)` and `∀ v, D.outDegree v + 1 ≤ #(L v)`.
4. **Bipartite parity vanishing, half-degree list coloring, and sharpness witnesses**: proves
   `eo(D) = 0` on bipartite orientations, deduces `(⌈deg / 2⌉ + 1)`-list-colorability of finite
   bipartite graphs, and establishes `3`-choosability and non-`2`-choosability of $K_{3,3}$ together
   with cycle parity witnesses on `cycleGraph 3` and `cycleGraph 4`.

## Main declarations

- `Digraph.reverseSubdigraph`, `Digraph.IsOrientationOf.reverseSubdigraph`,
  `Digraph.IsOriented.outDegree_sub_inDegree_reverseSubdigraph`
- `Digraph.IsOrientationOf.natAbs_outDegree_sub_inDegree_le_one_iff`,
  `SimpleGraph.exists_isOrientationOf_natAbs_outDegree_sub_inDegree_le_one`,
  `SimpleGraph.exists_isOrientationOf_outDegree_and_inDegree_le`,
  `SimpleGraph.exists_isOrientationOf_outDegree_le_half`,
  `SimpleGraph.exists_isOrientationOf_outDegree_le_ceil_half`
- `Digraph.evenBalancedSubdigraphCount`, `Digraph.oddBalancedSubdigraphCount`,
  `Digraph.evenBalancedSubdigraphCount_pos`,
  `Digraph.evenBalancedSubdigraphCount_add_oddBalancedSubdigraphCount`,
  `Digraph.Iso.evenBalancedSubdigraphCount_eq`, `Digraph.Iso.oddBalancedSubdigraphCount_eq`
- `Digraph.alonTarsiPolynomial`, `Digraph.outDegreeFinsupp`,
  `Digraph.eval_alonTarsiPolynomial_ne_zero_iff`,
  `Digraph.coeff_outDegreeFinsupp_alonTarsiPolynomial`,
  `Digraph.totalDegree_alonTarsiPolynomial_eq_of_ne`,
  `Digraph.evenBalancedSubdigraphCount_eq_odd_of_adj_self`,
  `Digraph.IsOrientationOf.hasListColoring_of_evenBalancedSubdigraphCount_ne`,
  `Digraph.IsOrientationOf.isImproperChoosable_of_evenBalancedSubdigraphCount_ne`
- `Digraph.IsOrientationOf.even_arcCount_of_le_of_isBipartite`,
  `Digraph.IsOrientationOf.oddBalancedSubdigraphCount_eq_zero_of_isBipartite`,
  `Digraph.IsOrientationOf.evenBalancedSubdigraphCount_ne_of_isBipartite`,
  `SimpleGraph.IsBipartite.hasListColoring_of_half_degree_add_one_le`,
  `SimpleGraph.IsBipartite.hasListColoring_of_ceil_half_degree_add_one_le`,
  `SimpleGraph.IsBipartite.isImproperChoosable_zero_half_maxDegree_add_one`
- `SimpleGraph.isImproperChoosable_completeBipartiteGraph_fin_three_three`,
  `SimpleGraph.not_isImproperChoosable_completeBipartiteGraph_fin_three_two`,
  `Digraph.cyclicTriangleDigraph`, `Digraph.evenBalancedSubdigraphCount_cyclicTriangleDigraph`,
  `Digraph.oddBalancedSubdigraphCount_cyclicTriangleDigraph`,
  `SimpleGraph.not_hasListColoring_cycleGraph_three_pair`,
  `Digraph.exists_acyclic_isOrientationOf_cycleGraph_three_counts`,
  `Digraph.cyclicQuadDigraph`, `Digraph.evenBalancedSubdigraphCount_cyclicQuadDigraph`,
  `Digraph.oddBalancedSubdigraphCount_cyclicQuadDigraph`,
  `SimpleGraph.isImproperChoosable_cycleGraph_four_two`

## References

* Ross J. Kang, Matthieu Rosenfeld, *On Vizing's problem for triangle-free graphs*,
  arXiv:2309.10876 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

/-! ### 1. Subdigraph Arc Reversal and Equitable Half-Degree Orientations -/

namespace Digraph
section ReverseSubdigraph
variable {V : Type*}

/-- The digraph `(D \ P) ⊔ P.reverse` obtained from `D` by reversing every arc belonging to `P`
while retaining all remaining arcs of `D`. -/
def reverseSubdigraph (D P : Digraph V) : Digraph V := (D \ P) ⊔ P.reverse

/-- Definitional unfolding of `Digraph.reverseSubdigraph`. -/
lemma reverseSubdigraph_def (D P : Digraph V) :
    D.reverseSubdigraph P = (D \ P) ⊔ P.reverse := rfl

@[simp, grind =]
theorem reverseSubdigraph_adj (D P : Digraph V) (u v : V) :
    (D.reverseSubdigraph P).Adj u v ↔ (D.Adj u v ∧ ¬ P.Adj u v) ∨ P.Adj v u := .rfl

@[simp, grind =]
theorem reverseSubdigraph_bot (D : Digraph V) : D.reverseSubdigraph ⊥ = D := by
  ext; simp

@[simp, grind =]
theorem reverseSubdigraph_self (D : Digraph V) : D.reverseSubdigraph D = D.reverse := by
  ext; simp

/-- Reversing the arcs of any spanning subdigraph `P ≤ D` of an orientation `D` of `G` yields
another orientation of `G`. -/
theorem IsOrientationOf.reverseSubdigraph {G : SimpleGraph V} {D P : Digraph V}
    (hD : D.IsOrientationOf G) (hP : P ≤ D) :
    (D.reverseSubdigraph P).IsOrientationOf G := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse] at hD ⊢
  obtain ⟨hdisj, hsup⟩ := hD
  have hnot_both : ∀ ⦃u v : V⦄, D.Adj u v → D.Adj v u → False := fun u v huv hvu ↦ by
    have hbot : (D ⊓ D.reverse).Adj u v := ⟨huv, hvu⟩
    rwa [hdisj] at hbot
  constructor
  · ext u v
    simp only [inf_adj, reverse_adj, reverseSubdigraph_adj, bot_adj, iff_false, not_and]
    rintro (⟨huv, hnPuv⟩ | hPvu) (⟨hvu, hnPvu⟩ | hPuv)
    · exact hnot_both huv hvu
    · exact hnPuv hPuv
    · exact hnPvu hPvu
    · exact hnot_both (hP hPuv) (hP hPvu)
  · ext u v
    have huvG : (D.Adj u v ∨ D.Adj v u) ↔ G.toDigraph.Adj u v :=
      (congrArg (fun E : Digraph V ↦ E.Adj u v) hsup).to_iff
    simp only [sup_adj, reverse_adj, reverseSubdigraph_adj]
    rw [← huvG]
    constructor
    · rintro ((⟨huv, -⟩ | hPvu) | (⟨hvu, -⟩ | hPuv))
      exacts [.inl huv, .inr (hP hPvu), .inr hvu, .inl (hP hPuv)]
    · rintro (huv | hvu)
      · by_cases hPuv : P.Adj u v
        exacts [.inr (.inr hPuv), .inl (.inl ⟨huv, hPuv⟩)]
      · by_cases hPvu : P.Adj v u
        exacts [.inl (.inr hPvu), .inr (.inl ⟨hvu, hPvu⟩)]

end ReverseSubdigraph

section ReverseSubdigraphDegrees
variable {V : Type*} [Fintype V]

private lemma outDegree_sup_of_disjoint_aux {D₁ D₂ : Digraph V} (hdisj : Disjoint D₁ D₂)
    (v : V) : (D₁ ⊔ D₂).outDegree v = D₁.outDegree v + D₂.outDegree v := by
  rw [outDegree_eq_ncard, outDegree_eq_ncard, outDegree_eq_ncard,
    show (D₁ ⊔ D₂).outNeighborSet v = D₁.outNeighborSet v ∪ D₂.outNeighborSet v by ext; simp]
  have hunion := Set.ncard_union_eq (s := D₁.outNeighborSet v) (t := D₂.outNeighborSet v)
    (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have hbot : (D₁ ⊓ D₂).Adj v w := ⟨hw₁, hw₂⟩
      rwa [disjoint_iff.mp hdisj] at hbot)
  exact hunion

/-- Reversing the arcs of a spanning subdigraph `P ≤ D` in an oriented finite digraph `D` shifts
the integer degree imbalance `outDegree v - inDegree v` by `-2 * (P.outDegree v - P.inDegree v)`. -/
theorem IsOriented.outDegree_sub_inDegree_reverseSubdigraph {D P : Digraph V}
    (hD : D.IsOriented) (hP : P ≤ D) (v : V) :
    ((D.reverseSubdigraph P).outDegree v : ℤ) - ((D.reverseSubdigraph P).inDegree v : ℤ) =
      ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)) -
        2 * ((P.outDegree v : ℤ) - (P.inDegree v : ℤ)) := by
  have hDspl : D = (D \ P) ⊔ P := (sdiff_sup_cancel hP).symm
  have hDspl_rev : D.reverse = (D \ P).reverse ⊔ P.reverse := by
    rw [← reverse_sup, ← hDspl]
  have hdisj_DP : Disjoint (D \ P) P := disjoint_sdiff_self_left
  have hdisj_DP_rev : Disjoint (D \ P).reverse P.reverse := by
    rw [disjoint_iff, ← reverse_inf, disjoint_iff.mp hdisj_DP, reverse_bot]
  have hdisj_new : Disjoint (D \ P) P.reverse := by
    rw [disjoint_iff]; ext x y
    simp only [inf_adj, sdiff_adj, reverse_adj, bot_adj, iff_false, not_and]
    exact fun hxy hyx ↦ hD.not_adj_symm hxy.1 (hP hyx)
  have hdisj_new_rev : Disjoint (D \ P).reverse P := by
    rw [disjoint_iff]; ext x y
    simp only [inf_adj, reverse_adj, sdiff_adj, bot_adj, iff_false, not_and]
    exact fun hyx hxy ↦ hD.not_adj_symm hyx.1 (hP hxy)
  have houtD : D.outDegree v = (D \ P).outDegree v + P.outDegree v := by
    conv_lhs => rw [hDspl]
    exact outDegree_sup_of_disjoint_aux hdisj_DP v
  have hinD : D.inDegree v = (D \ P).inDegree v + P.inDegree v := by
    rw [← outDegree_reverse, hDspl_rev, outDegree_sup_of_disjoint_aux hdisj_DP_rev v,
      outDegree_reverse, outDegree_reverse]
  have houtD' : (D.reverseSubdigraph P).outDegree v = (D \ P).outDegree v + P.inDegree v := by
    rw [reverseSubdigraph_def, outDegree_sup_of_disjoint_aux hdisj_new v, outDegree_reverse]
  have hinD' : (D.reverseSubdigraph P).inDegree v = (D \ P).inDegree v + P.outDegree v := by
    rw [← outDegree_reverse, reverseSubdigraph_def, reverse_sup, reverse_reverse,
      outDegree_sup_of_disjoint_aux hdisj_new_rev v, outDegree_reverse]
  omega

/-- For an orientation `D` of a finite simple graph `G`, `|outDegree v - inDegree v| ≤ 1` holds if
and only if both `D.outDegree v` and `D.inDegree v` are at most `(G.degree v + 1) / 2`. -/
theorem IsOrientationOf.natAbs_outDegree_sub_inDegree_le_one_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : Digraph V} (hD : D.IsOrientationOf G) (v : V) :
    ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)).natAbs ≤ 1 ↔
      D.outDegree v ≤ (G.degree v + 1) / 2 ∧ D.inDegree v ≤ (G.degree v + 1) / 2 := by
  have hsum := hD.outDegree_add_inDegree v
  omega

end ReverseSubdigraphDegrees
end Digraph

namespace SimpleGraph
section EquitableOrientation

private lemma arrowPair_injective {V : Type*} {D : Digraph V} :
    Injective (fun a : Σ x y, D.AdjHom x y ↦ (a.1, a.2.1)) := by
  rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  simp [Subsingleton.elim e₁ e₂]

private lemma count_fst_arrowPairs_add_ite_eq {V : Type*} [DecidableEq V] {D : Digraph V}
    {s t : V} (p : TauCeti.ArrowWalk D.AdjHom s t) (v : V) :
    ((p.arrows.map fun a ↦ (a.1, a.2.1)).map Prod.fst).count v + (if v = t then 1 else 0) =
      ((p.arrows.map fun a ↦ (a.1, a.2.1)).map Prod.snd).count v + (if v = s then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons y z p e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      List.count_append, List.count_singleton, beq_iff_eq, eq_comm (b := v)]
    omega

private lemma nat_add_one_div_two_eq_ceil_half (d : ℕ) : (d + 1) / 2 = ⌈(d : ℝ) / 2⌉₊ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · symm
    rw [Nat.ceil_eq_iff (by omega)]
    set k := (d + 1) / 2
    have hk_pos : 1 ≤ k := by omega
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hk1' : 2 * (k : ℝ) < (d : ℝ) + 2 := by exact_mod_cast (show 2 * k < d + 2 by omega)
    have hk2' : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show d ≤ 2 * k by omega)
    constructor <;> linarith

variable {V : Type*} [Fintype V]

private lemma card_filter_mem_nodup_fst [DecidableEq V] (L : List (V × V)) (hL : L.Nodup)
    (v : V) : #{y : V | (v, y) ∈ L} = (L.map Prod.fst).count v := by
  have hbij : #{y : V | (v, y) ∈ L} = #{q ∈ L.toFinset | q.1 = v} :=
    Finset.card_bij (fun y _ ↦ (v, y))
      (fun y hy ↦ mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_filter.mp hy).2, rfl⟩)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
      (fun q hq ↦ ⟨q.2, mem_filter.mpr ⟨mem_univ _, by
        obtain ⟨hqL, rfl⟩ := mem_filter.mp hq; exact List.mem_toFinset.mp hqL⟩,
        Prod.ext (mem_filter.mp hq).2.symm rfl⟩)
  have hfeq : L.toFinset.filter (fun q ↦ q.1 = v) = (L.filter fun q ↦ q.1 == v).toFinset := by
    ext q; simp [beq_iff_eq]
  have hlen : ∀ l : List (V × V),
      (l.filter fun q ↦ q.1 == v).length = (l.map Prod.fst).count v := by
    intro l; induction l with
    | nil => rfl
    | cons q l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hbij, hfeq, List.toFinset_card_of_nodup (hL.filter _), hlen L]

private lemma exists_subdigraph_imbalance_of_reflTransGen [DecidableEq V] {D : Digraph V}
    {u w : V} (huw : ReflTransGen D.Adj u w) (hne : u ≠ w) :
    ∃ P : Digraph V, P ≤ D ∧
      ∀ v : V, (P.outDegree v : ℤ) - (P.inDegree v : ℤ) =
        if v = u then 1 else if v = w then -1 else 0 := by
  obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr huw
  obtain ⟨p, hp, -⟩ := q.exists_isPath_arrows_subset
  let L : List (V × V) := p.arrows.map fun a ↦ (a.1, a.2.1)
  have hL : L.Nodup := hp.nodup_arrows.map arrowPair_injective
  let P : Digraph V := ⟨fun x y ↦ (x, y) ∈ L⟩
  have hPD : P ≤ D := by
    rintro x y hxy
    obtain ⟨a, -, ha⟩ := List.mem_map.mp hxy
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha
    exact a.2.2.down
  refine ⟨P, hPD, fun v ↦ ?_⟩
  have hout : P.outDegree v = (L.map Prod.fst).count v := by
    rw [Digraph.outDegree_eq_card_filter]
    exact card_filter_mem_nodup_fst L hL v
  have hin : P.inDegree v = (L.map Prod.snd).count v := by
    let _ : DecidableRel P.reverse.Adj := fun x y ↦ inferInstanceAs (Decidable ((y, x) ∈ L))
    have hswap_nodup : (L.map Prod.swap).Nodup := hL.map Prod.swap_injective
    have hfilt : univ.filter (fun y : V ↦ P.reverse.Adj v y) =
        univ.filter (fun y : V ↦ (v, y) ∈ L.map Prod.swap) := by
      ext y
      simp only [mem_filter, mem_univ, true_and, List.mem_map, Prod.exists]
      exact ⟨fun h ↦ ⟨y, v, h, rfl⟩, fun ⟨a, b, hab, heq⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hab⟩
    rw [← Digraph.outDegree_reverse, Digraph.outDegree_eq_card_filter,
      congrArg Finset.card hfilt, card_filter_mem_nodup_fst _ hswap_nodup v, List.map_map]; rfl
  have htel := count_fst_arrowPairs_add_ite_eq p v
  change (L.map Prod.fst).count v + _ = (L.map Prod.snd).count v + _ at htel
  rw [hout, hin]
  by_cases hvu : v = u
  · subst hvu; simp only [↓reduceIte, hne] at htel ⊢; omega
  · by_cases hvw : v = w
    · subst hvw; simp only [hvu, ↓reduceIte] at htel ⊢; omega
    · simp only [hvu, hvw, ↓reduceIte] at htel ⊢; omega

private noncomputable def imbalanceSqSum (D : Digraph V) : ℤ :=
  ∑ v : V, ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)) ^ 2

private lemma imbalanceSqSum_reverse (D : Digraph V) :
    imbalanceSqSum D.reverse = imbalanceSqSum D := by
  simp only [imbalanceSqSum, Digraph.outDegree_reverse, Digraph.inDegree_reverse]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma outDegree_le_inDegree_add_one_of_min {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsOrientationOf G)
    (hmin : ∀ D' : Digraph V, D'.IsOrientationOf G → imbalanceSqSum D ≤ imbalanceSqSum D')
    (u : V) : D.outDegree u ≤ D.inDegree u + 1 := by
  classical
  by_contra hlt
  have hu_ge : D.inDegree u + 2 ≤ D.outDegree u := by omega
  let R : Finset V := univ.filter fun x ↦ ReflTransGen D.Adj u x
  have huR : u ∈ R := mem_filter.mpr ⟨mem_univ u, .refl⟩
  have hout_zero : D.outCutArcCount R = 0 := by
    rw [Digraph.outCutArcCount_def, Set.ncard_eq_zero (Set.toFinite _),
      Set.eq_empty_iff_forall_notMem]
    exact fun ⟨x, y⟩ ⟨hxR, hyR, hxy⟩ ↦
      hyR (mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hxR).2.tail hxy⟩)
  have hcut := D.sum_outDegree_add_inCutArcCount_eq R
  rw [hout_zero, add_zero] at hcut
  have hsum_le : ∑ v ∈ R, D.outDegree v ≤ ∑ v ∈ R, D.inDegree v := by omega
  have hex_sink : ∃ w ∈ R.erase u, D.outDegree w < D.inDegree w := by
    by_contra hall
    push Not at hall
    have hle_erase : ∑ x ∈ R.erase u, D.inDegree x ≤ ∑ x ∈ R.erase u, D.outDegree x :=
      Finset.sum_le_sum hall
    have hR_out := Finset.add_sum_erase R D.outDegree huR
    have hR_in := Finset.add_sum_erase R D.inDegree huR
    omega
  obtain ⟨w, hw_erase, hw_lt⟩ := hex_sink
  obtain ⟨hwu, hwR⟩ := mem_erase.mp hw_erase
  have huw_reach : ReflTransGen D.Adj u w := (mem_filter.mp hwR).2
  obtain ⟨P, hPD, hP_imb⟩ := exists_subdigraph_imbalance_of_reflTransGen huw_reach hwu.symm
  let D' := D.reverseSubdigraph P
  have hD' : D'.IsOrientationOf G := hD.reverseSubdigraph hPD
  let δ : Digraph V → V → ℤ := fun E v ↦ (E.outDegree v : ℤ) - (E.inDegree v : ℤ)
  have hδ : ∀ v : V, δ D' v = δ D v - 2 * ((P.outDegree v : ℤ) - (P.inDegree v : ℤ)) :=
    hD.isOriented.outDegree_sub_inDegree_reverseSubdigraph hPD
  have hδ_u : δ D' u = δ D u - 2 := by rw [hδ u, hP_imb u]; simp
  have hδ_w : δ D' w = δ D w + 2 := by rw [hδ w, hP_imb w]; simp only [hwu, ↓reduceIte]; ring
  have hδ_other : ∀ v ∈ (univ.erase u).erase w, (δ D' v) ^ 2 = (δ D v) ^ 2 := fun v hv ↦ by
    obtain ⟨hvw, hv_eu⟩ := mem_erase.mp hv
    have hvu : v ≠ u := (mem_erase.mp hv_eu).1
    rw [hδ v, hP_imb v]
    simp [hvu, hvw]
  have hsplit : ∀ f : V → ℤ,
      ∑ v : V, f v = f u + (f w + ∑ v ∈ (univ.erase u).erase w, f v) := fun f ↦ by
    rw [← Finset.add_sum_erase univ f (mem_univ u),
      ← Finset.add_sum_erase (univ.erase u) f (mem_erase.mpr ⟨hwu, mem_univ w⟩)]
  have hdiff : imbalanceSqSum D' - imbalanceSqSum D = 4 * (2 - δ D u + δ D w) := by
    change (∑ v : V, (δ D' v) ^ 2) - (∑ v : V, (δ D v) ^ 2) = _
    rw [hsplit (fun v ↦ (δ D' v) ^ 2), hsplit (fun v ↦ (δ D v) ^ 2),
      Finset.sum_congr rfl hδ_other, hδ_u, hδ_w]
    ring
  have hδu_ge : (2 : ℤ) ≤ δ D u := by dsimp [δ]; omega
  have hδw_le : δ D w ≤ -1 := by dsimp [δ]; omega
  have hminD' := hmin D' hD'
  linarith

/-- Every finite simple graph `G` admits an equitable orientation `D` satisfying
`|outDegree v - inDegree v| ≤ 1` at every vertex `v`. -/
theorem exists_isOrientationOf_natAbs_outDegree_sub_inDegree_le_one (G : SimpleGraph V) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      ∀ v : V, ((D.outDegree v : ℤ) - (D.inDegree v : ℤ)).natAbs ≤ 1 := by
  classical
  let Orient : Finset (Digraph V) := univ.filter fun D : Digraph V ↦ D.IsOrientationOf G
  obtain ⟨D₀, hD₀⟩ := G.exists_isOrientationOf
  have hne : Orient.Nonempty := ⟨D₀, mem_filter.mpr ⟨mem_univ D₀, hD₀⟩⟩
  obtain ⟨D, hD_mem, hD_min⟩ := Finset.exists_min_image Orient imbalanceSqSum hne
  have hD : D.IsOrientationOf G := (mem_filter.mp hD_mem).2
  have hmin : ∀ D' : Digraph V, D'.IsOrientationOf G → imbalanceSqSum D ≤ imbalanceSqSum D' :=
    fun D' hD' ↦ hD_min D' (mem_filter.mpr ⟨mem_univ D', hD'⟩)
  have hmin_rev : ∀ D' : Digraph V,
      D'.IsOrientationOf G → imbalanceSqSum D.reverse ≤ imbalanceSqSum D' := fun D' hD' ↦ by
    rw [imbalanceSqSum_reverse]
    exact hmin D' hD'
  refine ⟨D, hD, fun v ↦ ?_⟩
  have h1 := outDegree_le_inDegree_add_one_of_min hD hmin v
  have h2 := outDegree_le_inDegree_add_one_of_min (Digraph.isOrientationOf_reverse_iff.mpr hD)
    hmin_rev v
  rw [Digraph.outDegree_reverse, Digraph.inDegree_reverse] at h2
  omega

/-- Every finite simple graph `G` admits an orientation `D` in which both `D.outDegree v` and
`D.inDegree v` are at most `(G.degree v + 1) / 2` at every vertex `v`. -/
theorem exists_isOrientationOf_outDegree_and_inDegree_le (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      ∀ v : V, D.outDegree v ≤ (G.degree v + 1) / 2 ∧
        D.inDegree v ≤ (G.degree v + 1) / 2 := by
  obtain ⟨D, hD, himb⟩ := G.exists_isOrientationOf_natAbs_outDegree_sub_inDegree_le_one
  exact ⟨D, hD, fun v ↦ (hD.natAbs_outDegree_sub_inDegree_le_one_iff v).mp (himb v)⟩

/-- Every finite simple graph `G` admits an orientation `D` satisfying
`D.outDegree v ≤ (G.degree v + 1) / 2` at every vertex `v`. -/
theorem exists_isOrientationOf_outDegree_le_half (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v : V, D.outDegree v ≤ (G.degree v + 1) / 2 := by
  obtain ⟨D, hD, hle⟩ := G.exists_isOrientationOf_outDegree_and_inDegree_le
  exact ⟨D, hD, fun v ↦ (hle v).1⟩

/-- Every finite simple graph `G` admits an orientation `D` satisfying
`D.outDegree v ≤ ⌈(G.degree v : ℝ) / 2⌉₊` at every vertex `v`. -/
theorem exists_isOrientationOf_outDegree_le_ceil_half (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∃ D : Digraph V, D.IsOrientationOf G ∧
      ∀ v : V, D.outDegree v ≤ ⌈(G.degree v : ℝ) / 2⌉₊ := by
  obtain ⟨D, hD, hle⟩ := G.exists_isOrientationOf_outDegree_le_half
  exact ⟨D, hD, fun v ↦ nat_add_one_div_two_eq_ceil_half (G.degree v) ▸ hle v⟩

end EquitableOrientation
end SimpleGraph

/-! ### 2. Balanced Spanning Subdigraph Parity Counts -/

namespace Digraph
section BalancedSubdigraphCounts
variable {V W : Type*} [Fintype V]

/-- The number $\mathrm{ee}(D)$ of balanced (Eulerian) spanning subdigraphs `H ≤ D` on a finite
vertex type `V` having an even number of directed arcs. -/
noncomputable def evenBalancedSubdigraphCount (D : Digraph V) : ℕ :=
  {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount}.ncard

/-- Definitional `Set.ncard` characterization of `Digraph.evenBalancedSubdigraphCount`. -/
lemma evenBalancedSubdigraphCount_def (D : Digraph V) :
    D.evenBalancedSubdigraphCount =
      {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount}.ncard := rfl

/-- The number $\mathrm{eo}(D)$ of balanced (Eulerian) spanning subdigraphs `H ≤ D` on a finite
vertex type `V` having an odd number of directed arcs. -/
noncomputable def oddBalancedSubdigraphCount (D : Digraph V) : ℕ :=
  {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount}.ncard

/-- Definitional `Set.ncard` characterization of `Digraph.oddBalancedSubdigraphCount`. -/
lemma oddBalancedSubdigraphCount_def (D : Digraph V) :
    D.oddBalancedSubdigraphCount =
      {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount}.ncard := rfl

/-- `Finset.card` characterization of `Digraph.evenBalancedSubdigraphCount` over `Digraph V`. -/
theorem evenBalancedSubdigraphCount_eq_card_filter [DecidableEq V] (D : Digraph V)
    [DecidablePred fun H : Digraph V ↦ H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount] :
    D.evenBalancedSubdigraphCount =
      #{H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount} := by
  rw [evenBalancedSubdigraphCount_def, ← Set.ncard_coe_finset]
  congr 1; ext H; simp

/-- `Finset.card` characterization of `Digraph.oddBalancedSubdigraphCount` over `Digraph V`. -/
theorem oddBalancedSubdigraphCount_eq_card_filter [DecidableEq V] (D : Digraph V)
    [DecidablePred fun H : Digraph V ↦ H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount] :
    D.oddBalancedSubdigraphCount =
      #{H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount} := by
  rw [oddBalancedSubdigraphCount_def, ← Set.ncard_coe_finset]
  congr 1; ext H; simp

private lemma outDegree_of_finset_arcs [DecidableEq V] (S : Finset (V × V)) (v : V) :
    (⟨fun x y ↦ (x, y) ∈ S⟩ : Digraph V).outDegree v = #{p ∈ S | p.1 = v} := by
  rw [outDegree_eq_card_filter]
  exact Finset.card_bij (fun y _ ↦ (v, y))
    (fun y hy ↦ mem_filter.mpr ⟨(mem_filter.mp hy).2, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
    (fun p hp ↦ ⟨p.2, mem_filter.mpr ⟨mem_univ _, by
      obtain ⟨hpS, rfl⟩ := mem_filter.mp hp; exact hpS⟩,
      Prod.ext (mem_filter.mp hp).2.symm rfl⟩)

private lemma inDegree_of_finset_arcs [DecidableEq V] (S : Finset (V × V)) (v : V) :
    (⟨fun x y ↦ (x, y) ∈ S⟩ : Digraph V).inDegree v = #{p ∈ S | p.2 = v} := by
  rw [inDegree_eq_card_filter]
  exact Finset.card_bij (fun x _ ↦ (x, v))
    (fun x hx ↦ mem_filter.mpr ⟨(mem_filter.mp hx).2, rfl⟩)
    (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
    (fun p hp ↦ ⟨p.1, mem_filter.mpr ⟨mem_univ _, by
      obtain ⟨hpS, rfl⟩ := mem_filter.mp hp; exact hpS⟩,
      Prod.ext rfl (mem_filter.mp hp).2.symm⟩)

private lemma arcCount_of_finset_arcs (S : Finset (V × V)) :
    (⟨fun x y ↦ (x, y) ∈ S⟩ : Digraph V).arcCount = #S := by
  classical
  rw [arcCount_eq_card_filter]; congr 1; ext ⟨x, y⟩; simp

private lemma ncard_balancedSubdigraph_eq_card_powerset_filter [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (P : ℕ → Prop) [DecidablePred P] :
    {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ P H.arcCount}.ncard =
      #(((univ.filter fun p : V × V ↦ D.Adj p.1 p.2).powerset).filter fun S ↦
        (∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v}) ∧ P #S) := by
  let Q : Digraph V → Prop := fun H ↦ H ≤ D ∧ H.IsBalanced ∧ P H.arcCount
  let _ : DecidablePred Q := Classical.decPred Q
  let adjFinset : Digraph V → Finset (V × V) := fun H ↦
    @Finset.filter (V × V) (fun p ↦ H.Adj p.1 p.2) (Classical.decPred _) univ
  have mem_adjFinset : ∀ (H : Digraph V) (x y : V), (x, y) ∈ adjFinset H ↔ H.Adj x y := by
    intro H x y
    simpa only [adjFinset] using
      (@Finset.mem_filter (V × V) (fun p ↦ H.Adj p.1 p.2) (Classical.decPred _) univ (x, y)).trans
        (and_iff_right (mem_univ _))
  have hncard : {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ P H.arcCount}.ncard =
      #{H : Digraph V | Q H} := by rw [← Set.ncard_coe_finset]; congr 1; ext H; simp [Q]
  rw [hncard]
  refine Finset.card_bij (fun H _ ↦ adjFinset H)
    (fun H hH ↦ ?_) (fun H₁ _ H₂ _ heq ↦ ?_) (fun S hS ↦ ?_)
  · obtain ⟨hHD, hbal, hP⟩ := (mem_filter.mp hH).2
    let SH := adjFinset H
    have hH_eq : H = ⟨fun x y ↦ (x, y) ∈ SH⟩ := by ext x y; exact (mem_adjFinset H x y).symm
    refine mem_filter.mpr ⟨mem_powerset.mpr fun ⟨x, y⟩ hp ↦
      mem_filter.mpr ⟨mem_univ _, hHD ((mem_adjFinset H x y).mp hp)⟩, fun v ↦ ?_, ?_⟩
    · have h1 := outDegree_of_finset_arcs SH v
      have h2 := inDegree_of_finset_arcs SH v
      rw [← hH_eq] at h1 h2
      rw [← h2, ← h1, isBalanced_iff.mp hbal v]
    · have hc := arcCount_of_finset_arcs SH
      rw [← hH_eq] at hc; rwa [← hc]
  · ext x y
    rw [← mem_adjFinset H₁ x y, heq, mem_adjFinset H₂ x y]
  · obtain ⟨hSA, hbalS, hPS⟩ := mem_filter.mp hS
    let H : Digraph V := ⟨fun x y ↦ (x, y) ∈ S⟩
    refine ⟨H, mem_filter.mpr ⟨mem_univ H, fun _ _ hxy ↦
      (mem_filter.mp (mem_powerset.mp hSA hxy)).2, isBalanced_iff.mpr fun v ↦ ?_, ?_⟩, ?_⟩
    · rw [inDegree_of_finset_arcs, outDegree_of_finset_arcs, hbalS v]
    · rwa [arcCount_of_finset_arcs]
    · ext ⟨x, y⟩; exact mem_adjFinset H x y

/-- Constructive arc-powerset `Finset.card` formula for `Digraph.evenBalancedSubdigraphCount`. -/
theorem evenBalancedSubdigraphCount_eq_card_powerset_filter [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    D.evenBalancedSubdigraphCount =
      #(((univ.filter fun p : V × V ↦ D.Adj p.1 p.2).powerset).filter fun S ↦
        (∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v}) ∧ Even #S) :=
  ncard_balancedSubdigraph_eq_card_powerset_filter D Even

/-- Constructive arc-powerset `Finset.card` formula for `Digraph.oddBalancedSubdigraphCount`. -/
theorem oddBalancedSubdigraphCount_eq_card_powerset_filter [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    D.oddBalancedSubdigraphCount =
      #(((univ.filter fun p : V × V ↦ D.Adj p.1 p.2).powerset).filter fun S ↦
        (∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v}) ∧ Odd #S) :=
  ncard_balancedSubdigraph_eq_card_powerset_filter D Odd

/-- The empty digraph `⊥` has exactly `1` even balanced spanning subdigraph (namely `⊥` itself). -/
@[simp, grind =]
theorem evenBalancedSubdigraphCount_bot :
    (⊥ : Digraph V).evenBalancedSubdigraphCount = 1 := by
  have heq : {H : Digraph V | H ≤ ⊥ ∧ H.IsBalanced ∧ Even H.arcCount} = {⊥} := by
    ext H
    simp only [Set.mem_ofPred_eq, le_bot_iff, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ by subst h; exact ⟨rfl, isBalanced_bot, by simp⟩⟩
  rw [evenBalancedSubdigraphCount_def, heq, Set.ncard_singleton]

/-- The empty digraph `⊥` has `0` odd balanced spanning subdigraphs. -/
@[simp, grind =]
theorem oddBalancedSubdigraphCount_bot :
    (⊥ : Digraph V).oddBalancedSubdigraphCount = 0 := by
  have heq : {H : Digraph V | H ≤ ⊥ ∧ H.IsBalanced ∧ Odd H.arcCount} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, le_bot_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl - hodd; simp at hodd
  rw [oddBalancedSubdigraphCount_def, heq, Set.ncard_empty]

/-- Monotonicity of `Digraph.evenBalancedSubdigraphCount` under spanning subdigraph inclusion. -/
@[gcongr]
theorem evenBalancedSubdigraphCount_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.evenBalancedSubdigraphCount ≤ D₂.evenBalancedSubdigraphCount := by
  classical
  exact Set.ncard_le_ncard (fun _ ⟨hH, hb, he⟩ ↦ ⟨hH.trans h, hb, he⟩) (Set.toFinite _)

/-- Monotonicity of `Digraph.oddBalancedSubdigraphCount` under spanning subdigraph inclusion. -/
@[gcongr]
theorem oddBalancedSubdigraphCount_mono {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.oddBalancedSubdigraphCount ≤ D₂.oddBalancedSubdigraphCount := by
  classical
  exact Set.ncard_le_ncard (fun _ ⟨hH, hb, ho⟩ ↦ ⟨hH.trans h, hb, ho⟩) (Set.toFinite _)

/-- Every finite digraph `D` has at least one even balanced spanning subdigraph (`⊥ ≤ D`). -/
theorem evenBalancedSubdigraphCount_pos (D : Digraph V) :
    1 ≤ D.evenBalancedSubdigraphCount := by
  simpa using evenBalancedSubdigraphCount_mono (bot_le : (⊥ : Digraph V) ≤ D)

/-- The sum `ee(D) + eo(D)` equals the total number of balanced spanning subdigraphs of `D`. -/
theorem evenBalancedSubdigraphCount_add_oddBalancedSubdigraphCount (D : Digraph V) :
    D.evenBalancedSubdigraphCount + D.oddBalancedSubdigraphCount =
      {H : Digraph V | H ≤ D ∧ H.IsBalanced}.ncard := by
  classical
  have hunion := Set.ncard_union_eq
    (s := {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount})
    (t := {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount})
    (Set.disjoint_left.mpr fun H ⟨_, _, he⟩ ⟨_, _, ho⟩ ↦ (Nat.not_even_iff_odd.mpr ho) he)
  rw [evenBalancedSubdigraphCount_def, oddBalancedSubdigraphCount_def, ← hunion]
  congr 1; ext H
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact ⟨fun h ↦ h.elim (fun h₁ ↦ ⟨h₁.1, h₁.2.1⟩) (fun h₂ ↦ ⟨h₂.1, h₂.2.1⟩),
    fun ⟨h₁, h₂⟩ ↦ (Nat.even_or_odd H.arcCount).imp (fun he ↦ ⟨h₁, h₂, he⟩)
      (fun ho ↦ ⟨h₁, h₂, ho⟩)⟩

/-- `Finset.card` form of the sum identity `ee(D) + eo(D) = #{H ≤ D | H.IsBalanced}`. -/
theorem evenBalancedSubdigraphCount_add_odd_eq_card_filter [DecidableEq V] (D : Digraph V)
    [DecidablePred fun H : Digraph V ↦ H ≤ D ∧ H.IsBalanced] :
    D.evenBalancedSubdigraphCount + D.oddBalancedSubdigraphCount =
      #{H : Digraph V | H ≤ D ∧ H.IsBalanced} := by
  rw [evenBalancedSubdigraphCount_add_oddBalancedSubdigraphCount, ← Set.ncard_coe_finset]
  congr 1; ext H; simp

private lemma ncard_balancedSubdigraph_reverse (D : Digraph V) (P : ℕ → Prop) :
    {H : Digraph V | H ≤ D.reverse ∧ H.IsBalanced ∧ P H.arcCount}.ncard =
      {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ P H.arcCount}.ncard := by
  have himg := Set.ncard_image_of_injective
    {K : Digraph V | K ≤ D ∧ K.IsBalanced ∧ P K.arcCount} reverse_injective
  rw [← himg]
  congr 1; ext H
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hH, hb, hP⟩ ↦ ⟨H.reverse, ⟨reverse_le_reverse_iff.mp (by simpa using hH),
    isBalanced_reverse_iff.mpr hb, by simpa using hP⟩, reverse_reverse H⟩, ?_⟩
  rintro ⟨K, ⟨hK, hb, hP⟩, rfl⟩
  exact ⟨reverse_le_reverse_iff.mpr hK, isBalanced_reverse_iff.mpr hb, by simpa using hP⟩

/-- Arc reversal preserves `Digraph.evenBalancedSubdigraphCount`. -/
@[simp, grind =]
theorem evenBalancedSubdigraphCount_reverse (D : Digraph V) :
    D.reverse.evenBalancedSubdigraphCount = D.evenBalancedSubdigraphCount :=
  ncard_balancedSubdigraph_reverse D Even

/-- Arc reversal preserves `Digraph.oddBalancedSubdigraphCount`. -/
@[simp, grind =]
theorem oddBalancedSubdigraphCount_reverse (D : Digraph V) :
    D.reverse.oddBalancedSubdigraphCount = D.oddBalancedSubdigraphCount :=
  ncard_balancedSubdigraph_reverse D Odd

private def mapSubdigraphEquiv {U U' : Type*} (e : U ≃ U') : Digraph U ≃ Digraph U' where
  toFun H := ⟨fun x y ↦ H.Adj (e.symm x) (e.symm y)⟩
  invFun K := ⟨fun u v ↦ K.Adj (e u) (e v)⟩
  left_inv H := by ext; simp
  right_inv K := by ext; simp

private def subdigraphIso {U U' : Type*} (e : U ≃ U') (H : Digraph U) :
    H.Iso (mapSubdigraphEquiv e H) where
  toEquiv := e
  map_rel_iff' := by simp [mapSubdigraphEquiv]

private lemma iso_ncard_balancedSubdigraph_eq [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (P : ℕ → Prop) :
    {K : Digraph W | K ≤ E ∧ K.IsBalanced ∧ P K.arcCount}.ncard =
      {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ P H.arcCount}.ncard := by
  rw [← Set.ncard_image_of_injective _ (mapSubdigraphEquiv φ.toEquiv).injective]
  congr 1; ext K
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨hKE, hb, hP⟩ ↦ ?_, ?_⟩
  · let H := (mapSubdigraphEquiv φ.toEquiv).symm K
    have hHK : mapSubdigraphEquiv φ.toEquiv H = K :=
      (mapSubdigraphEquiv φ.toEquiv).apply_symm_apply K
    have ψ : H.Iso K := hHK ▸ subdigraphIso φ.toEquiv H
    refine ⟨H, ⟨fun u v huv ↦ φ.map_rel_iff.mp (hKE huv), ψ.isBalanced_iff.mpr hb,
      ψ.arcCount_eq ▸ hP⟩, hHK⟩
  · rintro ⟨H, ⟨hHD, hb, hP⟩, rfl⟩
    let ψ := subdigraphIso φ.toEquiv H
    refine ⟨fun x y hxy ↦ ?_, ψ.isBalanced_iff.mp hb, ψ.arcCount_eq.symm ▸ hP⟩
    have hx : φ (φ.toEquiv.symm x) = x := φ.toEquiv.apply_symm_apply x
    have hy : φ (φ.toEquiv.symm y) = y := φ.toEquiv.apply_symm_apply y
    have h1 := φ.map_rel_iff.mpr (hHD hxy)
    rwa [hx, hy] at h1

/-- Digraph isomorphisms preserve `Digraph.evenBalancedSubdigraphCount`. -/
theorem Iso.evenBalancedSubdigraphCount_eq [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.evenBalancedSubdigraphCount = D.evenBalancedSubdigraphCount :=
  iso_ncard_balancedSubdigraph_eq φ Even

/-- Digraph isomorphisms preserve `Digraph.oddBalancedSubdigraphCount`. -/
theorem Iso.oddBalancedSubdigraphCount_eq [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.oddBalancedSubdigraphCount = D.oddBalancedSubdigraphCount :=
  iso_ncard_balancedSubdigraph_eq φ Odd

end BalancedSubdigraphCounts

/-! ### 3. Directed Graph Polynomial and the Alon–Tarsi List-Coloring Theorem -/

section AlonTarsiPolynomialAndTheorem

private lemma prod_X_eq_monomial {V ι : Type*} (S : Finset ι) (g : ι → V) :
    (∏ i ∈ S, (MvPolynomial.X (g i) : MvPolynomial V ℤ)) =
      MvPolynomial.monomial (∑ i ∈ S, Finsupp.single (g i) 1) 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]

private lemma sum_single_one_apply {V ι : Type*} [DecidableEq V] (S : Finset ι) (g : ι → V)
    (v : V) : (∑ i ∈ S, Finsupp.single (g i) (1 : ℕ)) v = #{i ∈ S | g i = v} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih, Finset.filter_insert]
    by_cases hgv : g a = v
    · simp only [Finsupp.single_apply, hgv, ↓reduceIte,
        Finset.card_insert_of_notMem (fun hm ↦ ha (mem_filter.mp hm).1)]
      omega
    · have hvg : v ≠ g a := Ne.symm hgv
      simp [hgv, hvg]

variable {V α : Type*} [Fintype V]

/-- The canonical multivariate Alon–Tarsi polynomial
$P_D(X) = \prod_{(u, v) \in A(D)} (X_u - X_v) \in \mathbb{Z}[X_v : v \in V]$ of a finite digraph
`D`. -/
noncomputable def alonTarsiPolynomial (D : Digraph V) : MvPolynomial V ℤ := by
  classical
  exact ∏ p ∈ univ.filter (fun p : V × V ↦ D.Adj p.1 p.2),
    (MvPolynomial.X p.1 - MvPolynomial.X p.2)

/-- Definitional expansion of `Digraph.alonTarsiPolynomial` on a decidable adjacency relation. -/
lemma alonTarsiPolynomial_def (D : Digraph V) [DecidableRel D.Adj] :
    D.alonTarsiPolynomial =
      ∏ p ∈ univ.filter (fun p : V × V ↦ D.Adj p.1 p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2) := by
  rw [alonTarsiPolynomial]; congr

/-- The empty digraph `⊥` has Alon–Tarsi polynomial `1`. -/
@[simp, grind =]
theorem alonTarsiPolynomial_bot : (⊥ : Digraph V).alonTarsiPolynomial = 1 := by
  rw [alonTarsiPolynomial_def]; simp

/-- The outdegree multi-index `t_D : V →₀ ℕ` of a finite digraph `D`, assigning `D.outDegree v` to
each vertex `v : V`. -/
noncomputable def outDegreeFinsupp (D : Digraph V) : V →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm D.outDegree

/-- Definitional unfolding of `Digraph.outDegreeFinsupp`. -/
lemma outDegreeFinsupp_def (D : Digraph V) :
    D.outDegreeFinsupp = Finsupp.equivFunOnFinite.symm D.outDegree := rfl

@[simp, grind =]
theorem outDegreeFinsupp_apply (D : Digraph V) (v : V) :
    D.outDegreeFinsupp v = D.outDegree v := rfl

@[simp, grind =]
theorem outDegreeFinsupp_bot : (⊥ : Digraph V).outDegreeFinsupp = 0 := by
  ext v; simp

/-- The total degree of `D.outDegreeFinsupp` equals `D.arcCount`. -/
@[simp, grind =]
theorem degree_outDegreeFinsupp (D : Digraph V) :
    D.outDegreeFinsupp.degree = D.arcCount := by
  classical
  rw [Finsupp.degree_apply,
    Finset.sum_subset (subset_univ D.outDegreeFinsupp.support)
      (fun v _ hv ↦ Finsupp.notMem_support_iff.mp hv)]
  exact D.sum_outDegree_eq_arcCount

/-- Evaluating `D.alonTarsiPolynomial` at `s : V → ℤ` gives a nonzero integer if and only if
`s u ≠ s w` across every directed arc `(u, w)` of `D`. -/
theorem eval_alonTarsiPolynomial_ne_zero_iff {D : Digraph V} {s : V → ℤ} :
    MvPolynomial.eval s D.alonTarsiPolynomial ≠ 0 ↔ ∀ ⦃u w : V⦄, D.Adj u w → s u ≠ s w := by
  classical
  rw [alonTarsiPolynomial_def, map_prod, Finset.prod_ne_zero_iff]
  simp only [mem_filter, mem_univ, true_and, map_sub, MvPolynomial.eval_X, sub_ne_zero]
  exact ⟨fun h u w huw ↦ h (u, w) huw, fun h ⟨u, w⟩ huw ↦ h huw⟩

/-- **Alon–Tarsi combinatorial coefficient formula**: the coefficient of the outdegree monomial
`X ^ D.outDegreeFinsupp` in `D.alonTarsiPolynomial` equals `ee(D) - eo(D)` in `ℤ`. -/
theorem coeff_outDegreeFinsupp_alonTarsiPolynomial (D : Digraph V) :
    D.alonTarsiPolynomial.coeff D.outDegreeFinsupp =
      (D.evenBalancedSubdigraphCount : ℤ) - (D.oddBalancedSubdigraphCount : ℤ) := by
  classical
  let A : Finset (V × V) := univ.filter fun p : V × V ↦ D.Adj p.1 p.2
  let m : Finset (V × V) → (V →₀ ℕ) := fun S ↦
    (∑ p ∈ A \ S, Finsupp.single p.1 1) + (∑ p ∈ S, Finsupp.single p.2 1)
  have hexp : D.alonTarsiPolynomial =
      ∑ S ∈ A.powerset, MvPolynomial.monomial (m S) ((-1 : ℤ) ^ #S) := by
    rw [alonTarsiPolynomial_def, Finset.prod_sub]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hsign : (-1 : MvPolynomial V ℤ) ^ #S = MvPolynomial.C ((-1 : ℤ) ^ #S) := by
      rw [map_pow, map_neg, map_one]
    rw [mul_assoc, prod_X_eq_monomial, prod_X_eq_monomial, MvPolynomial.monomial_mul_monomial,
      mul_one, hsign, MvPolynomial.C_mul_monomial, mul_one]
  have hm_eq : ∀ S ∈ A.powerset,
      (m S = D.outDegreeFinsupp) ↔ ∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v} := by
    intro S hS
    have hsub : S ⊆ A := mem_powerset.mp hS
    rw [DFunLike.ext_iff]
    refine forall_congr' fun v ↦ ?_
    have hmv : m S v = #{p ∈ A \ S | p.1 = v} + #{p ∈ S | p.2 = v} := by
      dsimp only [m]
      rw [FunLike.coe_add, Pi.add_apply, sum_single_one_apply, sum_single_one_apply]
    have hAv : D.outDegreeFinsupp v = #{p ∈ A \ S | p.1 = v} + #{p ∈ S | p.1 = v} := by
      rw [outDegreeFinsupp_apply, outDegree_eq_card_filter]
      have h1 : #{w : V | D.Adj v w} = #{p ∈ A | p.1 = v} :=
        Finset.card_bij (fun w _ ↦ (v, w))
          (fun w hw ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩)
          (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)
          (fun p hp ↦ ⟨p.2, mem_filter.mpr ⟨mem_univ _, by
            obtain ⟨hpA, rfl⟩ := mem_filter.mp hp; exact (mem_filter.mp hpA).2⟩,
            Prod.ext (mem_filter.mp hp).2.symm rfl⟩)
      have hA_split : A = (A \ S) ∪ S := (Finset.sdiff_union_of_subset hsub).symm
      conv_lhs =>
        rw [h1, hA_split, Finset.filter_union,
          Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_sdiff_self_left)]
    rw [hmv, hAv]; omega
  rw [hexp, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, ← Finset.sum_filter]
  have hfilt : A.powerset.filter (fun S ↦ D.outDegreeFinsupp = m S) =
      A.powerset.filter (fun S ↦ ∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v}) := by
    ext S; simp only [mem_filter, eq_comm (a := D.outDegreeFinsupp)]
    exact and_congr_right fun hS ↦ hm_eq S hS
  rw [hfilt]
  set B := A.powerset.filter (fun S ↦ ∀ v : V, #{p ∈ S | p.2 = v} = #{p ∈ S | p.1 = v})
  rw [← Finset.sum_filter_add_sum_filter_not B (fun S ↦ Even #S)]
  have hev_sum : ∑ S ∈ B.filter (fun S ↦ Even #S), (-1 : ℤ) ^ #S =
      (D.evenBalancedSubdigraphCount : ℤ) := by
    rw [Finset.sum_congr rfl (fun S hS ↦ Even.neg_one_pow (mem_filter.mp hS).2),
      Finset.sum_const, nsmul_eq_mul, mul_one,
      evenBalancedSubdigraphCount_eq_card_powerset_filter, Finset.filter_filter]
  have hodd_sum : ∑ S ∈ B.filter (fun S ↦ ¬ Even #S), (-1 : ℤ) ^ #S =
      - (D.oddBalancedSubdigraphCount : ℤ) := by
    have h1 : B.filter (fun S ↦ ¬ Even #S) = B.filter (fun S ↦ Odd #S) := by
      ext S; simp [Nat.not_even_iff_odd]
    rw [h1, Finset.sum_congr rfl (fun S hS ↦ Odd.neg_one_pow (mem_filter.mp hS).2),
      Finset.sum_const, nsmul_eq_mul, mul_neg_one,
      oddBalancedSubdigraphCount_eq_card_powerset_filter, Finset.filter_filter]
  rw [hev_sum, hodd_sum, sub_eq_add_neg]

/-- The total degree of `D.alonTarsiPolynomial` is at most `D.arcCount`. -/
theorem totalDegree_alonTarsiPolynomial_le (D : Digraph V) :
    D.alonTarsiPolynomial.totalDegree ≤ D.arcCount := by
  classical
  rw [alonTarsiPolynomial_def, arcCount_eq_card_filter]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ p ∈ univ.filter (fun p : V × V ↦ D.Adj p.1 p.2),
        (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial V ℤ).totalDegree
      ≤ ∑ _p ∈ univ.filter (fun p : V × V ↦ D.Adj p.1 p.2), 1 := by
        refine Finset.sum_le_sum fun p _ ↦ (MvPolynomial.totalDegree_sub _ _).trans ?_
        simp [MvPolynomial.totalDegree_X]
    _ = #{p : V × V | D.Adj p.1 p.2} := by simp

/-- Whenever `ee(D) ≠ eo(D)`, `D.alonTarsiPolynomial` has total degree equal to `D.arcCount`
(which equals `D.outDegreeFinsupp.degree`). -/
theorem totalDegree_alonTarsiPolynomial_eq_of_ne {D : Digraph V}
    (hne : D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount) :
    D.alonTarsiPolynomial.totalDegree = D.arcCount := by
  refine le_antisymm D.totalDegree_alonTarsiPolynomial_le ?_
  rw [← D.degree_outDegreeFinsupp, Finsupp.degree_apply]
  refine MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ?_)
  rw [coeff_outDegreeFinsupp_alonTarsiPolynomial, sub_ne_zero]
  exact_mod_cast hne

/-- If `D` contains a self-loop `(v, v)`, then `D.alonTarsiPolynomial = 0`. -/
theorem alonTarsiPolynomial_eq_zero_of_adj_self {D : Digraph V} {v : V} (hv : D.Adj v v) :
    D.alonTarsiPolynomial = 0 := by
  classical
  rw [alonTarsiPolynomial_def]
  exact Finset.prod_eq_zero (mem_filter.mpr ⟨mem_univ (v, v), hv⟩) (sub_self _)

/-- **Self-loop parity cancellation**: if `D` contains a self-loop `(v, v)`, then `ee(D) = eo(D)`.
-/
theorem evenBalancedSubdigraphCount_eq_odd_of_adj_self {D : Digraph V} {v : V}
    (hv : D.Adj v v) :
    D.evenBalancedSubdigraphCount = D.oddBalancedSubdigraphCount := by
  have h := D.coeff_outDegreeFinsupp_alonTarsiPolynomial
  have h0 : (0 : MvPolynomial V ℤ).coeff D.outDegreeFinsupp = 0 := by simp
  rw [alonTarsiPolynomial_eq_zero_of_adj_self hv, h0] at h
  omega

/-- Every finite digraph satisfying `ee(D) ≠ eo(D)` is loopless. -/
theorem isLoopless_of_evenBalancedSubdigraphCount_ne {D : Digraph V}
    (hne : D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount) :
    D.IsLoopless :=
  Digraph.isLoopless_iff.mpr fun _ hv ↦ hne (evenBalancedSubdigraphCount_eq_odd_of_adj_self hv)

/-- **Alon–Tarsi list-coloring theorem (1992)**: if `D` is an orientation of a finite simple graph
`G` with `D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount`, then `G` admits a proper
`L`-list coloring for every polymorphic list assignment `L : V → Finset α` satisfying
`D.outDegree v + 1 ≤ #(L v)` at every vertex `v`. -/
theorem IsOrientationOf.hasListColoring_of_evenBalancedSubdigraphCount_ne
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    (hne : D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount)
    {L : V → Finset α} (hL : ∀ v : V, D.outDegree v + 1 ≤ #(L v)) :
    G.HasListColoring L := by
  classical
  let U : Finset α := univ.biUnion L
  have hmemU : ∀ {v : V} {x : α}, x ∈ L v → x ∈ U := fun {v x} hx ↦
    mem_biUnion.mpr ⟨v, mem_univ v, hx⟩
  let emb : α → ℤ := fun x ↦ if hx : x ∈ U then ((U.equivFin ⟨x, hx⟩).val : ℤ) else 0
  have hemb_inj : Set.InjOn emb U := fun x hx y hy hxy ↦ by
    have hx' : x ∈ U := mem_coe.mp hx
    have hy' : y ∈ U := mem_coe.mp hy
    simp only [emb, hx', hy', ↓reduceDIte, Nat.cast_inj] at hxy
    exact Subtype.ext_iff.mp (U.equivFin.injective (Fin.ext hxy))
  let L' : V → Finset ℤ := fun v ↦ (L v).image emb
  have hL'_card : ∀ v : V, D.outDegreeFinsupp v < #(L' v) := fun v ↦ by
    rw [outDegreeFinsupp_apply,
      Finset.card_image_of_injOn (hemb_inj.mono fun _ hx ↦ hmemU hx)]
    exact Nat.lt_of_succ_le (hL v)
  have hcoeff : D.alonTarsiPolynomial.coeff D.outDegreeFinsupp ≠ 0 := by
    rw [coeff_outDegreeFinsupp_alonTarsiPolynomial, sub_ne_zero]
    exact_mod_cast hne
  have hdeg : D.alonTarsiPolynomial.totalDegree = D.outDegreeFinsupp.degree := by
    rw [totalDegree_alonTarsiPolynomial_eq_of_ne hne, degree_outDegreeFinsupp]
  obtain ⟨s, hsL', hs_eval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    D.alonTarsiPolynomial D.outDegreeFinsupp hcoeff hdeg L' hL'_card
  have hs_adj : ∀ ⦃u w : V⦄, D.Adj u w → s u ≠ s w :=
    eval_alonTarsiPolynomial_ne_zero_iff.mp hs_eval
  choose c hcL hc_eq using fun v ↦ mem_image.mp (hsL' v)
  refine SimpleGraph.hasListColoring_iff.mpr
    ⟨SimpleGraph.Coloring.mk c fun {u w} huw heq ↦ ?_, hcL⟩
  have hsuw : s u = s w := by rw [← hc_eq u, ← hc_eq w, heq]
  rcases hD.adj_or_adj_of_adj huw with hDuw | hDwu
  · exact hs_adj hDuw hsuw
  · exact hs_adj hDwu hsuw.symm

/-- Choosability corollary of the Alon–Tarsi theorem: if `D` is an orientation of a finite simple
graph `G` with `ee(D) ≠ eo(D)` and `D.outDegree v < k` for every `v`, then `G` is properly
`k`-choosable (`G.IsImproperChoosable 0 k`). -/
theorem IsOrientationOf.isImproperChoosable_of_evenBalancedSubdigraphCount_ne
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G)
    (hne : D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount)
    {k : ℕ} (hk : ∀ v : V, D.outDegree v < k) :
    G.IsImproperChoosable 0 k := by
  rw [SimpleGraph.isImproperChoosable_iff]
  intro L hL
  obtain ⟨c, hc⟩ := SimpleGraph.hasListColoring_iff.mp
    (hD.hasListColoring_of_evenBalancedSubdigraphCount_ne (L := L) hne fun v ↦ by
      have h1 := hk v; have h2 := hL v; omega)
  exact ⟨c, SimpleGraph.isImproperListColoring_iff.mpr
    ⟨hc, SimpleGraph.isImproperColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

end AlonTarsiPolynomialAndTheorem

/-! ### 4. Bipartite Parity Vanishing, Half-Degree List-Coloring, and Sharpness -/

section BipartiteParity
variable {V : Type*} [Fintype V]

/-- Every balanced spanning subdigraph `H ≤ D` of an orientation `D` of a finite bipartite simple
graph `G` has an even number of directed arcs. -/
theorem IsOrientationOf.even_arcCount_of_le_of_isBipartite {G : SimpleGraph V} {D H : Digraph V}
    (hD : D.IsOrientationOf G) (hbip : G.IsBipartite) (hHD : H ≤ D) (hbal : H.IsBalanced) :
    Even H.arcCount := by
  classical
  obtain ⟨s, t, hst⟩ := hbip.exists_isBipartiteWith
  let S : Finset V := s.toFinset
  have hpart : H.arcCount = H.outCutArcCount S + H.inCutArcCount S := by
    rw [arcCount_eq_card_filter, outCutArcCount_eq_card_filter, inCutArcCount_eq_card_filter,
      ← Finset.card_union_of_disjoint
        (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁.1)]
    congr 1; ext ⟨u, v⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, S, Set.mem_toFinset]
    refine ⟨fun huv ↦ ?_, fun h ↦ h.elim (fun h₁ ↦ h₁.2.2) (fun h₂ ↦ h₂.2.2)⟩
    rcases hst.mem_of_adj (hD.adj_of_adj (hHD huv)) with ⟨hus, hvt⟩ | ⟨hut, hvs⟩
    · exact .inl ⟨hus, Set.disjoint_left.mp hst.disjoint.symm hvt, huv⟩
    · exact .inr ⟨Set.disjoint_left.mp hst.disjoint.symm hut, hvs, huv⟩
  have hcut := isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount.mp hbal S
  exact ⟨H.outCutArcCount S, by omega⟩

/-- On any orientation `D` of a finite bipartite simple graph `G`, there are no odd balanced
spanning subdigraphs: `D.oddBalancedSubdigraphCount = 0`. -/
theorem IsOrientationOf.oddBalancedSubdigraphCount_eq_zero_of_isBipartite
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) (hbip : G.IsBipartite) :
    D.oddBalancedSubdigraphCount = 0 := by
  have hemp : {H : Digraph V | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hHD hbal hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (hD.even_arcCount_of_le_of_isBipartite hbip hHD hbal)
  rw [oddBalancedSubdigraphCount_def, hemp, Set.ncard_empty]

/-- Every orientation `D` of a finite bipartite simple graph `G` satisfies
`D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount`. -/
theorem IsOrientationOf.evenBalancedSubdigraphCount_ne_of_isBipartite
    {G : SimpleGraph V} {D : Digraph V} (hD : D.IsOrientationOf G) (hbip : G.IsBipartite) :
    D.evenBalancedSubdigraphCount ≠ D.oddBalancedSubdigraphCount := by
  have hpos := D.evenBalancedSubdigraphCount_pos
  have hzero := hD.oddBalancedSubdigraphCount_eq_zero_of_isBipartite hbip
  omega

end BipartiteParity
end Digraph

namespace SimpleGraph
section BipartiteHalfDegreeListColoring
variable {V α : Type*} [Fintype V]

/-- **Alon–Tarsi bipartite list-coloring bound (1992)**: every finite bipartite simple graph `G`
admits a proper `L`-list coloring whenever `(G.degree v + 1) / 2 + 1 ≤ #(L v)` at every vertex
`v`. -/
theorem IsBipartite.hasListColoring_of_half_degree_add_one_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) {L : V → Finset α}
    (hL : ∀ v : V, (G.degree v + 1) / 2 + 1 ≤ #(L v)) :
    G.HasListColoring L := by
  obtain ⟨D, hD, hout⟩ := G.exists_isOrientationOf_outDegree_le_half
  exact hD.hasListColoring_of_evenBalancedSubdigraphCount_ne
    (hD.evenBalancedSubdigraphCount_ne_of_isBipartite hbip)
    fun v ↦ (Nat.add_le_add_right (hout v) 1).trans (hL v)

/-- Real-ceiling form of the Alon–Tarsi bipartite list-coloring bound: every finite bipartite
simple graph `G` admits a proper `L`-list coloring whenever
`⌈(G.degree v : ℝ) / 2⌉₊ + 1 ≤ #(L v)` at every vertex `v`. -/
theorem IsBipartite.hasListColoring_of_ceil_half_degree_add_one_le {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) {L : V → Finset α}
    (hL : ∀ v : V, ⌈(G.degree v : ℝ) / 2⌉₊ + 1 ≤ #(L v)) :
    G.HasListColoring L :=
  hbip.hasListColoring_of_half_degree_add_one_le fun v ↦
    (nat_add_one_div_two_eq_ceil_half (G.degree v)).symm ▸ hL v

/-- Every finite bipartite simple graph `G` is properly `((G.maxDegree + 1) / 2 + 1)`-choosable. -/
theorem IsBipartite.isImproperChoosable_zero_half_maxDegree_add_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.IsImproperChoosable 0 ((G.maxDegree + 1) / 2 + 1) := by
  rw [isImproperChoosable_iff]
  intro L hL
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp
    (hbip.hasListColoring_of_half_degree_add_one_le (L := L) fun v ↦ by
      have hdiv : (G.degree v + 1) / 2 ≤ (G.maxDegree + 1) / 2 :=
        Nat.div_le_div_right (Nat.add_le_add_right (G.degree_le_maxDegree v) 1)
      have hcard := hL v
      omega)
  exact ⟨c, isImproperListColoring_iff.mpr
    ⟨hc, isImproperColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

end BipartiteHalfDegreeListColoring

/-! ### 5. Concrete Choosability Sharpness and Cycle Parity Witnesses -/

section K33Sharpness

/-- The complete bipartite graph $K_{3,3}$ on `Fin 3 ⊕ Fin 3` is properly `3`-choosable, matching
the Alon–Tarsi bound `⌈3 / 2⌉ + 1 = 3`. -/
theorem isImproperChoosable_completeBipartiteGraph_fin_three_three :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsImproperChoosable 0 3 := by
  classical
  have hdeg_le : ∀ v : Fin 3 ⊕ Fin 3,
      (completeBipartiteGraph (Fin 3) (Fin 3)).degree v ≤ 3 := by
    rintro (i | j)
    · rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card
        (s := (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (.inl i))
        (t := univ.image Sum.inr) fun w hw ↦ ?_).trans
        (Finset.card_image_le.trans (by simp))
      rcases w with k | k
      · exact absurd ((mem_neighborFinset _ _ _).mp hw) (by simp)
      · exact mem_image.mpr ⟨k, mem_univ k, rfl⟩
    · rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_le_card
        (s := (completeBipartiteGraph (Fin 3) (Fin 3)).neighborFinset (.inr j))
        (t := univ.image Sum.inl) fun w hw ↦ ?_).trans
        (Finset.card_image_le.trans (by simp))
      rcases w with k | k
      · exact mem_image.mpr ⟨k, mem_univ k, rfl⟩
      · exact absurd ((mem_neighborFinset _ _ _).mp hw) (by simp)
  rw [isImproperChoosable_iff]
  intro L hL
  obtain ⟨c, hc⟩ := hasListColoring_iff.mp
    ((IsBipartite.completeBipartiteGraph (Fin 3)
      (Fin 3)).hasListColoring_of_half_degree_add_one_le (L := L) fun v ↦ by
        have hdiv : ((completeBipartiteGraph (Fin 3) (Fin 3)).degree v + 1) / 2 ≤ 2 :=
          Nat.div_le_div_right (Nat.add_le_add_right (hdeg_le v) 1)
        have h2 := hL v
        omega)
  exact ⟨c, isImproperListColoring_iff.mpr
    ⟨hc, isImproperColoring_zero_iff.mpr fun _ _ hadj ↦ c.valid hadj⟩⟩

private def k33BadList : Fin 3 → Finset ℕ
  | 0 => {0, 1}
  | 1 => {0, 2}
  | 2 => {1, 2}

private lemma exists_subset_of_k33BadList {a₀ a₁ a₂ : ℕ}
    (h₀ : a₀ ∈ k33BadList 0) (h₁ : a₁ ∈ k33BadList 1) (h₂ : a₂ ∈ k33BadList 2) :
    ∃ j : Fin 3, ∀ x ∈ k33BadList j, x = a₀ ∨ x = a₁ ∨ x = a₂ := by
  simp only [k33BadList, Finset.mem_insert, Finset.mem_singleton] at h₀ h₁ h₂
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  exacts [⟨0, by simp [k33BadList]⟩, ⟨1, by simp [k33BadList]⟩, ⟨0, by simp [k33BadList]⟩,
    ⟨1, by simp [k33BadList]⟩, ⟨0, by simp [k33BadList]⟩, ⟨0, by simp [k33BadList]⟩,
    ⟨2, by simp [k33BadList]⟩, ⟨2, by simp [k33BadList]⟩]

/-- **Erdős–Rubin–Taylor sharpness witness ($K_{3,3}$)**: the `3`-regular complete bipartite graph
`completeBipartiteGraph (Fin 3) (Fin 3)` is not properly `2`-choosable, proving sharpness of
`⌈deg / 2⌉ + 1`. -/
theorem not_isImproperChoosable_completeBipartiteGraph_fin_three_two :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).IsImproperChoosable 0 2 := by
  rw [isImproperChoosable_iff]
  intro h
  let L : Fin 3 ⊕ Fin 3 → Finset ℕ := Sum.elim k33BadList k33BadList
  have hL : ∀ v : Fin 3 ⊕ Fin 3, #(L v) = 2 := by
    rintro (i | j)
    · fin_cases i <;> decide
    · fin_cases j <;> decide
  obtain ⟨c, hc⟩ := h L hL
  obtain ⟨hcL, hcimp⟩ := isImproperListColoring_iff.mp hc
  have hvalid := isImproperColoring_zero_iff.mp hcimp
  obtain ⟨j, hj⟩ := exists_subset_of_k33BadList (hcL (.inl 0)) (hcL (.inl 1)) (hcL (.inl 2))
  rcases hj (c (.inr j)) (hcL (.inr j)) with h0 | h1 | h2
  · exact hvalid (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 0) (.inr j)) h0.symm
  · exact hvalid (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 1) (.inr j)) h1.symm
  · exact hvalid (by simp : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj (.inl 2) (.inr j)) h2.symm

end K33Sharpness
end SimpleGraph

namespace Digraph
section CycleParityWitnesses

private def cyclicStepDigraph (k : ℕ) : Digraph (Fin (3 + k)) where
  Adj u v := v = u + 1

@[simp]
private lemma cyclicStepDigraph_adj {k : ℕ} (u v : Fin (3 + k)) :
    (cyclicStepDigraph k).Adj u v ↔ v = u + 1 := .rfl

private lemma outDegree_cyclicStepDigraph {k : ℕ} (v : Fin (3 + k)) :
    (cyclicStepDigraph k).outDegree v = 1 := by
  have heq : (cyclicStepDigraph k).outNeighborSet v = {v + 1} := by ext w; simp
  rw [outDegree_eq_ncard, heq, Set.ncard_singleton]

private lemma inDegree_cyclicStepDigraph {k : ℕ} (v : Fin (3 + k)) :
    (cyclicStepDigraph k).inDegree v = 1 := by
  have heq : (cyclicStepDigraph k).inNeighborSet v = {v - 1} := by
    ext u; simp [eq_sub_iff_add_eq, eq_comm]
  rw [inDegree_eq_ncard, heq, Set.ncard_singleton]

private lemma arcCount_cyclicStepDigraph (k : ℕ) :
    (cyclicStepDigraph k).arcCount = 3 + k := by
  rw [← sum_outDegree_eq_arcCount]
  simp [outDegree_cyclicStepDigraph]

private lemma le_cyclicStepDigraph_and_isBalanced_iff {k : ℕ} {H : Digraph (Fin (3 + k))} :
    (H ≤ cyclicStepDigraph k ∧ H.IsBalanced) ↔ H = ⊥ ∨ H = cyclicStepDigraph k := by
  constructor
  · rintro ⟨hHD, hbal⟩
    classical
    have hout_sub : ∀ u : Fin (3 + k),
        H.outDegree u = if H.Adj u (u + 1) then 1 else 0 := fun u ↦ by
      rw [outDegree_eq_ncard]
      split_ifs with hu
      · have hs : H.outNeighborSet u = {u + 1} := by
          ext w; simp only [mem_outNeighborSet_iff, Set.mem_singleton_iff]
          exact ⟨fun h ↦ (cyclicStepDigraph_adj u w).mp (hHD h), fun h ↦ h ▸ hu⟩
        rw [hs, Set.ncard_singleton]
      · have hs : H.outNeighborSet u = ∅ := by
          ext w; simp only [mem_outNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          have hw : w = u + 1 := (cyclicStepDigraph_adj u w).mp (hHD h)
          exact hu (hw ▸ h)
        rw [hs, Set.ncard_empty]
    have hin_sub : ∀ u : Fin (3 + k),
        H.inDegree (u + 1) = if H.Adj u (u + 1) then 1 else 0 := fun u ↦ by
      rw [inDegree_eq_ncard]
      split_ifs with hu
      · have hs : H.inNeighborSet (u + 1) = {u} := by
          ext x; simp only [mem_inNeighborSet_iff, Set.mem_singleton_iff]
          refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hu⟩
          exact add_right_cancel ((cyclicStepDigraph_adj x (u + 1)).mp (hHD h)).symm
        rw [hs, Set.ncard_singleton]
      · have hs : H.inNeighborSet (u + 1) = ∅ := by
          ext x; simp only [mem_inNeighborSet_iff, Set.mem_empty_iff_false, iff_false]
          intro h
          have hx : x = u :=
            add_right_cancel ((cyclicStepDigraph_adj x (u + 1)).mp (hHD h)).symm
          exact hu (hx ▸ h)
        rw [hs, Set.ncard_empty]
    have hstep : ∀ u : Fin (3 + k), H.Adj u (u + 1) ↔ H.Adj (u + 1) (u + 1 + 1) := fun u ↦ by
      have hb := isBalanced_iff.mp hbal (u + 1)
      rw [hin_sub u, hout_sub (u + 1)] at hb
      by_cases h1 : H.Adj u (u + 1) <;> by_cases h2 : H.Adj (u + 1) (u + 1 + 1) <;>
        simp_all
    have hnat : ∀ (m : ℕ) (hm : m < 3 + k),
        H.Adj 0 1 ↔ H.Adj ⟨m, hm⟩ (⟨m, hm⟩ + 1) := by
      intro m; induction m with
      | zero =>
        intro hm
        have h0 : (⟨0, hm⟩ : Fin (3 + k)) = 0 := Fin.ext (Nat.zero_mod _).symm
        rw [h0, zero_add]
      | succ m ih =>
        intro hm
        have hm' : m < 3 + k := by omega
        have h1 : (⟨m + 1, hm⟩ : Fin (3 + k)) = ⟨m, hm'⟩ + 1 := by
          ext
          simp only [Fin.val_add]
          have h1val : (1 : Fin (3 + k)).val = 1 := @Nat.mod_eq_of_lt 1 (3 + k) (by omega)
          rw [h1val, Nat.mod_eq_of_lt hm]
        rw [h1]
        exact (ih hm').trans (hstep ⟨m, hm'⟩)
    by_cases h01 : H.Adj 0 1
    · refine Or.inr ?_
      ext u v; rw [cyclicStepDigraph_adj]
      have hu : H.Adj u (u + 1) := (hnat u.val u.isLt).mp h01
      exact ⟨fun h ↦ (cyclicStepDigraph_adj u v).mp (hHD h), fun h ↦ h ▸ hu⟩
    · refine Or.inl ?_
      ext u v; simp only [bot_adj, iff_false]
      intro huv
      have hv : v = u + 1 := (cyclicStepDigraph_adj u v).mp (hHD huv)
      exact h01 ((hnat u.val u.isLt).mpr (hv ▸ huv))
  · rintro (rfl | rfl)
    · exact ⟨bot_le, isBalanced_bot⟩
    · refine ⟨le_rfl, isBalanced_iff.mpr fun v ↦ ?_⟩
      rw [inDegree_cyclicStepDigraph, outDegree_cyclicStepDigraph]

private lemma bot_ne_cyclicStepDigraph (k : ℕ) :
    (⊥ : Digraph (Fin (3 + k))) ≠ cyclicStepDigraph k := by
  intro h
  have hadj : (cyclicStepDigraph k).Adj 0 1 := by simp
  rw [← h] at hadj; exact hadj

/-- The directed `3`-cycle on `Fin 3` with arcs `0 → 1 → 2 → 0`. -/
def cyclicTriangleDigraph : Digraph (Fin 3) where
  Adj u v := v = u + 1

/-- Definitional unfolding of `Digraph.cyclicTriangleDigraph`. -/
lemma cyclicTriangleDigraph_def : cyclicTriangleDigraph = ⟨fun u v ↦ v = u + 1⟩ := rfl

@[simp, grind =]
theorem cyclicTriangleDigraph_adj (u v : Fin 3) :
    cyclicTriangleDigraph.Adj u v ↔ v = u + 1 := .rfl

/-- `cyclicTriangleDigraph` is an orientation of `SimpleGraph.cycleGraph 3`. -/
theorem isOrientationOf_cyclicTriangleDigraph_cycleGraph_three :
    cyclicTriangleDigraph.IsOrientationOf (SimpleGraph.cycleGraph 3) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [inf_adj, reverse_adj, cyclicTriangleDigraph_adj, bot_adj, iff_false, not_and]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [sup_adj, reverse_adj, cyclicTriangleDigraph_adj, SimpleGraph.toDigraph_adj,
      SimpleGraph.cycleGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Every vertex of `cyclicTriangleDigraph` has outdegree `1`. -/
@[simp]
theorem outDegree_cyclicTriangleDigraph (v : Fin 3) :
    cyclicTriangleDigraph.outDegree v = 1 :=
  outDegree_cyclicStepDigraph (k := 0) v

/-- Every vertex of `cyclicTriangleDigraph` has indegree `1`. -/
@[simp]
theorem inDegree_cyclicTriangleDigraph (v : Fin 3) :
    cyclicTriangleDigraph.inDegree v = 1 :=
  inDegree_cyclicStepDigraph (k := 0) v

/-- `cyclicTriangleDigraph` has `ee = 1` (the empty spanning subdigraph `⊥`). -/
@[simp]
theorem evenBalancedSubdigraphCount_cyclicTriangleDigraph :
    cyclicTriangleDigraph.evenBalancedSubdigraphCount = 1 := by
  have heq : {H : Digraph (Fin 3) | H ≤ cyclicTriangleDigraph ∧ H.IsBalanced ∧ Even H.arcCount} =
      {⊥} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← and_assoc]
    rw [show cyclicTriangleDigraph = cyclicStepDigraph 0 from rfl,
      le_cyclicStepDigraph_and_isBalanced_iff (k := 0)]
    refine ⟨?_, fun h ↦ by subst h; exact ⟨.inl rfl, by simp⟩⟩
    rintro ⟨rfl | rfl, hev⟩
    · rfl
    · rw [arcCount_cyclicStepDigraph 0] at hev
      exact absurd hev (by decide)
  rw [evenBalancedSubdigraphCount_def, heq, Set.ncard_singleton]

/-- `cyclicTriangleDigraph` has `eo = 1` (the full `3`-arc cycle itself), so `ee = eo = 1`. -/
@[simp]
theorem oddBalancedSubdigraphCount_cyclicTriangleDigraph :
    cyclicTriangleDigraph.oddBalancedSubdigraphCount = 1 := by
  have heq : {H : Digraph (Fin 3) | H ≤ cyclicTriangleDigraph ∧ H.IsBalanced ∧ Odd H.arcCount} =
      {cyclicTriangleDigraph} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ← and_assoc]
    rw [show cyclicTriangleDigraph = cyclicStepDigraph 0 from rfl,
      le_cyclicStepDigraph_and_isBalanced_iff (k := 0)]
    refine ⟨?_, fun h ↦ by
      subst h; exact ⟨.inr rfl, by rw [arcCount_cyclicStepDigraph 0]; decide⟩⟩
    rintro ⟨rfl | rfl, hodd⟩
    · simp at hodd
    · rfl
  rw [oddBalancedSubdigraphCount_def, heq, Set.ncard_singleton]

/-- On the transitive orientation `u < v` of `cycleGraph 3`, `ee = 1` and `eo = 0`. -/
theorem exists_acyclic_isOrientationOf_cycleGraph_three_counts :
    ∃ D : Digraph (Fin 3), D.IsOrientationOf (SimpleGraph.cycleGraph 3) ∧
      D.evenBalancedSubdigraphCount = 1 ∧ D.oddBalancedSubdigraphCount = 0 := by
  let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
  have hbal_bot : ∀ H : Digraph (Fin 3), H ≤ D → H.IsBalanced → H = ⊥ := fun H hHD hbal ↦ by
    have hin0 : H.inDegree 0 = 0 := inDegree_eq_zero_iff.mpr fun u hu ↦
      Nat.not_lt_zero u.val (hHD hu)
    have hout0 : ∀ y, ¬ H.Adj 0 y :=
      outDegree_eq_zero_iff.mp ((isBalanced_iff.mp hbal 0).symm.trans hin0)
    have hin1 : H.inDegree 1 = 0 := inDegree_eq_zero_iff.mpr fun u hu ↦ by
      have hu1 : u.val < 1 := hHD hu
      have hu0 : u = 0 := Fin.ext (by omega)
      exact hout0 1 (hu0 ▸ hu)
    have hout1 : ∀ y, ¬ H.Adj 1 y :=
      outDegree_eq_zero_iff.mp ((isBalanced_iff.mp hbal 1).symm.trans hin1)
    ext u v
    simp only [bot_adj, iff_false]
    fin_cases u
    · exact hout0 v
    · exact hout1 v
    · intro huv
      have hv_lt : v.val < 3 := v.isLt
      have h2v : 2 < v.val := hHD huv
      omega
  refine ⟨D, ?_, ?_, ?_⟩
  · rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [inf_adj, reverse_adj, bot_adj, iff_false, not_and, D]
      fin_cases u <;> fin_cases v <;> decide
    · ext u v
      simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj, SimpleGraph.cycleGraph_adj, D]
      fin_cases u <;> fin_cases v <;> decide
  · have heq : {H : Digraph (Fin 3) | H ≤ D ∧ H.IsBalanced ∧ Even H.arcCount} = {⊥} := by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ hbal_bot H h1 h2,
        fun h ↦ by subst h; exact ⟨bot_le, isBalanced_bot, by simp⟩⟩
    rw [evenBalancedSubdigraphCount_def, heq, Set.ncard_singleton]
  · have heq : {H : Digraph (Fin 3) | H ≤ D ∧ H.IsBalanced ∧ Odd H.arcCount} = ∅ := by
      ext H; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2 hodd
      rw [hbal_bot H h1 h2] at hodd; simp at hodd
    rw [oddBalancedSubdigraphCount_def, heq, Set.ncard_empty]

/-- The directed `4`-cycle on `Fin 4` with arcs `0 → 1 → 2 → 3 → 0`. -/
def cyclicQuadDigraph : Digraph (Fin 4) where
  Adj u v := v = u + 1

/-- Definitional unfolding of `Digraph.cyclicQuadDigraph`. -/
lemma cyclicQuadDigraph_def : cyclicQuadDigraph = ⟨fun u v ↦ v = u + 1⟩ := rfl

@[simp, grind =]
theorem cyclicQuadDigraph_adj (u v : Fin 4) :
    cyclicQuadDigraph.Adj u v ↔ v = u + 1 := .rfl

/-- `cyclicQuadDigraph` is an orientation of `SimpleGraph.cycleGraph 4`. -/
theorem isOrientationOf_cyclicQuadDigraph_cycleGraph_four :
    cyclicQuadDigraph.IsOrientationOf (SimpleGraph.cycleGraph 4) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  constructor
  · ext u v
    simp only [inf_adj, reverse_adj, cyclicQuadDigraph_adj, bot_adj, iff_false, not_and]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [sup_adj, reverse_adj, cyclicQuadDigraph_adj, SimpleGraph.toDigraph_adj,
      SimpleGraph.cycleGraph_adj]
    fin_cases u <;> fin_cases v <;> decide

/-- Every vertex of `cyclicQuadDigraph` has outdegree `1`. -/
@[simp]
theorem outDegree_cyclicQuadDigraph (v : Fin 4) :
    cyclicQuadDigraph.outDegree v = 1 :=
  outDegree_cyclicStepDigraph (k := 1) v

/-- Every vertex of `cyclicQuadDigraph` has indegree `1`. -/
@[simp]
theorem inDegree_cyclicQuadDigraph (v : Fin 4) :
    cyclicQuadDigraph.inDegree v = 1 :=
  inDegree_cyclicStepDigraph (k := 1) v

/-- `cyclicQuadDigraph` has `ee = 2` (`⊥` and the `4`-cycle itself). -/
@[simp]
theorem evenBalancedSubdigraphCount_cyclicQuadDigraph :
    cyclicQuadDigraph.evenBalancedSubdigraphCount = 2 := by
  have heq : {H : Digraph (Fin 4) | H ≤ cyclicQuadDigraph ∧ H.IsBalanced ∧ Even H.arcCount} =
      {⊥, cyclicStepDigraph 1} := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, ← and_assoc]
    rw [show cyclicQuadDigraph = cyclicStepDigraph 1 from rfl,
      le_cyclicStepDigraph_and_isBalanced_iff (k := 1)]
    refine ⟨fun h ↦ h.1, ?_⟩
    rintro (rfl | rfl)
    · exact ⟨.inl rfl, by simp⟩
    · exact ⟨.inr rfl, by rw [arcCount_cyclicStepDigraph 1]; decide⟩
  rw [evenBalancedSubdigraphCount_def, heq, Set.ncard_pair (bot_ne_cyclicStepDigraph 1)]

/-- `cyclicQuadDigraph` has `eo = 0`, constructively witnessing bipartite parity reinforcement. -/
@[simp]
theorem oddBalancedSubdigraphCount_cyclicQuadDigraph :
    cyclicQuadDigraph.oddBalancedSubdigraphCount = 0 := by
  have heq : {H : Digraph (Fin 4) | H ≤ cyclicQuadDigraph ∧ H.IsBalanced ∧ Odd H.arcCount} = ∅ := by
    ext H
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, ← and_assoc]
    rw [show cyclicQuadDigraph = cyclicStepDigraph 1 from rfl,
      le_cyclicStepDigraph_and_isBalanced_iff (k := 1)]
    rintro (rfl | rfl) hodd
    · simp at hodd
    · rw [arcCount_cyclicStepDigraph 1] at hodd
      exact absurd hodd (by decide)
  rw [oddBalancedSubdigraphCount_def, heq, Set.ncard_empty]

end CycleParityWitnesses
end Digraph

namespace SimpleGraph
section CycleListColoringWitnesses

/-- Hypothesis-sharpness witness for `ee ≠ eo`: `cycleGraph 3` admits no list coloring from
constant `2`-element lists `{0, 1}`, even though `cyclicTriangleDigraph` has `outDegree v + 1 = 2`
everywhere (with `ee = eo = 1`). -/
theorem not_hasListColoring_cycleGraph_three_pair :
    ¬ (cycleGraph 3).HasListColoring (fun _ : Fin 3 ↦ ({0, 1} : Finset ℕ)) := by
  rw [hasListColoring_iff]
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := c.valid (by decide : (cycleGraph 3).Adj 0 1)
  have h12 : c 1 ≠ c 2 := c.valid (by decide : (cycleGraph 3).Adj 1 2)
  have h02 : c 0 ≠ c 2 := c.valid (by decide : (cycleGraph 3).Adj 0 2)
  have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc0 hc1 hc2
  omega

/-- Non-acyclic Alon–Tarsi witness: `cycleGraph 4` is properly `2`-choosable via
`Digraph.cyclicQuadDigraph` (`ee = 2 ≠ 0 = eo` and `outDegree v = 1 < 2`). -/
theorem isImproperChoosable_cycleGraph_four_two :
    (cycleGraph 4).IsImproperChoosable 0 2 := by
  have hc := Digraph.isOrientationOf_cyclicQuadDigraph_cycleGraph_four
  exact hc.isImproperChoosable_of_evenBalancedSubdigraphCount_ne (by simp) (fun v ↦ by simp)

end CycleListColoringWitnesses
end SimpleGraph
