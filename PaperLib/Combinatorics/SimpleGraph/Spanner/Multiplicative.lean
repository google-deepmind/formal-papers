/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.SimpleGraph.MooreBound

/-!
# Multiplicative Spanners and the High-Girth Edge Bound

This module develops Althöfer--Das--Dobkin--Joseph--Soares (1993) multiplicative graph spanners
and the accompanying Moore-bound edge upper bound for high-girth finite simple graphs:

1. **Minimum-degree peeling (`SimpleGraph.exists_induced_min_degree_gt_avg`)**: any finite simple
   graph with `d * |V| < |E|` contains a nonempty induced subgraph of minimum degree at least
   `d + 1`.
2. **High-girth edge upper bound (`SimpleGraph.card_edgeFinset_le_of_egirth_ge`)**: every finite
   simple graph on `n` vertices with extended girth at least `2 * k + 1` (`1 ≤ k`) has at most
   `n * (n ^ (1 / k) + 1)` edges.
3. **Althöfer et al. greedy `(2k - 1)`-spanner (`SimpleGraph.exists_isMultSpanner_card_le`)**:
   every finite simple graph on `n` vertices admits a `(2 * k - 1)`-multiplicative spanner of
   extended girth at least `2 * k + 1` and at most `n * (n ^ (1 / k) + 1)` edges.
4. **Logarithmic-stretch linear-size spanner (`SimpleGraph.exists_isMultSpanner_log_linear`)**:
   setting `k = Nat.clog 2 n + 1` yields a spanner with stretch at most
   `2 * Real.logb 2 (max n 2) + 3` (and `2 * (Nat.clog 2 n + 1) - 1`) and at most `3 * n` edges.
5. **Non-vacuity witness (`SimpleGraph.exists_nontrivial_althofer_spanner_witness`)**: explicit
   `3`-multiplicative spanner (`pathGraph 4 ≤ ⊤`) on `Fin 4` with `egirth ≥ 5`, together with
   negative witness showing `pathGraph 4` is not a `2`-multiplicative spanner of `K₄`.

## Main declarations

* `SimpleGraph.exists_induced_min_degree_gt_avg`
* `SimpleGraph.card_edgeFinset_le_of_egirth_ge`
* `SimpleGraph.exists_isMultSpanner_card_le`
* `SimpleGraph.exists_isMultSpanner_log_linear`
* `SimpleGraph.exists_nontrivial_althofer_spanner_witness`

## References

* Zihan Tan, Tianyi Zhang, *Almost-Optimal Sublinear Additive Spanners*, arXiv:2303.12768 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-! ### Minimum-degree peeling lemma -/

section Peeling

private lemma exists_subset_induce_min_degree_ge (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    ∀ m : ℕ, ∀ S : Finset V, S.card ≤ m →
      d * S.card < (G.induce (S : Set V)).edgeFinset.card →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧
        ∀ v : T, d + 1 ≤ (G.induce (T : Set V)).degree v := by
  classical
  intro m
  induction m with
  | zero =>
    intro S hSm hS
    obtain ⟨e, _⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hS)
    induction e using Sym2.ind with
    | _ x _ =>
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨x.val, x.property⟩
      omega
  | succ m ih =>
    intro S hSm hS
    have hSne : S.Nonempty := by
      obtain ⟨e, _⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hS)
      induction e using Sym2.ind with
      | _ x _ => exact ⟨x.val, x.property⟩
    by_cases hdeg : ∀ v : S, d + 1 ≤ (G.induce (S : Set V)).degree v
    · exact ⟨S, Finset.Subset.rfl, hSne, hdeg⟩
    · push Not at hdeg
      obtain ⟨v, hv⟩ := hdeg
      have hv_le : (G.induce (S : Set V)).degree v ≤ d := Nat.lt_succ_iff.mp hv
      let S' : Finset V := S.erase v.val
      have hS'card : S'.card + 1 = S.card := Finset.card_erase_add_one v.property
      have hS'm : S'.card ≤ m := by omega
      let E₁ : Finset (Sym2 (S : Set V)) :=
        (G.induce (S : Set V)).edgeFinset.filter (fun e ↦ v ∈ e)
      let E₂ : Finset (Sym2 (S : Set V)) :=
        (G.induce (S : Set V)).edgeFinset.filter (fun e ↦ v ∉ e)
      have hsplit : (G.induce (S : Set V)).edgeFinset.card = E₁.card + E₂.card := by
        simpa only [E₁, E₂] using
          (Finset.card_filter_add_card_filter_not
            (s := (G.induce (S : Set V)).edgeFinset) (p := fun e ↦ v ∈ e)).symm
      have hE₁_le : E₁.card ≤ d := by
        have hsub : E₁ ⊆ ((G.induce (S : Set V)).neighborFinset v).image (fun w ↦ s(v, w)) := by
          intro e he
          obtain ⟨he_edge, hv_mem⟩ := Finset.mem_filter.mp he
          rw [mem_edgeFinset] at he_edge
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv_mem
          exact Finset.mem_image.mpr ⟨w, (mem_neighborFinset _ v w).mpr he_edge, rfl⟩
        calc E₁.card
            ≤ (((G.induce (S : Set V)).neighborFinset v).image (fun w ↦ s(v, w))).card :=
              Finset.card_le_card hsub
          _ ≤ ((G.induce (S : Set V)).neighborFinset v).card := Finset.card_image_le
          _ = (G.induce (S : Set V)).degree v := card_neighborFinset_eq_degree _ v
          _ ≤ d := hv_le
      let incl : {z : V // z ∈ S'} → {z : V // z ∈ S} :=
        fun x ↦ ⟨x.val, Finset.mem_of_mem_erase x.property⟩
      have hE₂_le : E₂.card ≤ (G.induce (S' : Set V)).edgeFinset.card := by
        have hsub : E₂ ⊆ (G.induce (S' : Set V)).edgeFinset.image (Sym2.map incl) := by
          intro e he
          obtain ⟨he_edge, hv_not⟩ := Finset.mem_filter.mp he
          rw [mem_edgeFinset] at he_edge
          induction e using Sym2.ind with
          | _ x y =>
            have hx_ne : x ≠ v := fun h ↦ hv_not (h ▸ Sym2.mem_mk_left x y)
            have hy_ne : y ≠ v := fun h ↦ hv_not (h ▸ Sym2.mem_mk_right x y)
            have hx' : x.val ∈ S' :=
                Finset.mem_erase.mpr ⟨fun h ↦ hx_ne (Subtype.ext h), x.property⟩
            have hy' : y.val ∈ S' :=
                Finset.mem_erase.mpr ⟨fun h ↦ hy_ne (Subtype.ext h), y.property⟩
            refine Finset.mem_image.mpr ⟨s(⟨x.val, hx'⟩, ⟨y.val, hy'⟩), ?_, rfl⟩
            exact mem_edgeFinset.mpr he_edge
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hS'edge : d * S'.card < (G.induce (S' : Set V)).edgeFinset.card := by
        have h1 : d * S'.card + d = d * S.card := by
          rw [← hS'card, Nat.mul_add, Nat.mul_one]
        omega
      obtain ⟨T, hTS', hTne, hTdeg⟩ := ih S' hS'm hS'edge
      exact ⟨T, hTS'.trans (Finset.erase_subset _ _), hTne, hTdeg⟩

/-- **Minimum-degree peeling lemma**: if a finite simple graph `G` satisfies
`d * Fintype.card V < G.edgeFinset.card`, then there exists a nonempty subset `S : Finset V`
such that every vertex in the induced subgraph `G.induce (S : Set V)` has degree at least
`d + 1`. Note that `d * Fintype.card V < G.edgeFinset.card` automatically implies
`0 < G.edgeFinset.card`. -/
theorem exists_induced_min_degree_gt_avg (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (d : ℕ) (hd : d * Fintype.card V < G.edgeFinset.card) :
    ∃ S : Finset V, S.Nonempty ∧ ∀ v : S, d + 1 ≤ (G.induce (S : Set V)).degree v := by
  classical
  have hedge_eq : (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card =
      G.edgeFinset.card := by
    refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) ?_ ?_ ?_
    · intro e he
      rw [mem_edgeFinset] at he ⊢
      induction e using Sym2.ind with
      | _ u v => exact he
    · intro e₁ _ e₂ _ h
      exact Sym2.map.injective Subtype.val_injective h
    · intro e he
      rw [mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        exact ⟨s(⟨u, Finset.mem_univ u⟩, ⟨v, Finset.mem_univ v⟩), mem_edgeFinset.mpr he, rfl⟩
  have huniv : d * (Finset.univ : Finset V).card <
      (G.induce ((Finset.univ : Finset V) : Set V)).edgeFinset.card := by
    rw [Finset.card_univ, hedge_eq]
    exact hd
  obtain ⟨S, _, hSne, hSdeg⟩ :=
    exists_subset_induce_min_degree_ge G d (Fintype.card V) Finset.univ
      (by simp) huniv
  exact ⟨S, hSne, hSdeg⟩

end Peeling

/-! ### High-girth edge upper bound via the Moore bound -/

section HighGirthEdgeBound

private lemma card_edgeFinset_congr (G : SimpleGraph V) (inst₁ inst₂ : Fintype G.edgeSet) :
    @Finset.card _ (@SimpleGraph.edgeFinset V G inst₁) =
      @Finset.card _ (@SimpleGraph.edgeFinset V G inst₂) := by
  have h : inst₁ = inst₂ := Subsingleton.elim inst₁ inst₂
  subst h
  rfl

/-- **High-girth edge upper bound**: every finite simple graph `G` on `n = Fintype.card V` vertices
with extended girth at least `2 * k + 1` (`1 ≤ k`) has at most `n * (n ^ (1 / k) + 1)` edges. -/
theorem card_edgeFinset_le_of_egirth_ge (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    {k : ℕ} (hk : 1 ≤ k) (hg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ G.egirth) :
    (G.edgeFinset.card : ℝ) ≤
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / k) + 1) := by
  classical
  by_cases hn : Fintype.card V = 0
  · have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hn
    have hzero : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero]
      exact Finset.eq_empty_of_forall_notMem fun e _ ↦ by
        induction e using Sym2.ind with
        | _ u _ => exact hempty.false u
    simp [hzero]
  · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    by_contra hgt
    push Not at hgt
    let n : ℕ := Fintype.card V
    let d : ℕ := Nat.floor ((n : ℝ) ^ ((1 : ℝ) / k)) + 1
    have hd_le : (d : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / k) + 1 := by
      have hfl := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) ((1 : ℝ) / k))
      simp only [d, Nat.cast_add, Nat.cast_one]
      linarith
    have hd_mul_lt : d * n < G.edgeFinset.card := by
      have hreal : ((d * n : ℕ) : ℝ) < (G.edgeFinset.card : ℝ) := by
        have h1 : (d : ℝ) * (n : ℝ) ≤ (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / k) + 1) := by
          have := mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg n)
          linarith
        exact lt_of_le_of_lt (by simpa [Nat.cast_mul] using h1) hgt
      exact Nat.cast_lt.mp hreal
    have hd_gt : (n : ℝ) ^ ((1 : ℝ) / k) < (d : ℝ) := by
      simpa only [d, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one ((n : ℝ) ^ ((1 : ℝ) / k))
    have hn_lt_dk : n < d ^ k := by
      have hrpow_pow : ((n : ℝ) ^ ((1 : ℝ) / k)) ^ k = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        have h1 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := one_div_mul_cancel hk_pos.ne'
        rw [h1, Real.rpow_one]
      have hlt_real : (n : ℝ) < (d : ℝ) ^ k := by
        rw [← hrpow_pow]
        exact pow_lt_pow_left₀ hd_gt (Real.rpow_nonneg (Nat.cast_nonneg n) _) (by omega)
      exact_mod_cast hlt_real
    have hd_mul_lt' : d * Fintype.card V <
        @Finset.card _ (@SimpleGraph.edgeFinset V G G.fintypeEdgeSet) := by
      rw [card_edgeFinset_congr G G.fintypeEdgeSet _]
      exact hd_mul_lt
    obtain ⟨S, hSne, hSdeg⟩ := exists_induced_min_degree_gt_avg G d hd_mul_lt'
    have hS_ne : Nonempty (S : Set V) := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
    have hSgirth : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (G.induce (S : Set V)).egirth := by
      refine le_trans hg ?_
      exact (Embedding.induce (S : Set V)).isContained.egirth_le
    have hmoore : mooreBoundOdd (d + 1) k ≤ Fintype.card (S : Set V) :=
      mooreBoundOdd_le_card (G := G.induce (S : Set V)) hSdeg hSgirth
    have hS_le_n : Fintype.card (S : Set V) ≤ n :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hdk_lt_moore : d ^ k < mooreBoundOdd (d + 1) k := by
      rw [mooreBoundOdd_def]
      have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      have hsum : d ^ (k - 1) ≤ ∑ j ∈ Finset.range k, ((d + 1) - 1) ^ j := by
        simpa using Finset.single_le_sum (f := fun j ↦ d ^ j) (fun _ _ ↦ Nat.zero_le _) hmem
      have hpow : d ^ k = d * d ^ (k - 1) := by
        have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
        conv_lhs => rw [hk1, Nat.pow_succ']
      have hmul : d * d ^ (k - 1) ≤ (d + 1) * ∑ j ∈ Finset.range k, ((d + 1) - 1) ^ j :=
        Nat.mul_le_mul (Nat.le_succ d) hsum
      omega
    omega

end HighGirthEdgeBound

/-! ### Althöfer et al. greedy `(2k - 1)`-multiplicative spanner -/

section AlthoferSpanner

private lemma exists_split_walk_of_mem_edges_nodup {G : SimpleGraph V} {u v : V} :
    ∀ {a b : V} (w : G.Walk a b), w.edges.Nodup → s(u, v) ∈ w.edges →
      ∃ (x y : V) (p : G.Walk a x) (q : G.Walk y b),
        s(x, y) = s(u, v) ∧ p.length + q.length + 1 = w.length ∧
          s(u, v) ∉ p.edges ∧ s(u, v) ∉ q.edges
  | _, _, .nil, _, hmem => by simp at hmem
  | a, b, .cons (v := c) hadj w', hnodup, hmem => by
    rw [Walk.edges_cons, List.nodup_cons] at hnodup
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · refine ⟨a, c, .nil, w', heq.symm, ?_, by simp, ?_⟩
      · simp [Walk.length_cons, Nat.add_comm]
      · exact heq ▸ hnodup.1
    · obtain ⟨x, y, p, q, hxy, hlen, hp, hq⟩ :=
        exists_split_walk_of_mem_edges_nodup w' hnodup.2 hmem'
      refine ⟨x, y, .cons hadj p, q, hxy, ?_, ?_, hq⟩
      · simp [Walk.length_cons]
        omega
      · simp only [Walk.edges_cons, List.mem_cons, not_or]
        refine ⟨fun h ↦ hnodup.1 (h ▸ hmem'), hp⟩

private lemma transfer_walk_avoiding_edge {H H' : SimpleGraph V} {u v : V}
    (hsub : ∀ ⦃x y : V⦄, H'.Adj x y → s(x, y) ≠ s(u, v) → H.Adj x y) :
    ∀ {a b : V} (w : H'.Walk a b), s(u, v) ∉ w.edges →
      ∃ w' : H.Walk a b, w'.support = w.support ∧ w'.edges = w.edges ∧ w'.length = w.length
  | a, _, .nil, _ => ⟨.nil, rfl, rfl, rfl⟩
  | a, b, .cons (v := c) hadj q, hnot => by
    rw [Walk.edges_cons, List.mem_cons, not_or] at hnot
    have hadj' : H.Adj a c := hsub hadj (Ne.symm hnot.1)
    obtain ⟨q', hsupp, hedges, hlen⟩ := transfer_walk_avoiding_edge hsub q hnot.2
    refine ⟨.cons hadj' q', ?_, ?_, ?_⟩
    · simp [Walk.support_cons, hsupp]
    · simp [Walk.edges_cons, hedges]
    · simp [Walk.length_cons, hlen]

private lemma isMultSpanner_of_forall_adj {G H : SimpleGraph V} {t : ℕ}
    (hHG : H ≤ G) (hadj : ∀ u v : V, G.Adj u v → H.edist u v ≤ t) :
    G.IsMultSpanner (t : ℝ) H := by
  rw [isMultSpanner_iff]
  refine ⟨hHG, fun u v hreach ↦ ?_⟩
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  have hwalk : ∀ {a b : V} (q : G.Walk a b), H.edist a b ≤ ((t * q.length : ℕ) : ℕ∞) := by
    intro a b q
    induction q with
    | nil => simp
    | @cons a b c hab q' ih =>
      calc H.edist a c
          ≤ H.edist a b + H.edist b c := H.edist_triangle
        _ ≤ (t : ℕ∞) + ((t * q'.length : ℕ) : ℕ∞) := add_le_add (hadj a b hab) ih
        _ = ((t * (Walk.cons hab q').length : ℕ) : ℕ∞) := by
          simp only [Walk.length_cons, Nat.mul_add, Nat.mul_one, Nat.cast_add]
          rw [add_comm (t : ℕ∞)]
  have hed : H.edist u v ≤ ((t * G.dist u v : ℕ) : ℕ∞) := hp ▸ hwalk p
  have hrH : H.Reachable u v :=
    edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed)
  have hdist : H.dist u v ≤ t * G.dist u v := by
    rw [← hrH.coe_dist_eq_edist] at hed
    exact Nat.cast_le.mp hed
  refine ⟨hrH, ?_⟩
  exact_mod_cast hdist

/-- **Althöfer et al. (1993) greedy `(2k - 1)`-multiplicative spanner**: every finite simple graph
`G` on `n = Fintype.card V` vertices and every `k ≥ 1` admit a subgraph `H ≤ G` that is a
`(2 * k - 1)`-multiplicative spanner of `G`, has extended girth at least `2 * k + 1`, and has at
most `n * (n ^ (1 / k) + 1)` edges. -/
theorem exists_isMultSpanner_card_le (G : SimpleGraph V) [Fintype V] {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsMultSpanner (2 * (k : ℝ) - 1) H ∧
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / k) + 1) := by
  classical
  let ℱ : Finset (Finset (Sym2 V)) :=
    G.edgeFinset.powerset.filter fun E ↦
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ (SimpleGraph.fromEdgeSet (E : Set (Sym2 V))).egirth
  have hℱ_ne : ℱ.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, ?_⟩⟩
    simp
  obtain ⟨E₀, hE₀_mem, hE₀_max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  obtain ⟨hE₀_pow, hE₀_girth⟩ := Finset.mem_filter.mp hE₀_mem
  have hE₀_sub : E₀ ⊆ G.edgeFinset := Finset.mem_powerset.mp hE₀_pow
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E₀ : Set (Sym2 V))
  have hHG : H ≤ G := by
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    exact mem_edgeFinset.mp (hE₀_sub (Finset.mem_coe.mp huv.1))
  have hadj_stretch : ∀ u v : V, G.Adj u v → H.edist u v ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
    intro u v huv
    by_cases hHuv : H.Adj u v
    · rw [edist_eq_one_iff_adj.mpr hHuv]
      exact_mod_cast (by omega : 1 ≤ 2 * k - 1)
    · have hu_ne_v : u ≠ v := huv.ne
      have he_not_E₀ : s(u, v) ∉ E₀ := fun he ↦ hHuv (by rw [fromEdgeSet_adj]; exact ⟨he, hu_ne_v⟩)
      have he_G : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
      let E' : Finset (Sym2 V) := insert s(u, v) E₀
      have hE'_sub : E' ⊆ G.edgeFinset := Finset.insert_subset_iff.mpr ⟨he_G, hE₀_sub⟩
      have hE'_lt : E₀.card < E'.card := by
        rw [Finset.card_insert_of_notMem he_not_E₀]
        exact Nat.lt_succ_self _
      have hE'_not_ℱ : E' ∉ ℱ := fun hmem ↦
        not_lt_of_ge (hE₀_max E' hmem) hE'_lt
      let H' : SimpleGraph V := SimpleGraph.fromEdgeSet (E' : Set (Sym2 V))
      have hg_lt : H'.egirth < ((2 * k + 1 : ℕ) : ℕ∞) := by
        by_contra hge
        push Not at hge
        exact hE'_not_ℱ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE'_sub, hge⟩)
      have hnot_acyc : ¬ H'.IsAcyclic :=
        egirth_eq_top.not.mp (ne_top_of_lt hg_lt)
      obtain ⟨a, c, hc_cyc, hc_girth⟩ := exists_egirth_eq_length.mpr hnot_acyc
      have hc_len : c.length ≤ 2 * k := by
        have hlt : (c.length : ℕ∞) < ((2 * k + 1 : ℕ) : ℕ∞) := hc_girth ▸ hg_lt
        have hnat : c.length < 2 * k + 1 := Nat.cast_lt.mp hlt
        omega
      have hsub_edge : ∀ ⦃x y : V⦄, H'.Adj x y → s(x, y) ≠ s(u, v) → H.Adj x y := by
        intro x y hxy hne
        rw [fromEdgeSet_adj] at hxy ⊢
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hxy.1) with heq | hmem
        · exact (hne heq).elim
        · exact ⟨hmem, hxy.2⟩
      have he_mem_c : s(u, v) ∈ c.edges := by
        by_contra hnot
        obtain ⟨cH, hsupp, hedges, hlen⟩ := transfer_walk_avoiding_edge hsub_edge c hnot
        have hcH_nil : cH ≠ .nil := by
          intro hnil
          subst hnil
          have h0 : c.length = 0 := by simpa using hlen.symm
          have h3 : 3 ≤ c.length := hc_cyc.three_le_length
          omega
        have hcH_cyc : cH.IsCycle :=
          { edges_nodup := by rw [hedges]; exact hc_cyc.isTrail.edges_nodup
            ne_nil := hcH_nil
            support_nodup := by rw [hsupp]; exact hc_cyc.support_nodup }
        have h1 : ((2 * k + 1 : ℕ) : ℕ∞) ≤ (c.length : ℕ∞) := by
          calc ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth := hE₀_girth
            _ ≤ (cH.length : ℕ∞) := hcH_cyc.egirth_le_length
            _ = (c.length : ℕ∞) := by rw [hlen]
        have h1' : 2 * k + 1 ≤ c.length := Nat.cast_le.mp h1
        omega
      obtain ⟨x, y, p, q, hxy, hlen, hp, hq⟩ :=
        exists_split_walk_of_mem_edges_nodup c hc_cyc.isTrail.edges_nodup he_mem_c
      let r : H'.Walk y x := q.append p
      have hr_not : s(u, v) ∉ r.edges := by
        simp only [r, Walk.edges_append, List.mem_append, not_or]
        exact ⟨hq, hp⟩
      obtain ⟨rH, _, _, hrH_len⟩ := transfer_walk_avoiding_edge hsub_edge r hr_not
      have hrH_le : rH.length ≤ 2 * k - 1 := by
        rw [hrH_len, Walk.length_append]
        omega
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · calc H.edist x y ≤ (rH.reverse.length : ℕ∞) := rH.reverse.edist_le
          _ ≤ ((2 * k - 1 : ℕ) : ℕ∞) := by
            rw [Walk.length_reverse]
            exact Nat.cast_le.mpr hrH_le
      · calc H.edist y x ≤ (rH.length : ℕ∞) := rH.edist_le
          _ ≤ ((2 * k - 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr hrH_le
  have hspan_nat : G.IsMultSpanner ((2 * k - 1 : ℕ) : ℝ) H :=
    isMultSpanner_of_forall_adj hHG hadj_stretch
  have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  refine ⟨H, hcast ▸ hspan_nat, hE₀_girth, fun [_] ↦ ?_⟩
  exact card_edgeFinset_le_of_egirth_ge H hk hE₀_girth

end AlthoferSpanner

/-! ### Logarithmic-stretch linear-size spanner -/

section LogLinearSpanner

/-- **`O(log n)`-multiplicative linear-size spanner**: every finite simple graph `G` on
`n = Fintype.card V` vertices admits a subgraph `H ≤ G` that is simultaneously a
`(2 * (Nat.clog 2 n + 1) - 1)`-multiplicative spanner and a
`(2 * Real.logb 2 (max n 2) + 3)`-multiplicative spanner of `G` with at most `3 * n` edges. -/
theorem exists_isMultSpanner_log_linear (G : SimpleGraph V) [Fintype V] :
    ∃ H : SimpleGraph V,
      G.IsMultSpanner (2 * ((Nat.clog 2 (Fintype.card V) + 1 : ℕ) : ℝ) - 1) H ∧
      G.IsMultSpanner (2 * Real.logb 2 (max (Fintype.card V : ℝ) 2) + 3) H ∧
      ∀ [Fintype H.edgeSet], H.edgeFinset.card ≤ 3 * Fintype.card V := by
  let n : ℕ := Fintype.card V
  let k : ℕ := Nat.clog 2 n + 1
  have hk : 1 ≤ k := Nat.le_add_left 1 _
  obtain ⟨H, hspan, _, hedge⟩ := exists_isMultSpanner_card_le G hk
  have hn_le_pow : n ≤ 2 ^ k := by
    calc n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      _ ≤ 2 ^ (Nat.clog 2 n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
  have hrpow_le_two : (n : ℝ) ^ ((1 : ℝ) / k) ≤ 2 := by
    have hn_real : (n : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
      have h : ((n : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_le.mpr hn_le_pow
      simpa [Real.rpow_natCast] using h
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_real
      (div_nonneg zero_le_one (Nat.cast_nonneg k))
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have h2 : ((2 : ℝ) ^ (k : ℝ)) ^ ((1 : ℝ) / k) = 2 := by
      rw [← Real.rpow_mul (by norm_num)]
      have : (k : ℝ) * ((1 : ℝ) / (k : ℝ)) = 1 := mul_one_div_cancel hk_pos.ne'
      rw [this, Real.rpow_one]
    exact hpow.trans_eq h2
  have hstretch_le : 2 * (k : ℝ) - 1 ≤ 2 * Real.logb 2 (max (n : ℝ) 2) + 3 := by
    by_cases hn2 : n ≤ 1
    · have hclog0 : Nat.clog 2 n = 0 := Nat.clog_of_right_le_one hn2 2
      have hmax : max (n : ℝ) 2 = 2 := by
        apply max_eq_right
        have : (n : ℝ) ≤ 1 := by exact_mod_cast hn2
        linarith
      have hlogb : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
      simp only [k, hclog0, zero_add, Nat.cast_one, hmax, hlogb]
      norm_num
    · have hn_ge2 : 2 ≤ n := by omega
      have hclog_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) (by omega)
      have hpow_lt : 2 ^ (Nat.clog 2 n - 1) < n :=
        (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
      have hpow_lt_real : (2 : ℝ) ^ ((Nat.clog 2 n - 1 : ℕ) : ℝ) < (n : ℝ) := by
        have h : ((2 ^ (Nat.clog 2 n - 1) : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hpow_lt
        simpa [Real.rpow_natCast] using h
      have hlog_lt : ((Nat.clog 2 n - 1 : ℕ) : ℝ) < Real.logb 2 (n : ℝ) := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)]
        exact hpow_lt_real
      have hclog_cast : ((Nat.clog 2 n - 1 : ℕ) : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
        rw [Nat.cast_sub hclog_pos, Nat.cast_one]
      have hmax : max (n : ℝ) 2 = (n : ℝ) := max_eq_left (by exact_mod_cast hn_ge2)
      rw [hmax]
      simp only [k, Nat.cast_add, Nat.cast_one]
      linarith
  refine ⟨H, hspan, hspan.mono_stretch fun d ↦ ?_, fun [_] ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_right hstretch_le (Nat.cast_nonneg d)
  · have hreal : (H.edgeFinset.card : ℝ) ≤ (3 * n : ℕ) := by
      calc (H.edgeFinset.card : ℝ)
          ≤ (n : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / k) + 1) := hedge
        _ ≤ (n : ℝ) * (2 + 1) := by gcongr
        _ = (3 * n : ℕ) := by push_cast; ring
    exact Nat.cast_le.mp hreal

end LogLinearSpanner

/-! ### Non-vacuity and concrete Althöfer spanner witnesses -/

section Witnesses

private lemma pathGraph4_le_top : pathGraph 4 ≤ (⊤ : SimpleGraph (Fin 4)) :=
  fun _ _ h ↦ h.ne

private lemma pathGraph4_adj_01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]

private lemma pathGraph4_adj_12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]

private lemma pathGraph4_adj_23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]

private lemma pathGraph4_walk_val_sub_le :
    ∀ {u v : Fin 4} (p : (pathGraph 4).Walk u v), v.val - u.val ≤ p.length
  | _, _, .nil => by simp
  | u, v, .cons (v := w) hadj q => by
    have hstep : w.val ≤ u.val + 1 := by
      rw [pathGraph_adj] at hadj
      omega
    have ih := pathGraph4_walk_val_sub_le q
    simp only [Walk.length_cons]
    omega

private lemma pathGraph4_edist_le_three (u v : Fin 4) :
    (pathGraph 4).Reachable u v ∧ (pathGraph 4).dist u v ≤ 3 := by
  have h01 : (pathGraph 4).Reachable 0 1 := pathGraph4_adj_01.reachable
  have h12 : (pathGraph 4).Reachable 1 2 := pathGraph4_adj_12.reachable
  have h23 : (pathGraph 4).Reachable 2 3 := pathGraph4_adj_23.reachable
  have he01 : (pathGraph 4).edist 0 1 ≤ 1 := (edist_eq_one_iff_adj.mpr pathGraph4_adj_01).le
  have he12 : (pathGraph 4).edist 1 2 ≤ 1 := (edist_eq_one_iff_adj.mpr pathGraph4_adj_12).le
  have he23 : (pathGraph 4).edist 2 3 ≤ 1 := (edist_eq_one_iff_adj.mpr pathGraph4_adj_23).le
  have he02 : (pathGraph 4).edist 0 2 ≤ 2 :=
    (pathGraph 4).edist_triangle.trans (add_le_add he01 he12)
  have he13 : (pathGraph 4).edist 1 3 ≤ 2 :=
    (pathGraph 4).edist_triangle.trans (add_le_add he12 he23)
  have he03 : (pathGraph 4).edist 0 3 ≤ 3 :=
    (pathGraph 4).edist_triangle.trans (add_le_add he02 he23)
  have h02 : (pathGraph 4).Reachable 0 2 := h01.trans h12
  have h13 : (pathGraph 4).Reachable 1 3 := h12.trans h23
  have h03 : (pathGraph 4).Reachable 0 3 := h02.trans h23
  have hle : ∀ {a b : Fin 4} {m : ℕ}, (pathGraph 4).Reachable a b →
      (pathGraph 4).edist a b ≤ m → (pathGraph 4).dist a b ≤ m := fun hr hm ↦ by
    rw [← hr.coe_dist_eq_edist] at hm
    exact Nat.cast_le.mp hm
  fin_cases u <;> fin_cases v
  · exact ⟨Reachable.refl _, by simp⟩
  · exact ⟨h01, hle h01 (he01.trans (by decide))⟩
  · exact ⟨h02, hle h02 (he02.trans (by decide))⟩
  · exact ⟨h03, hle h03 he03⟩
  · exact ⟨h01.symm, by rw [dist_comm]; exact hle h01 (he01.trans (by decide))⟩
  · exact ⟨Reachable.refl _, by simp⟩
  · exact ⟨h12, hle h12 (he12.trans (by decide))⟩
  · exact ⟨h13, hle h13 (he13.trans (by decide))⟩
  · exact ⟨h02.symm, by rw [dist_comm]; exact hle h02 (he02.trans (by decide))⟩
  · exact ⟨h12.symm, by rw [dist_comm]; exact hle h12 (he12.trans (by decide))⟩
  · exact ⟨Reachable.refl _, by simp⟩
  · exact ⟨h23, hle h23 (he23.trans (by decide))⟩
  · exact ⟨h03.symm, by rw [dist_comm]; exact hle h03 he03⟩
  · exact ⟨h13.symm, by rw [dist_comm]; exact hle h13 (he13.trans (by decide))⟩
  · exact ⟨h23.symm, by rw [dist_comm]; exact hle h23 (he23.trans (by decide))⟩
  · exact ⟨Reachable.refl _, by simp⟩

/-- Concrete `[Nontrivial]` witness for Althöfer's theorem at `k = 2` on `K₄` (`Fin 4`):
`pathGraph 4` is a `3`-multiplicative spanner of `⊤ : SimpleGraph (Fin 4)` with `egirth ≥ 5`
(in fact acyclic), strictly smaller edge count (`pathGraph 4 ≠ ⊤`), and is not a
`2`-multiplicative spanner (`(pathGraph 4).dist 0 3 = 3 > 2 * 1`). -/
theorem exists_nontrivial_althofer_spanner_witness :
    ∃ H : SimpleGraph (Fin 4),
      (⊤ : SimpleGraph (Fin 4)).IsMultSpanner 3 H ∧
      ((5 : ℕ) : ℕ∞) ≤ H.egirth ∧
      H ≠ (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsMultSpanner 2 H := by
  refine ⟨pathGraph 4, ?_, ?_, ?_, ?_⟩
  · rw [isMultSpanner_iff]
    refine ⟨pathGraph4_le_top, fun u v _ ↦ ?_⟩
    obtain ⟨hr, hle⟩ := pathGraph4_edist_le_three u v
    refine ⟨hr, ?_⟩
    by_cases huv : u = v
    · subst huv; simp
    · have htop : (⊤ : SimpleGraph (Fin 4)).dist u v = 1 := dist_top_of_ne huv
      rw [htop]
      have : ((pathGraph 4).dist u v : ℝ) ≤ 3 := by exact_mod_cast hle
      simpa using this
  · have hacyc : (pathGraph 4).IsAcyclic := isAcyclic_pathGraph 4
    rw [hacyc.egirth_eq_top]
    exact le_top
  · intro heq
    have hadj : (⊤ : SimpleGraph (Fin 4)).Adj 0 3 := by decide
    rw [← heq] at hadj
    exact absurd hadj (by decide)
  · intro h2
    rw [isMultSpanner_iff] at h2
    have htop_reach : (⊤ : SimpleGraph (Fin 4)).Reachable 0 3 :=
      (show (⊤ : SimpleGraph (Fin 4)).Adj 0 3 by decide).reachable
    have hdist_le := (h2.2 0 3 htop_reach).2
    have htop1 : (⊤ : SimpleGraph (Fin 4)).dist 0 3 = 1 := dist_top_of_ne (by decide)
    have hp3 : (pathGraph 4).dist 0 3 = 3 := by
      refine le_antisymm (pathGraph4_edist_le_three 0 3).2 ?_
      obtain ⟨p, hp⟩ := (pathGraph4_edist_le_three 0 3).1.exists_walk_length_eq_dist
      have hval := pathGraph4_walk_val_sub_le p
      simpa [hp] using hval
    rw [hp3, htop1] at hdist_le
    norm_num at hdist_le

end Witnesses

end SimpleGraph
